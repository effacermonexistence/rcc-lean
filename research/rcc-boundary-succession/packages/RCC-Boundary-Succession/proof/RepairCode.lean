import ThreeBlocks

namespace Nine.Sep
open Nine.ISEI
variable {A : Type} [DecidableEq A]

def deleted (z : Nat → Option A) : Nat → Nat
  | 0 => 0
  | n+1 => deleted z n + if z n=none then 1 else 0
def wrong (x : Nat → A) (z : Nat → Option A) : Nat → Nat
  | 0 => 0
  | n+1 => wrong x z n + if z n=none ∨ z n=some (x n) then 0 else 1

theorem budget (x y : Nat → A) (z : Nat → Option A) (n : Nat) :
    dist x y n ≤ wrong x z n + wrong y z n + deleted z n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [dist,wrong,wrong,deleted]
    unfold err
    cases h : z n with
    | none => simp;split <;> omega
    | some a =>
      by_cases l : a=x n <;> by_cases r : a=y n <;> by_cases e : x n=y n <;>
        simp [l,r,e] <;> first | omega | (simp_all <;> omega)

theorem patch (x : Nat → A) (z : Nat → Option A) (n : Nat) (v : Option A) :
    let w := fun i => if i=n then v else z i
    wrong x w n=wrong x z n ∧ deleted w n=deleted z n := by
  suffices ∀ m, m≤n →
    wrong x (fun i => if i=n then v else z i) m=wrong x z m ∧
    deleted (fun i => if i=n then v else z i) m=deleted z m from this n (by omega)
  intro m
  induction m with
  | zero => exact fun _ => ⟨rfl,rfl⟩
  | succ m ih =>
    intro h
    have k := ih (by omega)
    simp only [wrong,deleted,if_neg (by omega : m≠n),k.1,k.2]
    trivial

def share (x y : Nat → A) (n e f s : Nat) :=
  ∃ z, wrong x z n≤e ∧ wrong y z n≤f ∧ deleted z n≤s

theorem overlapIff (x y : Nat → A) (n e f s : Nat) :
    share x y n e f s ↔ dist x y n ≤ e+f+s := by
  constructor
  · rintro ⟨z,a,b,c⟩
    have := budget x y z n;omega
  induction n generalizing e f s with
  | zero => intro _;exact ⟨fun _ => none,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    intro h
    rw [dist] at h
    unfold err at h
    by_cases eq : x n=y n
    · obtain ⟨z,a,b,c⟩ := ih e f s (by omega)
      have j := patch x z n (some (x n))
      have k := patch y z n (some (x n))
      refine ⟨fun i => if i=n then some (x n) else z i,?_⟩
      simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
      simp [eq,a,b,c]
    rw [if_neg eq] at h
    by_cases u : 0<s
    · obtain ⟨z,a,b,c⟩ := ih e f (s-1) (by omega)
      have j := patch x z n none
      have k := patch y z n none
      refine ⟨fun i => if i=n then none else z i,?_⟩
      simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
      simp [a,b];omega
    by_cases v : 0<e
    · obtain ⟨z,a,b,c⟩ := ih (e-1) f s (by omega)
      have j := patch x z n (some (y n))
      have k := patch y z n (some (y n))
      refine ⟨fun i => if i=n then some (y n) else z i,?_⟩
      simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
      simp [Ne.symm eq,b,c];omega
    obtain ⟨z,a,b,c⟩ := ih e (f-1) s (by omega)
    have j := patch x z n (some (x n))
    have k := patch y z n (some (x n))
    refine ⟨fun i => if i=n then some (x n) else z i,?_⟩
    simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
    simp [eq,a,c];omega

def pulse (p i : Nat) := decide (i%p=p-1)
def flat (_ : Nat) := false
theorem periodicPulse (p : Nat) : repeats (pulse p) p := by
  intro i
  simp [pulse]
theorem periodicFlat (p : Nat) : repeats flat p := fun _ => rfl

theorem before (p : Nat) (n : Nat) (h : n<p) : dist flat (pulse p) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [dist,ih (by omega),err,flat,pulse,Nat.mod_eq_of_lt (by omega : n<p),
      show n≠p-1 by omega]

theorem countPulse (p k : Nat) (hp : 0<p) :
    dist flat (pulse p) (k*p+(p-1))=k := by
  induction k with
  | zero => simpa using before p (p-1) (by omega)
  | succ k ih =>
    have eq : dist flat (pulse p) p=1 := by
      have h : err flat (pulse p) (p-1)=1 := by
        simp [err,flat,pulse,Nat.mod_eq_of_lt (by omega : p-1<p)]
      have e : dist flat (pulse p) (p-1+1)=1 := by rw [dist,before p _ (by omega),h]
      rwa [Nat.sub_add_cancel hp] at e
    rw [show (k+1)*p+(p-1)=p+(k*p+(p-1)) by rw [Nat.succ_mul];omega,join,eq,
      show skip flat p=flat from rfl,show skip (pulse p) p=pulse p from funext (periodicPulse p),ih]
    omega

def admitted (P : Nat) (x : Nat → Bool) := ∃ p, 0<p ∧ p≤P ∧ repeats x p
def unique (P n e s : Nat) :=
  ∀ x y, admitted P x → admitted P y → share x y n e e s → x=y

-- Necessary and sufficient uniform length when at least one symbol
-- may be substituted or erased. There are no insertions or time warps.
theorem noisyLength (P n e s : Nat) (hp : 0<P) (noise : 0<2*e+s) :
    unique P n e s ↔ (2*e+s+1)*P ≤ n := by
  constructor
  · intro good
    apply Nat.le_of_not_gt
    intro short
    have bound : n≤(2*e+s)*P+(P-1) := by rw [Nat.succ_mul] at short;omega
    have m := mono flat (pulse P) bound
    rw [countPulse _ _ hp] at m
    have eq := good flat (pulse P) ⟨1,by decide,hp,periodicFlat 1⟩
      ⟨P,hp,Nat.le_refl _,periodicPulse P⟩ ((overlapIff ..).mpr (by omega))
    have last := congrFun eq (P-1)
    simp [flat,pulse,Nat.mod_eq_of_lt (by omega : P-1<P)] at last
  rintro length x y ⟨p,p0,px,a⟩ ⟨q,q0,qy,b⟩ both
  apply Classical.byContradiction
  intro ne
  have u := separate a b p0 q0 ne (by omega : 2≤2*e+s+1)
    (Nat.le_trans (Nat.mul_le_mul_left _ px) length) (Nat.le_trans (Nat.mul_le_mul_left _ qy) length)
  have v := (overlapIff ..).mp both
  omega
end Nine.Sep
