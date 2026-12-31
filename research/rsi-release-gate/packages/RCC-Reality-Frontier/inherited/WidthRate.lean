import Certificates
import Length
namespace Assurance
open Adaptive
def pack : (n : Nat) → Nat → Word n
 | 0,_ => fun i => Fin.elim0 i
 | n+1,j => Fin.cases (decide (j%2=1)) (pack n (j/2))
def number : (n : Nat) → Word n → Nat
 | 0,_ => 0
 | n+1,x => (x 0).toNat + 2*number n (fun i => x i.succ)

theorem size (n : Nat) (x : Word n) : number n x<2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := ih (fun i => x i.succ)
    rw [number,Nat.pow_succ]
    cases x 0 <;> simp <;> omega

theorem packNumber (n : Nat) (x : Word n) : pack n (number n x)=x := by
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    let v := fun i : Fin n => x i.succ
    have e : number (n+1) x / 2 = number n v := by
      rw [number];unfold v; cases x 0 <;> simp <;> omega
    have t : decide (number (n+1) x%2=1) = x 0 := by
      rw [number]; cases x 0 <;> simp <;> omega
    rw [pack,e,ih,t]
    funext i
    cases i using Fin.cases <;> simp [v]

theorem numberPack (n j : Nat) (m : j<2^n) : number n (pack n j)=j := by
  induction n generalizing j with
  | zero => simp [number] at *;omega
  | succ n ih =>
    rw [Nat.pow_succ] at m
    have t := ih (j/2) (by omega)
    rw [number,pack]
    simp only [Fin.cases_zero,Fin.cases_succ,t]
    by_cases p : j%2=1 <;> simp [p] <;> omega

-- This lower bound does NOT assume a finite universe of possible states.
theorem width {W : Type} {F : (W → Prop) → Prop} {r n : Nat}
    {A : W → Prop} {c : W → Word n} (small : Core F r)
    (fail : ¬F A) (saved : cover F A (one c)) : 2^n ≤ r := by
  classical
  obtain ⟨l,len,sub,bad⟩ := small A fail
  have full (j) (h : j∈List.range (2^n)) :
      j∈l.map (fun w => number n (c w)) := by
    let z : Word n := fun i => !(pack n j i)
    have m : ∃ w,w∈l ∧ ¬one c w z := by
      apply Classical.byContradiction
      intro no
      exact bad _ (fun w u => ⟨sub w u,Classical.byContradiction (fun k => no ⟨w,u,k⟩)⟩) (saved z)
    obtain ⟨w,u,k⟩ := m
    have e : c w=pack n j := by simpa [z] using (missing c w z).mp k
    exact List.mem_map.mpr ⟨w,u,by rw [e,numberPack _ _ (List.mem_range.mp h)]⟩
  have a := Drain.Cover.fewer List.nodup_range full
  rw [List.length_range,List.length_map] at a
  omega

def risky (k : Nat) := implement tune (DesignCuts.instanceAt 1) k

theorem riskyIff (k : Nat) (A : Site → Prop) :
    ¬risky k A ↔ ∀ x,block k x → A x := by
  have e : (DesignCuts.instanceAt (1 : Nat)).allowed := trivial
  rw [risky,Adaptive.policy,and_iff_right e]
  change ¬ok tune stopTest k A ↔ _
  rw [fullBlock]
  exact ⟨fun h x t => h _ t.1 t.2 x.2,fun h j p q b => h (j,b) ⟨p,q⟩⟩

theorem needs (k : Nat) : ¬risky k (block k) :=
  (riskyIff k _).mpr (fun _ h => h)

-- The required calibration map is explicit; it is not synthesized from
-- the corrupted packet. Every latent disagreement code must be realizable.
def source (k n : Nat) (x : Site) := pack n (label k x)

theorem works {n k : Nat} (s : 2^n≤2^(k+1)) :
    cover (risky k) (block k) (one (source k n)) := by
  intro z
  let y : Word n := fun i => !(z i)
  let j := number n y
  have a : j<2^(k+1) := Nat.lt_of_lt_of_le (size _ _) s
  rw [Nat.pow_succ] at a
  let b := decide (j%2=1)
  let x : Site := (2^k+j/2,b)
  have h : block k x := by
    change 2^k≤2^k+j/2 ∧ 2^k+j/2<2^(k+1)
    rw [Nat.pow_succ];omega
  have l : label k x=j := by
    dsimp only [x,label,b]
    by_cases q : j%2=1 <;> simp [q] <;> omega
  have m : source k n x=y := by rw [source,l];exact packNumber n y
  apply Classical.byContradiction
  intro f
  exact (missing (source k n) x z).mpr m (((riskyIff _ _).mp f x h).2)

theorem cap {X O : Type} (g : Step X O) (d : DesignCuts.Setup X) (a : d.allowed)
    {k n : Nat} (A : X → Prop) (c : X → Word n)
    (e : ¬implement g d k A) (s : cover (implement g d k) A (one c)) :
    n≤k+1 := by
  have h := width (behavioralCore g d a k) e s
  apply Classical.byContradiction;intro e'
  have u : k+1<n := by omega
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show k+1+1≤n from u)
  have pos : 0<2^(k+1) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at t;omega

theorem boundary (k n : Nat) :
    (∃ c : Site → Word n,cover (risky k) (block k) (one c)) ↔ n≤k+1 := by
  constructor
  · rintro ⟨c,s⟩
    exact cap tune (DesignCuts.instanceAt 1) trivial (block k) c (needs k) s
  intro e
  exact ⟨source k n,works (Nat.pow_le_pow_right (by decide) e)⟩

theorem strict {k : Nat} (s : 1≤k) :
    ¬risky k (block k) ∧ cover (risky k) (block k) (one (source k (k+1))) ∧
    (∀ x y,∃ z,one (source k (k+1)) x z ∧ one (source k (k+1)) y z) :=
  ⟨needs k,works (Nat.le_refl _),ambiguity (by omega) _⟩

theorem earlyCap {S : Type} (g : Dialogue.Link S) (P : Bool → Drain.Machine.Belief S)
    {k n : Nat} (A : Drain.Machine.Belief S) (c : Drain.Machine.Node S → Word n)
    (e : ¬Dialogue.transfer g P k A) (s : cover (Dialogue.transfer g P k) A (one c)) :
    n≤k+1 := by
  have h := width (Dialogue.universalUpper g P k) e s
  unfold Dialogue.width at h
  apply Classical.byContradiction;intro t
  have j := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1+1≤n)
  have pos : 0<2^(k+1) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at j;omega

-- Optional stopping has the SAME bit threshold in spite of a larger width.
theorem earlyBoundary (k n : Nat) :
    (∃ c : Drain.Machine.Node Site → Word n,
       cover (Dialogue.transfer Dialogue.channel Dialogue.library k)
         (Dialogue.segment k) (one c)) ↔ n≤k+1 := by
  have h : ¬Dialogue.transfer Dialogue.channel Dialogue.library k (Dialogue.segment k) := by
    rw [Dialogue.link,Dialogue.interval _ _ (fun _ h => ⟨h.1,h.2.1⟩)]
    exact fun _ p q _ => ⟨rfl,rfl,p,q⟩
  constructor
  · rintro ⟨c,s⟩;exact earlyCap _ _ _ _ h s
  intro le
  refine ⟨fun u => source k n u.s,fun z => ?_⟩
  apply Dialogue.flexible
  apply Classical.byContradiction
  intro bad
  have q := (Dialogue.forceInterval k _ (fun _ h => ⟨h.1.1,h.1.2.1⟩)).mp bad
  have b := (works (n:=n) (k:=k) (Nat.pow_le_pow_right (by decide) le)) z
  suffices no : ¬risky k (fun w => block k w ∧ one (source k n) w z) from no b
  apply (riskyIff k _).mpr
  intro x m
  exact ⟨m,(q x.1 m.1 m.2 x.2).2⟩
end Assurance
