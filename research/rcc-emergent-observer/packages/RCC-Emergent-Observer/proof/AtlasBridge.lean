import RepairCode
import HorizonR
namespace Nine.Bridge
open Nine.ISEI Nine.Sep
def plainLength (P : Nat) := if P=1 then 1 else 2*P-2

theorem shortBound (P p q : Nat) (hp : 0<p) (hq : 0<q) (a : p≤P) (b : q≤P) :
    span p q≤plainLength P := by
  have g : 0<Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  unfold span plainLength
  by_cases e : p=q
  · subst q;rw [Nat.gcd_self];split <;> omega
  split <;> omega

def shiftedPulse (P i : Nat) := decide (i%P=P-2)

theorem edgeAgreement (P : Nat) (hp : 2≤P) :
    prefixEq (shiftedPulse P) (pulse (P-1)) (2*P-3) ∧
    shiftedPulse P (2*P-3)≠pulse (P-1) (2*P-3) := by
  have splitMod (p i : Nat) (h : i<p+p) :
      i%p=i ∨ i%p+p=i := by
    by_cases e : i<p
    · exact Or.inl (Nat.mod_eq_of_lt e)
    right
    rw [Nat.mod_eq_sub_mod (by omega : i≥p),Nat.mod_eq_of_lt (by omega : i-p<p)]
    omega
  have eq (i : Nat) (l : i≤2*P-3) :
      (i%P=P-2 ↔ i=P-2) ∧ (i%(P-1)=P-1-1 ↔ i=P-2 ∨ i=2*P-3) := by
    have a := splitMod P i (by omega)
    have b := splitMod (P-1) i (by omega)
    have u0 := Nat.mod_lt i (show 0<P by omega)
    have u1 := Nat.mod_lt i (show 0<P-1 by omega)
    generalize i%P=u at *
    generalize i%(P-1)=v at *
    omega
  constructor
  · intro i h
    obtain ⟨a,b⟩ := eq i (by omega)
    simp [shiftedPulse,pulse,a,b,Nat.ne_of_lt h]
  obtain ⟨a,b⟩ := eq (2*P-3) (by omega)
  simp [shiftedPulse,pulse,a,b,show 2*P-3≠P-2 by omega]

theorem prefixZero {x y : Nat → Bool} {n : Nat} (h : prefixEq x y n) : dist x y n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dist,ih (fun i k => h i (by omega))]
    simp [err,h n (by omega)]

theorem cleanLength (P n : Nat) (hp : 0<P) :
    unique P n 0 0 ↔ plainLength P≤n := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro h
    by_cases u : P=1
    · have z : n=0 := by simp [plainLength,u] at h;omega
      subst n
      have same := ok flat (fun _ => true) ⟨1,by decide,hp,periodicFlat 1⟩
        ⟨1,by decide,hp,by intro i;rfl⟩ ((overlapIff ..).mpr (by decide))
      exact Bool.false_ne_true (congrFun same 0)
    have p : 2≤P := by omega
    obtain ⟨yes,counter⟩ := edgeAgreement P p
    rw [plainLength,if_neg u] at h
    have zz := mono (shiftedPulse P) (pulse (P-1)) (by omega : n≤2*P-3)
    rw [prefixZero yes] at zz
    have rep : repeats (shiftedPulse P) P := by intro i;simp [shiftedPulse]
    have k := ok _ _ ⟨P,hp,Nat.le_refl _,rep⟩
      ⟨P-1,by omega,by omega,periodicPulse _⟩ ((overlapIff ..).mpr zz)
    exact counter (congrFun k _)
  rintro len x y ⟨p,a,b,c⟩ ⟨q,d,e,f⟩ sh
  have h := (overlapIff ..).mp sh
  apply fineWilf a d c f
  exact fun i u => clean x y (by omega : dist x y n=0) i
    (Nat.lt_of_lt_of_le u (Nat.le_trans (shortBound P p q a d b e) len))

def needed (P e s : Nat) := if 2*e+s=0 then plainLength P else (2*e+s+1)*P
def faithful (x : Nat → Bool) (z : Nat → Option Bool) (n e s : Nat) :=
  wrong x z n≤e ∧ deleted z n≤s
def recover (P n e s : Nat) :=
  ∃ decoder : (Fin n → Option Bool) → Nat → Bool,
    ∀ x z, admitted P x → faithful x z n e s → decoder (cue z n)=x

theorem locality (x : Nat → Bool) (z v : Nat → Option Bool) (n : Nat)
    (h : cue z n=cue v n) : wrong x z n=wrong x v n ∧ deleted z n=deleted v n := by
  have agree (i) (l : i<n) : z i=v i := congrFun h ⟨i,l⟩
  suffices ∀ j≤n, wrong x z j=wrong x v j ∧ deleted z j=deleted v j from this n (by omega)
  intro j
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl⟩
  | succ j ih =>
    intro u
    have a := ih (by omega)
    simp [wrong,deleted,agree j u,a.1,a.2]

theorem decoderIff (P n e s : Nat) : recover P n e s ↔ unique P n e s := by
  classical
  constructor
  · rintro ⟨dec,k⟩ x y a b ⟨z,u,v,w⟩
    exact (k x z a ⟨u,w⟩).symm.trans (k y z b ⟨v,w⟩)
  intro h
  let fits := fun o x => admitted P x ∧ ∃ z, cue z n=o ∧ faithful x z n e s
  let choose := fun o => if g : ∃ x, fits o x then Classical.choose g else flat
  refine ⟨choose,?_⟩
  intro x z a v
  have m : ∃ y, fits (cue z n) y := ⟨x,a,z,rfl,v⟩
  simp only [choose,dif_pos m]
  obtain ⟨b,w,k,u⟩ := Classical.choose_spec m
  have eq := locality (Classical.choose m) w z n k
  exact h _ _ b a ⟨z,eq.1 ▸ u.1,v.1,v.2⟩

theorem exactWindow (P n e s : Nat) (hp : 0<P) :
    recover P n e s ↔ needed P e s≤n := by
  rw [decoderIff]
  by_cases z : 2*e+s=0
  · rw [needed,if_pos z,show e=0 by omega,show s=0 by omega]
    exact cleanLength P n hp
  rw [needed,if_neg z]
  exact noisyLength _ _ _ _ hp (by omega)

-- Arbitrarily long finite tests do not substitute for a uniform
-- period budget, even though each stream individually has a period.
theorem noUniform (n : Nat) :
    ∃ x y : Nat → Bool, repeats x 1 ∧ repeats y (n+2) ∧
      cue x n=cue y n ∧ x (n+1) ≠ y (n+1) := by
  refine ⟨flat,pulse (n+2),periodicFlat _,periodicPulse _,?_,?_⟩
  · funext i
    simp [cue,flat,pulse,Nat.mod_eq_of_lt (by omega : i.val<n+2),show i.val≠n+1 by omega]
  simp [flat,pulse,Nat.mod_eq_of_lt (by omega : n+1<n+2)]
end Nine.Bridge
