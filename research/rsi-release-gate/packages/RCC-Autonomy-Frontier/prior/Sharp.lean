import BinaryCore
import Cover
namespace Adaptive
open DesignCuts
abbrev Site := Nat × Bool
-- Slot zero is a sink. A selected binary intervention narrows the set
-- with unreliable readout. The true lane is never disclosed in this phase.
def go (a : Bool) (x : Site) : Site :=
  (if x.1%2=a.toNat then x.1/2 else 0,x.2)
def tune : Step Site Unit := ⟨fun _ _ => True, fun x a _ y => go a x = y⟩
def stopTest := passes (instanceAt 1 : Setup Site)
theorem atSite (a : Bool) (A : Site → Prop) (j : Nat) (pos : 0<j) (z : Bool) :
    child tune A a () (j,z) ↔ A (2*j+a.toNat,z) := by
  constructor
  · rintro ⟨⟨i,b⟩,s,e⟩
    change go a (i,b)=(j,z) at e
    simp only [go,Prod.mk.injEq] at e
    have t : i=2*j+a.toNat := by
      have h := e.1
      split at h <;> omega
    rw [←t,←e.2];exact s
  intro h
  exact ⟨_,h,by change go a _ = _;cases a <;> simp [go] <;> omega⟩

theorem fullBlock (n : Nat) (A : Site → Prop) :
    ¬ok tune stopTest n A ↔
    ∀ j,2^n≤j → j<2^(n+1) → ∀ b,A (j,b) := by
  classical
  induction n generalizing A with
  | zero =>
    rw [ok,stopTest,modeIff,Classical.not_not]
    constructor
    · intro p j l r b
      have m : j=1 := by simp at l r;omega
      subst j;cases b
      · exact p.1
      exact p.2
    exact fun p => ⟨p 1 (by decide) (by decide) false,p 1 (by decide) (by decide) true⟩
  | succ n ih =>
    have p : 0<2^n := Nat.pow_pos (by decide)
    have equiv : ok tune stopTest (n+1) A ↔
        ∃ a, ok tune stopTest n (child tune A a ()) := by
      constructor
      · rintro ⟨a,_,s⟩; exact ⟨a,s ()⟩
      rintro ⟨a,v⟩
      exact ⟨a,fun x _ => ⟨trivial,(),go a x,rfl⟩,fun _ => v⟩
    rw [equiv,not_exists]
    simp only [ih]
    rw [Nat.pow_succ 2 (n+1),Nat.pow_succ 2 n]
    constructor
    · intro h j l r b
      have k (a : Bool) := (atSite a A (j/2) (by omega) b).mp (h a _ (by omega) (by omega) b)
      by_cases e : j%2=0
      · simpa only [show 2*(j/2)+false.toNat=j by simp;omega] using k false
      simpa only [show 2*(j/2)+true.toNat=j by simp;omega] using k true
    intro h a j l r b
    exact (atSite a A j (by omega) b).mpr (h _ (by cases a <;> simp <;> omega)
      (by cases a <;> simp <;> omega) b)

def block (n : Nat) (x : Site) := 2^n≤x.1 ∧ x.1<2^(n+1)
theorem allNeeded (n : Nat) :
    ¬ok tune stopTest n (block n) ∧
    ∀ A,(∀ x,A x → block n x) → ¬ok tune stopTest n A → ∀ x,block n x → A x := by
  exact ⟨(fullBlock _ _).mpr (fun _ p q _ => ⟨p,q⟩),
    fun _ _ e x k => (fullBlock _ _).mp e x.1 k.1 k.2 x.2⟩

-- Give each of the 2^(n+1) required worlds a different number.
def label (n : Nat) (x : Site) := 2*(x.1-2^n)+x.2.toNat
theorem lower (n r : Nat) (c : Core (ok tune stopTest n) r) : 2^(n+1)≤r := by
  obtain ⟨l,u,v,w⟩ := c _ (allNeeded n).1
  have k : ∀ x, block n x → x∈l :=
    (allNeeded n).2 (fun x => x∈l) v (w _ (fun _ z => z))
  have sub : ∀ j,j∈List.range (2^(n+1)) → j∈l.map (label n) := by
    intro j hj
    have m := List.mem_range.mp hj
    rw [Nat.pow_succ] at m
    let b := decide (j%2=1)
    refine List.mem_map.mpr ⟨(2^n+j/2,b),k _ ?_,?_⟩
    · unfold block;rw [Nat.pow_succ];dsimp only;omega
    dsimp only [label,b]
    by_cases t : j%2=1 <;> simp [t] <;> omega
  have p := Drain.Cover.fewer List.nodup_range sub
  rw [List.length_range,List.length_map] at p
  omega

theorem sharpDepth (n r : Nat) : Core (ok tune stopTest n) r ↔ 2^(n+1)≤r := by
  refine ⟨lower n r,?_⟩
  intro h A e
  obtain ⟨l,u,v,w⟩ := bound tune (instanceAt 1) n A e
  exact ⟨l,Nat.le_trans u h,v,w⟩
end Adaptive
