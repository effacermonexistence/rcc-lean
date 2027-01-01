import Profiles
namespace IW
variable {W Q O A : Type}

-- An at-most budget, including immediate exit on each branch.
inductive early (g : Lab W Q O A) : Nat → Cell W → Prop
  | finish {n : Nat} {C : Cell W} (a : A) (ok : ∀ w, C w → g.ok w a) : early g n C
  | next {n : Nat} {C : Cell W} (q : Q) (valid : live g C q)
      (children : ∀ z, early g n (post g C q z)) : early g (n+1) C

theorem padding [Nonempty Q] (g : Lab W Q O A)
    (total : ∀ w q, ∃ z v, g.step w q z v)
    (keep : ∀ w q z v, g.step w q z v → ∀ a, g.ok w a → g.ok v a)
    (d : Nat) (C : Cell W) : early g d C ↔ can g d C := by
  constructor
  · intro e
    induction e with
    | @finish n D a good =>
      induction n generalizing D with
      | zero => exact (zero ..).mpr ⟨a,good⟩
      | succ n ih =>
        let q := Classical.choice (inferInstance : Nonempty Q)
        refine (IW.split ..).mpr ⟨q,fun w _ => total w q,fun z => ih ?_⟩
        rintro v ⟨w,c,p⟩
        exact keep _ _ _ _ p a (good w c)
    | next q ok _ ih => exact (IW.split ..).mpr ⟨q,ok,ih⟩
  intro c
  induction d generalizing C with
  | zero =>
    obtain ⟨a,h⟩ := (zero ..).mp c
    exact .finish a h
  | succ d ih =>
    obtain ⟨q,a,f⟩ := (IW.split ..).mp c
    exact .next q a (fun z => ih _ (f z))

namespace Passive
-- All readouts can be obtained from the same copy without change.
def lab (view : W → Q → O) (value : W → A) : Lab W Q O A :=
  ⟨fun w q z v => z=view w q ∧ v=w, fun w a => a=value w⟩

variable (view : W → Q → O) (value : W → A)
theorem exhaustive (xs : List Q) (C : Cell W) [Nonempty A]
    (same : ∀ x y, C x → C y → (∀ q, q∈xs → view x q=view y q) → value x=value y) :
    can (lab view value) xs.length C := by
  classical
  induction xs generalizing C with
  | nil =>
    apply (zero ..).mpr
    by_cases ex : ∃ x, C x
    · obtain ⟨x,h⟩ := ex
      exact ⟨value x,fun y p => same x y h p (by simp)⟩
    exact ⟨Classical.choice inferInstance,fun w t => False.elim (ex ⟨w,t⟩)⟩
  | cons q qs ih =>
    refine (IW.split ..).mpr ⟨q,fun w _ => ⟨_,_,rfl,rfl⟩,fun z => ih _ ?_⟩
    rintro x y ⟨_,a,e,rfl⟩ ⟨_,b,f,rfl⟩ h
    apply same x y a b
    intro j k
    rcases List.mem_cons.mp k with rfl|u
    · exact e.symm.trans f
    exact h j u

theorem collision (x y : W) (v : view x=view y) (t : value x≠value y)
    (d : Nat) (C : Cell W) (a : C x) (b : C y) : ¬can (lab view value) d C := by
  induction d generalizing C with
  | zero =>
    intro h
    obtain ⟨k,r⟩ := (zero ..).mp h
    exact t ((show k=value x from r _ a).symm.trans (r _ b))
  | succ d ih =>
    intro h
    obtain ⟨q,_,p⟩ := (IW.split ..).mp h
    exact ih _ ⟨x,a,rfl,rfl⟩ ⟨y,b,congrFun v q,rfl⟩ (p (view x q))

theorem pairs (xs : List Q) (all : ∀ q, q∈xs) [Nonempty A] :
    small (lab view value) xs.length 2 := by
  intro C bad
  have ex : ∃ x y, C x ∧ C y ∧ view x=view y ∧ value x≠value y := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply exhaustive
    intro x y a b agree
    exact Classical.byContradiction (fun ne => no ⟨x,y,a,b,funext (fun q => agree q (all q)),ne⟩)
  obtain ⟨x,y,a,b,v,t⟩ := ex
  refine ⟨fun i => if i.val=0 then x else y,?_,collision view value x y v t _ _ ⟨0,rfl⟩ ⟨1,rfl⟩⟩
  intro i
  dsimp
  split <;> assumption
end Passive
end IW
