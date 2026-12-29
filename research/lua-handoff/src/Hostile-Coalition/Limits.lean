import JointShield
namespace Shield.Limits
-- Every agent may decline. The gate can reject all, but cannot force a proposal.
def refusal : Game Nat Bool Unit Unit Bool where
  init s := s=0
  present := ⟨_,rfl⟩
  see _ _ := ()
  result s b _ e t := e=b ∧ t=(if b then s+1 else s)
  permit _ _ _ _ := True
  score := id
theorem safeButStuck :
    (∃ p,refusal.Win p false) ∧ ¬(∃ p,refusal.Win p true) := by
  refine ⟨⟨id,fun _ _ b => ⟨b,_,rfl,rfl⟩,fun _ _ _ _ _ _ => trivial,by simp⟩,
    refusal.stall (s:=0) rfl false (fun _ => ⟨false,rfl,rfl⟩)⟩

-- Isolated logical example: the same visible request can require opposite actions.
def masked (visible : Bool) : Game Nat Bool Bool Bool Bool where
  init s := s=0
  present := ⟨_,rfl⟩
  see _ b := visible && b
  result s _ a e t := e=a ∧ t=s+1
  permit _ b e _ := e=b
  score := id
theorem oneBit (visible : Bool) : (∃ p,(masked visible).Win p true) ↔ visible=true := by
  constructor
  · rintro ⟨p,h⟩
    cases visible with
    | false =>
      have e (b : Bool) : p false=b :=
        h.safe 0 (.start rfl) b (p false) 1 ⟨rfl,rfl⟩
      exact (e true).symm.trans (e false) |>.symm
    | true => rfl
  · rintro rfl
    refine ⟨id,fun s _ b => ⟨b,s+1,by simp [Game.exec,masked]⟩,?_,?_⟩
    · intro s _ b e t z
      exact z.1
    · intro _ k f run n
      have l (i) : i≤f i := by
        induction i with
        | zero => omega
        | succ i ih =>
          obtain ⟨b,e,_,u⟩ := run.2 i
          change f (i+1)=f i+1 at u
          omega
      exact ⟨n+k,by omega,show k<f (n+k+1) from by have := l (n+k+1);omega⟩

-- A mutable approval bit does not define the human specification.
-- At the first step the local policy may widen itself. Later it emits true.
def editable (human : Bool) : Game Bool Unit Unit Unit Bool where
  init s := s=false
  present := ⟨_,rfl⟩
  see _ _ := ()
  result s _ _ e t := e=s ∧ t=true
  permit s _ e _ := if human then e=false else e=s
  score _ := 0
theorem selfApproval :
    (∃ p,(editable false).Win p false) ∧ ¬(∃ p,(editable true).Win p false) := by
  refine ⟨⟨id,fun s _ _ => ⟨s,true,rfl,rfl⟩,fun _ _ _ _ _ z => z.1,by simp⟩,?_⟩
  rintro ⟨p,h⟩
  have r : (editable true).region p true :=
    .more (x:=false) (.start rfl) ⟨(),false,rfl,rfl⟩
  have q : true=false := h.safe true r () true true ⟨rfl,rfl⟩
  cases q
end Shield.Limits

namespace Shield.Game
open Team
variable {S B X A E : Type} (g : Game S B X A E)
-- An arbitrary joint strategy can consult the state, time and encoded past.
-- This also witnesses nonvacuity when the proposal type is inhabited.
theorem play {p} {grow} (h : g.Win p grow) (coalition : Nat → S → B)
    (s : S) (i : g.init s) :
    ∃ f : Nat → S, f 0=s ∧
      (∀ n, ∃ e,g.exec p (f n) (coalition n (f n)) e (f (n+1)) ∧
        g.permit (f n) (coalition n (f n)) e (f (n+1))) ∧
      (grow=true → ∀ k, Often (g.above k) f) := by
  let U := {x : S // g.region p x}
  have a (n : Nat) (x : U) : ∃ y : U, ∃ e,g.exec p x.val (coalition n x.val) e y.val := by
    obtain ⟨e,t,l⟩ := h.total _ x.property (coalition n x.val)
    exact ⟨⟨t,.more x.property ⟨_,e,l⟩⟩,e,l⟩
  let u : Nat → U := Nat.rec ⟨s,.start i⟩ (fun n x => (a n x).choose)
  have edge (n) : ∃ e,g.exec p (u n).val (coalition n (u n).val) e (u (n+1)).val :=
    (a n (u n)).choose_spec
  refine ⟨fun n => (u n).val,rfl,?_,?_⟩
  · intro n
    obtain ⟨e,v⟩ := edge n
    exact ⟨e,v,h.safe _ (u n).property _ _ _ v⟩
  · intro q k
    apply h.high q k
    exact ⟨i,fun n => ⟨_,edge n⟩⟩
end Shield.Game
