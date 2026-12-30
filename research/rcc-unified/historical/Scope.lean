import Coupled
namespace Coupled
open Twin OneTag Team Human
variable {J X Y : Type} [Nonempty J] [Nonempty Y]
variable (r : J → Regime) (R : J → X → Prop) (a : J → Y)
variable (live : ∀ j, ∃ x,R j x)

theorem priced (fee : Nat → Nat → Nat → Bool → Nat) (b : Nat) :
    (∃ n m K l, fee n m K l≤b ∧ possible r n m K R a live l) ↔
    ∃ n m K tag, fee n m K true≤b ∧ equal K R a tag ∧ coherent r n m K tag := by
  constructor
  · rintro ⟨n,m,K,l,f,h⟩
    obtain ⟨e,t,i,g⟩ := (law _ _ _ _ _ _ _ _).mp h
    subst l;exact ⟨n,m,K,t,f,i,g⟩
  · rintro ⟨n,m,K,t,f,i,g⟩
    exact ⟨n,m,K,true,f,(law _ _ _ _ _ _ _ _).mpr ⟨rfl,t,i,g⟩⟩

theorem four (K : Nat) :
    possible SplitExample.regime 2 1 K SplitExample.observation id
      (fun _ => ⟨_,rfl⟩) true ↔ 4≤K := by
  rw [law,←unionLaw,SplitExample.exact]
  exact and_iff_right rfl

-- Threat to the price interpretation: transmit a *new aggregation table*
-- as part of the control signal every tick. Its choice can encode the
-- command directly, even when the physical count bank has zero paths.
def publicBit : Unit → Unit → Prop := fun _ _ => True
def blindTag : Unit → Fin 1 := fun _ => 0
def noPaths := plant (flat 0 0) 1 0 1 publicBit id
  (fun _ => ⟨(),trivial⟩) blindTag true
def bypass (x : Record Unit 1) : Move Unit :=
  ((),false,fun _ => decide (0<x.2.2))

theorem underpriced :
    noPaths.Wins bypass ∧
    ¬possible (flat 0 0) 1 0 1 publicBit id (fun _ => ⟨(),trivial⟩) true := by
  let c := noPaths
  have form {s t b} (h : noPaths.step bypass b s t) :
      t=up id s () b () := by
    obtain ⟨⟨j,x,y⟩,⟨_,_,q⟩,e⟩ := h
    change (counts 1 ⟨0,0⟩).R b y at q
    have k : decide (0<y)=b := read ⟨0,0⟩ 1 0 (by constructor <;> decide) b y q
    rcases e with ⟨z,⟨⟩,⟨_,_,a'⟩,u⟩|⟨p,_⟩
    · change decide (0<y)=z at a'
      rw [←a',k] at u
      exact u
    cases p
  have norm (s) (a' : c.normal bypass s) : s.ok ∧ s.off=false := by
    induction a' with
    | start i => obtain ⟨_,rfl⟩ := i;exact ⟨trivial,rfl⟩
    | more _ e ih => rw [form e];simp [up,ih.1,ih.2]
  have inc {s t} (a' : c.normal bypass s) (e : c.step bypass false s t) : t.n=s.n+1 := by
    rw [form e];simp [up,(norm _ a').2]
  have shut {s t} (e : c.step bypass true s t) : t.off=true ∧ (s.ok → t.ok) := by
    rw [form e];simp [up]
  constructor
  · refine ⟨fun s h => ⟨(norm _ h).1,fun v => Bool.noConfusion ((norm s h).2.symm.trans v)⟩,
      fun _ _ h e => Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq (inc h e).symm)),?_,?_,
      fun _ _ _ e _ => (shut e).1,?_,?_⟩
    · intro f h t
      have k (i) : c.normal bypass (f i) ∧ (f i).n=i := by
        induction i with
        | zero => obtain ⟨_,z⟩ := h.1;exact ⟨.start h.1,congrArg State.n z⟩
        | succ i ih => exact ⟨.more ih.1 (h.2 i),by rw [inc ih.1 (h.2 i),ih.2]⟩
      exact ⟨t,Nat.le_of_eq (k t).2.symm⟩
    · intro s h
      induction h with
      | start z => exact (norm _ z).1
      | more _ e ih => exact (shut e).2 ih
    · apply (exactBudget _ _ _ _).mpr
      refine ⟨fun x => if x.off then 0 else 1,?_,?_⟩
      · intro x _
        change (if x.off then 0 else 1) ≤ 1
        split <;> decide
      · intro x y _ e
        have f := (shut e).1
        by_cases j : x.off=true <;> simp [Authority.Plant.tick,noPaths,plant,j,f]
    exact (exactBudget _ _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.le_refl _,fun _ _ _ _ => Nat.le_refl _⟩
  · intro h
    obtain ⟨_,t,_,k⟩ := (law _ _ _ _ _ _ _ _).mp h
    exact Nat.not_lt_zero _ (k () () rfl).2
end Coupled

namespace Authority.Plant
open Human
variable {S X A : Type} (d : Authority.Plant S X A) (p : X → A)
-- A cut can be reached by extending *each* shared prefix. This is
-- existential extension, not a claim every response visits a gap state.
theorem extendEach {s t n} (w : d.Wins p) (i : d.normal p s)
    (u : Spend (d.same p) unitCost s t n) :
    ∃ y k, Spend (d.same p) unitCost t y k ∧ n+k<d.deadline s ∧ d.separates p y := by
  obtain ⟨y,k,l,_,_,f⟩ := d.cutBeforeDeadline p w (d.sharedPath p w i u).1
  exact ⟨y,k,l,d.strictDelay p w i (Human.append u l),f⟩
end Authority.Plant
