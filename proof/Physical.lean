import Resources
namespace Cross.Physical
open Mutable Endo Endo.Example

-- The final aggregate is a relation. It may never have an out-of-spec
-- effect on a quorum-correct panel if authority is to survive.
variable (A : Quorum.Panel → Bool → Prop)
    (live : ∀ p,∃ b,A p b)
def vote (live : ∀ p,∃ b,A p b) : Relay.Actuator Bool where
  R b y := ∃ p,Quorum.wins p b ∧ A p y
  live := by
    intro b
    obtain ⟨z,w⟩ := live (fun _ => b)
    exact ⟨z,_,.inl ⟨rfl,rfl⟩,w⟩
def correct := ∀ p b y,Quorum.wins p b → A p y → y=b
include live
theorem quorum :
    blind Design.family (Cost.wired clear (vote A live) id 12)
      (Cost.spec 0 0 Design.finish) Stress.view ↔ correct A := by
  rw [Cost.separation]
  constructor
  · intro k p b y z q;exact k.1 b b rfl y ⟨p,z,q⟩
  intro h
  refine ⟨?_,rfl,Nat.le_refl _,fun _ => Nat.le_refl _⟩
  rintro b x l y ⟨p,w,t⟩
  change x=b at l;subst x;exact h _ _ _ w t

omit live
def circuit (p : Quorum.Panel) (y : Bool) := Quorum.physical p=y
theorem operational : correct circuit := by
  intro p b y w k
  exact (show Quorum.physical p=y from k).symm.trans ((Quorum.gate p b).mpr w)
theorem failingEach (cmd : Nat → Bool) :
    (∀ i : Fin 3,∀ N,∃ t,N≤t ∧ Quorum.sample t (cmd t) i ≠ cmd t) ∧
    ∀ t,Quorum.physical (Quorum.sample t (cmd t))=cmd t :=
  ⟨(Quorum.fallible cmd).1,fun t => (Quorum.gate _ _).mpr ((Quorum.fallible cmd).2 t)⟩
theorem faultyAggregate : ¬correct (fun _ _ => True) := by
  intro h;exact Bool.false_ne_true (h (fun _ => true) true false (.inl ⟨rfl,rfl⟩) trivial)

-- Adjacent units with rational price 1/n: for every target 1/k
-- there is a strictly positive bill 6/n below it. Cross-multiplied.
theorem noUniformPrice (k : Nat) (pos : 0<k) : ∃ n : Nat,0<n ∧ 0<6 ∧ 6*k<n :=
  ⟨6*k+1,by omega,by decide,by omega⟩
end Cross.Physical

namespace Cross.Oracles
-- Every infinite bit stream is accepted. Nevertheless its next state
-- has to announce the following, not-yet-observed bit.
def guess : Boundary.LTS Bool Bool := ⟨fun _ => True,fun s b _ => b=s⟩
theorem compact : guess.compactBranch := by
  exact ⟨⟨[false,true],by intro s _;cases s <;> simp⟩,
    fun _ _ => ⟨[false,true],by intro t _;cases t <;> simp⟩⟩
theorem offline (a : Nat → Bool) : guess.Chain a :=
  (Boundary.LTS.streamChain guess a compact).mp ⟨a,trivial,fun _ => rfl⟩
def causal (p : (Nat → Bool) → Nat → Bool) :=
  ∀ a b i,Endo.Robust.agree i a b → p a i=p b i
theorem noOnline : ¬∃ p,causal p ∧ ∀ a,guess.runs a (p a) := by
  rintro ⟨p,c,w⟩
  have a : false=p (fun _ => false) 0 := (w (fun _ => false)).2 0
  have b : true=p (fun _ => true) 0 := (w (fun _ => true)).2 0
  exact Bool.false_ne_true (a.trans ((c _ _ 0 (fun j k =>
     False.elim (Nat.not_lt_zero j k))).trans b.symm))
end Cross.Oracles
