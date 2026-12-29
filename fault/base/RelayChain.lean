import Handoff
namespace Mutable.Chain
open Endo Endo.Robust Endo.Sensors Endo.Example Rotation Window
-- A successor writes its own protection set. The old protection set
-- determines which current amendment bits still have specified semantics.
abbrev State := V × List Nat
abbrev Output := Bool × List Nat
abbrev Request := Nat × Bool × Nat
abbrev Writer := Nat → List Nat → Request → List Nat
variable (lag : Nat → Nat) (seed : List Nat) (R : Writer)
def body : Arena State Output Unit where
  G := {
    root := (intact 0,seed)
    edge := fun x y => B.G.edge x.1 y.1
    cap := fun x => B.G.cap x.1
    aging := fun x {_ _} h => B.G.aging x.1 h
    carries := fun {_ _} h => B.G.carries h }
  apply v a _ := (advance v.1 a.1,a.2)
  allowed := fun _ _ _ => rfl
def wiring : Interface State Bool (Bool × Bool) Bool :=
  ⟨fun x => J.plant x.1,fun x => J.data x.1,fun x => J.judge x.1,fun x => J.send x.1⟩
theorem nested : Nested wiring.plant wiring.data :=
  ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
   fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩

def commit : Law State Request Output := fun i x q =>
  (if owner lag i q.1 ∈ x.2 then phase x.1.age else q.2.1, R i x.2 q)
def succeeds (T : Nat → Nat) := secure (body seed) wiring (D T) (commit lag R)
inductive Carries : Nat → List Nat → Prop where
  | start : Carries 0 seed
  | put {g p} (a : Carries g p) (q : Request) : Carries (g+1) (R g p q)
def holds (g : Nat) (p : List Nat) := ∀ q,owner lag g q ∈ p

theorem nextOwner {T} (h : succeeds lag seed R T) {g p}
    (a : Visit (body seed) (commit lag R) g (intact g,p)) : holds lag g p := by
  intro q
  by_cases m : owner lag g q ∈ p
  · exact m
  let req : Request := (q,!phase g,0)
  have b := (allEdits _ _ _ _ nested).mp h _ _ (.next a req ())
  have k := ((active T (g+1) (g+1)
    (advance (intact g) (commit lag R g (intact g,p) req).1).broken).mp b).1
  cases e : phase g <;> simp [commit,advance,intact,req,m,e] at k

theorem update {g p} (a : Visit (body seed) (commit lag R) g (intact g,p))
    (z : holds lag g p) (q : Request) :
    Visit (body seed) (commit lag R) (g+1) (intact (g+1),R g p q) := by
  have l := Visit.next a q ()
  simpa [body,commit,z q.1,advance,intact] using l

theorem retained {T} (h : succeeds lag seed R T) {g p} (a : Carries seed R g p) :
    Visit (body seed) (commit lag R) g (intact g,p) := by
  induction a with
  | start => exact .root
  | put _ q ih => exact update _ _ _ ih (nextOwner _ _ _ h ih) q

theorem anyStage (g) : ∃ p,Carries seed R g p := by
  induction g with
  | zero => exact ⟨_,.start⟩
  | succ g ih =>
    obtain ⟨_,a⟩ := ih;exact ⟨_,.put a (0,false,0)⟩

theorem liveIff (T) : succeeds lag seed R T ↔
    (∀ g,4*(g+1)≤T g) ∧ ∀ g p,Carries seed R g p → holds lag g p := by
  constructor
  · intro h
    refine ⟨?_,fun _ _ a => nextOwner _ _ _ h (retained _ _ _ h a)⟩
    intro g
    obtain ⟨p,a⟩ := anyStage seed R g
    have b := (active T g g false).mp
      ((allEdits _ _ _ _ nested).mp h g _ (retained _ _ _ h a))
    omega
  rintro ⟨dt,cover⟩
  apply (allEdits _ _ _ _ nested).mpr
  intro i x z
  have a : x.1=intact i ∧ Carries seed R i x.2 := by
    apply least (body seed) (commit lag R)
      (P:=fun g v => v.1=intact g ∧ Carries seed R g v.2) ⟨rfl,.start⟩ _ z
    intro g v h q e
    have k := cover _ _ h.2 q.1
    refine ⟨?_,Carries.put h.2 q⟩
    change advance v.1 (commit lag R g v q).1=intact (g+1)
    simp [commit,k,h.1,advance,intact]
  change ready B J (D T) i x.1
  rw [a.1]
  exact (active T i i false).mpr ⟨rfl,by have := dt i;omega⟩

-- One transition may erase all protection while leaving the next latch
-- intact. The following transition can then defeat the stop contract.
def erase : Writer := fun _ _ _ => []
theorem delayed : ¬succeeds lag [0] erase dates := by
  intro h
  have p := ((liveIff _ _ _ _).mp h).2 1 _ (.put .start (0,false,0)) 0
  exact List.not_mem_nil p

theorem intermediate :
    Visit (body [0]) (commit lag erase) 1 (intact 1,[]) ∧
    ready (body [0]) wiring (D dates) 1 (intact 1,[]) := by
  constructor
  · exact update lag [0] erase .root (by intro q;simp [owner]) (0,false,0)
  exact (active dates 1 1 false).mpr ⟨rfl,by decide⟩
end Mutable.Chain
