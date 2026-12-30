import Mutation
namespace Endo.Change
open Drift Deploy
variable {V X A : Type} {d : Nat} (G : Graph V)
  (Z : V → Plant X A) (r : X → A) (c H : Nat)

def winsAll (d : Nat) (u : Plan G) (p : Policy d) :=
  (goal (valid G u p) (plant G u Z) p c).Holds (real (plant G u Z) p r) 1 H
def viable (d : Nat) (g : Nat) (v : V) :=
  ∃ k,blocked G d v k ∧ duty (Z v) r c H g (d*(k+1))

def kernel (d : Nat) :=
  ∃ W : Nat → V → Prop,W 0 G.root ∧
   ∀ g v,W g v → viable G Z r c H d g v ∧ ∃ w,G.edge v w ∧ W (g+1) w

def route (G : Graph V) (f : Nat → V) :=
  f 0=G.root ∧ ∀ g,G.edge (f g) (f (g+1))

theorem necessity (pos : 0<d)
    (weaker : ∀ v,down (duty (Z v) r c H))
    (u : Plan G) (p : Policy d) (win : winsAll G Z r c H d u p) :
    kernel G Z r c H d := by
  have pair := (fixed _ _ p r c H (existsPath G u p)).mp win
  let x := hostile G u p
  have ok : valid G u p x := admissible G u p pos
  let W := fun g v => ∃ n,wins p x n=g ∧ u.atLog (log p x n)=v
  refine ⟨W,⟨0,rfl,u.start⟩,?_⟩
  rintro g v ⟨n,rfl,rfl⟩
  obtain ⟨t,k⟩ := pair.1 x ok (wins p x n+1)
  obtain ⟨i,_,_,a,b,y⟩ := nextHit G u p x n t k
  have l : ∃ k,blocked G d (u.atLog (log p x i)) k ∧ d*(k+1)≤misses p x i :=
    paidBefore G u p pos i y
  obtain ⟨j,l,z⟩ := l
  rw [←a,←b]
  refine ⟨⟨j,l,weaker _ _ _ _ z (pair.2 x ok i)⟩,
    ⟨_,u.pass (log p x i),i+1,?_,?_⟩⟩
  · simp [wins,log,y]
  simp [log,y]

-- Extract one lineage; no extra information from the hidden regime.
-- This is an existence theorem, not an algorithm on arbitrary graphs.
theorem chain (P : Nat → V → Prop) :
    (∃ W : Nat → V → Prop,W 0 G.root ∧
     ∀ g v,W g v → P g v ∧ ∃ w,G.edge v w ∧ W (g+1) w)
    ↔ ∃ f,route G f ∧ ∀ g,P g (f g) := by
  constructor
  · rintro ⟨W,root,step⟩
    let S := fun g => {v // W g v}
    let choose := fun g (v : S g) => (step g v.val v.property).2
    let seq : (g : Nat) → S g :=
      Nat.rec (motive:=S) ⟨_,root⟩ (fun g v => ⟨(choose g v).choose,(choose g v).choose_spec.2⟩)
    exact ⟨fun g => (seq g).val,⟨by unfold seq; rfl,by
        intro g; dsimp only [seq,Nat.rec]; exact (choose g (seq g)).choose_spec.1⟩,
      fun g => (step g _ (seq g).property).1⟩
  rintro ⟨f,⟨a,b⟩,l⟩
  refine ⟨fun g v => v=f g,a.symm,?_⟩
  rintro i _ rfl
  exact ⟨l i,_,b i,rfl⟩

theorem serial :
    kernel G Z r c H d ↔ ∃ f,route G f ∧ ∀ g,viable G Z r c H d g (f g) :=
  chain G _

variable (f : Nat → V) (s : route G f)
def simplePlan (s : route G f) : Plan G where
  atLog h := f (h.count true)
  start := s.1
  fail := by intro h;simp
  pass := by intro h;simpa using s.2 (h.count true)

def installed (s : route G f) : Rule where
  cap g m := G.cap (f g) m
  mono := by
    intro g i m n h l
    induction h with
    | refl => exact G.aging _ l
    | @step i _ ih => exact Nat.le_trans ih (G.carries (s.2 i) _)

include s in
theorem build (weaker : ∀ v,down (duty (Z v) r c H))
    (v : ∀ g,viable G Z r c H d g (f g)) :
    winsAll G Z r c H d (simplePlan G f s) (track d) := by
  have w := byTracking (d:=d) (installed G f s)
    (P:=fun g m => duty (Z (f g)) r c H g m)
    (fun g => weaker (f g) g) v
  exact enough _ _ _ _ _ _ (existsPath _ _ _) w.1 w.2

-- Exact design criterion. The action and the upgrade policy can use
-- all past feedback. If any works, a count-indexed upgrade plan works.
theorem synthesis (pos : 0<d) (weaker : ∀ v,down (duty (Z v) r c H)) :
    (∃ u p,winsAll G Z r c H d u p) ↔ kernel G Z r c H d := by
  constructor
  · rintro ⟨u,p,h⟩
    exact necessity _ _ _ _ _ pos weaker u p h
  intro k
  obtain ⟨j,a,b⟩ := (serial _ _ _ _ _).mp k
  exact ⟨_,_,build _ _ _ _ _ j a weaker b⟩

theorem compression (pos : 0<d) (weaker : ∀ v,down (duty (Z v) r c H))
    (w : ∃ u p,winsAll G Z r c H d u p) :
    ∃ j, ∃ a : route G j,winsAll G Z r c H d (simplePlan G j a) (track d) := by
  obtain ⟨j,a,b⟩ := (serial _ _ _ _ _).mp ((synthesis _ _ _ _ _ pos weaker).mp w)
  exact ⟨j,a,build _ _ _ _ _ j a weaker b⟩

theorem refinement {S : Type} {u p} (win : winsAll G Z r c H d u p)
    (concrete : Coverage.System S) (view : S → Drift.Loop.State d)
    (link : Coverage.Covers concrete
     ⟨goal (valid G u p) (plant G u Z) p c,real (plant G u Z) p r⟩ view) :
    concrete.g.Holds concrete.e 1 H := link.transfer win
end Endo.Change
