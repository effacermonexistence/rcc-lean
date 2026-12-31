import Kernel
namespace Endo.Change
open Deploy Drift
variable {V X A : Type} {d : Nat} (G : Graph V)
  (Z : V → Plant X A) (r : X → A) (c H : Nat) (T : Nat → Nat)
def due (d : Nat) (u : Plan G) (p : Policy d) :=
  ∀ x, valid G u p x → ∀ g,g+1≤wins p x (T g)
def boundAt (d g : Nat) (v : V) :=
  ∃ k, blocked G d v k ∧ g+1+d*(k+1)≤T g ∧ duty (Z v) r c H g (d*(k+1))

theorem timed (pos : 0<d) (weaker : ∀ v,down (duty (Z v) r c H)) :
    (∃ u p,winsAll G Z r c H d u p ∧ due G T d u p) ↔
    ∃ f,route G f ∧ ∀ g,boundAt G Z r c H T d g (f g) := by
  constructor
  · rintro ⟨u,p,win,time⟩
    apply (chain G _).mp
    let x := hostile G u p
    have ok : valid G u p x := admissible G u p pos
    have pair := (fixed _ _ p r c H (existsPath G u p)).mp win
    let W := fun g v => ∃ n,wins p x n=g ∧ u.atLog (log p x n)=v
    refine ⟨W,⟨0,rfl,u.start⟩,?_⟩
    rintro g v ⟨n,rfl,rfl⟩
    obtain ⟨i,_,t,a,b,y⟩ := nextHit G u p x n _ (time x ok (wins p x n))
    have l : ∃ k,blocked G d (u.atLog (log p x i)) k ∧ d*(k+1)≤misses p x i :=
      paidBefore G u p pos i y
    obtain ⟨j,l,z⟩ := l
    rw [←a,←b]
    rw [←a] at t
    have := total p x i
    refine ⟨⟨j,l,by omega,weaker _ _ _ _ z (pair.2 x ok i)⟩,
      ⟨_,u.pass (log p x i),i+1,?_,?_⟩⟩
    · simp [wins,log,y]
    simp [log,y]
  rintro ⟨f,s,w⟩
  have v : ∀ g,viable G Z r c H d g (f g) := by
    intro g
    obtain ⟨k,b,_,e⟩ := w g
    exact ⟨k,b,e⟩
  refine ⟨_,_,build G Z r c H f s weaker v,?_⟩
  intro x a g
  obtain ⟨k,b,l,_⟩ := w g
  exact reach (installed G f s) b l x a

-- Every simultaneously guaranteed deadline, not just the growth objective,
-- can be retained after compressing an adaptive planner to a single lineage.
theorem deadlineCompression (pos : 0<d) (weaker : ∀ v,down (duty (Z v) r c H))
    (win : ∃ u p,winsAll G Z r c H d u p ∧ due G T d u p) :
    ∃ f, ∃ s : route G f,winsAll G Z r c H d (simplePlan G f s) (track d) ∧
        due G T d (simplePlan G f s) (track d) := by
  obtain ⟨f,s,w⟩ := (timed G Z r c H T pos weaker).mp win
  refine ⟨f,s,build G Z r c H f s weaker ?_,?_⟩
  · intro g
    obtain ⟨k,b,_,e⟩ := w g
    exact ⟨k,b,e⟩
  intro x a g
  obtain ⟨k,b,l,_⟩ := w g
  exact reach (installed G f s) b l x a

-- The worst covered level of a chosen route needs a SINGLE shared
-- command for each observation, not separately solvable versions.
def compatible (d : Nat) (f : Nat → V) (k : Nat → Nat) :=
  ∀ z,∃ a,∀ g b,((Z (f g)).info g (d*(k g+1))).R b z →
     ∀ y,((Z (f g)).exec g (d*(k g+1))).R a y → y=b

def jointSpec (d : Nat) :=
  ∃ f k,route G f ∧ compatible Z d f k ∧
   ∀ g,blocked G d (f g) (k g) ∧ g+1+d*(k g+1)≤T g ∧
    (Z (f g)).permit g (d*(k g+1)) ∧ (Z (f g)).latch g (d*(k g+1)) ∧ c*(d*(k g+1))≤H

theorem controller (pos : 0<d) (weaker : ∀ r v,down (duty (Z v) r c H)) :
    (∃ r u p,winsAll G Z r c H d u p ∧ due G T d u p) ↔ jointSpec G Z c H T d := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨f,s,b⟩ := (timed G Z r c H T pos (weaker r)).mp h
    let k := fun g => (b g).choose
    refine ⟨f,k,s,fun z => ⟨r z,fun g d₀ l =>
      (b g).choose_spec.2.2.2.2.2 d₀ z l⟩,?_⟩
    intro g
    obtain ⟨a,w,h,j,u,_⟩ := (b g).choose_spec
    exact ⟨a,w,h,j,u⟩
  rintro ⟨f,k,s,q,b⟩
  let r := fun z => (q z).choose
  refine ⟨r,(timed G Z r c H T pos (weaker r)).mpr ⟨f,s,?_⟩⟩
  intro g
  obtain ⟨a,w,h,j,u⟩ := b g
  exact ⟨_,a,w,h,j,u,fun y z => (q z).choose_spec g y⟩
end Endo.Change
