import Deadline

/- A directed discrete-time upper envelope for *new authority* after retirement.
Each edge from time t to t+1 is a possible one-step transfer, including retention.
Every host choice can vary over time. Paths absent from the graph are not checked. -/
namespace Separation
open Window
variable {V : Type}

structure Net (V : Type) where
  inject : Nat → V → Prop
  link : Nat → V → V → Prop
  sink : V → Prop

abbrev Signal (V : Type) := Nat → V → Prop

structure Admissible (G : Net V) (x : Signal V) : Prop where
  initial : ∀ v, x 0 v → G.inject 0 v
  causal : ∀ t v, x (t+1) v → G.inject (t+1) v ∨ ∃ u, x t u ∧ G.link t u v

inductive Path (G : Net V) : Nat → V → Prop
  | source {t v} : G.inject t v → Path G t v
  | relay {t u v} : Path G t u → G.link t u v → Path G (t+1) v

def Isolated (G : Net V) : Prop :=
  ∀ x, Admissible G x → ∀ t v, G.sink v → ¬ x t v

structure Cut (G : Net V) (side : Signal V) : Prop where
  contains : ∀ t v, G.inject t v → side t v
  closed : ∀ t u v, side t u → G.link t u v → side (t+1) v
  excludes : ∀ t v, G.sink v → ¬side t v

theorem reachableTrace (G : Net V) : Admissible G (Path G) := by
  constructor
  · intro v h
    cases h with
    | source e => exact e
  intro t v h
  cases h with
  | source e => exact Or.inl e
  | relay p e => exact Or.inr ⟨_,p,e⟩

theorem boundedByCut {G : Net V} {side x : Signal V}
    (c : Cut G side) (a : Admissible G x) : ∀ t v, x t v → side t v := by
  intro t
  induction t with
  | zero => exact fun v h => c.contains 0 v (a.initial v h)
  | succ t ih =>
    intro v h
    rcases a.causal t v h with e | ⟨u,r,l⟩
    · exact c.contains _ v e
    · exact c.closed t u v (ih u r) l

theorem cutIff (G : Net V) : Isolated G ↔ ∃ side, Cut G side := by
  constructor
  · intro h
    exact ⟨Path G, fun _ _ e => Path.source e, fun _ _ _ p l => Path.relay p l,
      h (Path G) (reachableTrace G)⟩
  rintro ⟨_,c⟩ x a t v k h
  exact c.excludes t v k (boundedByCut c a t v h)

theorem pathIff (G : Net V) :
    Isolated G ↔ ∀ t v, G.sink v → ¬Path G t v := by
  constructor
  · exact fun h => h _ (reachableTrace G)
  · intro h
    exact (cutIff _).mpr ⟨Path G,fun _ _ e => .source e,fun _ _ _ p l => .relay p l,h⟩

-- For an actual system the graph may be a strict overapproximation.
-- Inclusion suffices for safety. The converse needs realizable witnesses.
def ClearOn (G : Net V) (realized : Signal V → Prop) :=
  ∀ x, realized x → ∀ t v, G.sink v → ¬x t v

theorem actualTransfer {G : Net V} {realized : Signal V → Prop}
    (cover : ∀ x, realized x → Admissible G x)
    (iso : Isolated G) : ClearOn G realized :=
  fun x hx => iso x (cover x hx)

theorem actualIff {G : Net V} {realized : Signal V → Prop}
    (cover : ∀ x, realized x → Admissible G x)
    (realizes : ∀ t v, G.sink v → Path G t v → ∃ x, realized x ∧ x t v) :
    ClearOn G realized ↔ Isolated G := by
  refine ⟨?_,actualTransfer cover⟩
  intro h
  apply (pathIff G).mpr
  intro t v s p
  obtain ⟨x,hx,k⟩ := realizes t v s p
  exact h x hx t v s k

-- Version-by-version snapshot cuts need not form a temporal cut.
inductive Node | host | buffer | output
open Node
def switched : Net Node where
  inject _ v := v=host
  sink v := v=output
  link t u v := (t=0 ∧ u=host ∧ v=buffer) ∨ (t>0 ∧ u=buffer ∧ v=output)

def snapshot (G : Net V) (s : Nat) : Net V :=
  ⟨fun _ => G.inject s,fun _ => G.link s,G.sink⟩

theorem eachSnapshot (s : Nat) : Isolated (snapshot switched s) := by
  apply (cutIff _).mpr
  refine ⟨fun _ v => v=host ∨ (s=0 ∧ v=buffer),?_,?_,?_⟩
  · intro t v h;exact Or.inl h
  · intro t u v a b
    change (s=0 ∧ u=host ∧ v=buffer) ∨ (s>0 ∧ u=buffer ∧ v=output) at b
    rcases b with ⟨z,_,e⟩ | ⟨w,h,_⟩
    · exact Or.inr ⟨z,e⟩
    · rcases a with k | ⟨z,_⟩
      · exact absurd (k.symm.trans h) (by intro t; cases t)
      · omega
  intro t v b
  change v=output at b
  subst v
  simp

theorem acrossChange : ¬Isolated switched := by
  have a : Path switched 0 host := .source rfl
  have b : Path switched 1 buffer := .relay a (.inl ⟨rfl,rfl,rfl⟩)
  have d : Path switched 2 output := .relay b (.inr ⟨by decide,rfl,rfl⟩)
  exact fun h => (pathIff _).mp h 2 output rfl d

theorem snapshotGap : (∀ t, Isolated (snapshot switched t)) ∧ ¬Isolated switched :=
  ⟨eachSnapshot,acrossChange⟩

-- Same output graph available to a host-only monitor, but different plant.
def quietNet : Net Node := ⟨fun _ v => v=host,fun _ _ _ => False,fun v => v=output⟩

theorem quietIsolated : Isolated quietNet := by
  apply (cutIff _).mpr
  exact ⟨fun _ v => v=host,fun _ _ h => h,fun _ _ _ _ l => False.elim l,
    fun _ _ s h => absurd (Eq.trans (Eq.symm (show _=output from s)) h)
      (by intro x;cases x)⟩

theorem notIdentifiable {Obs : Type} (log : Net Node → Obs)
    (equalLogs : log quietNet = log switched) :
    ¬∃ test : Obs → Bool, ∀ G, test (log G)=true ↔ Isolated G := by
  rintro ⟨test,h⟩
  have ok := (h quietNet).mpr quietIsolated
  rw [equalLogs] at ok
  exact acrossChange ((h switched).mp ok)

-- With only an inclusion certificate, a graph path may be spurious.
theorem conservativeGap :
    (∃ actual : Signal Node → Prop, (∃ x, actual x) ∧
     (∀ x, actual x → Admissible switched x) ∧ ClearOn switched actual) ∧
     ¬Isolated switched := by
  refine ⟨⟨fun x => x=(fun _ v => v=host),⟨_,rfl⟩,?_,?_⟩,acrossChange⟩
  · rintro x rfl
    exact ⟨fun _ e => e, fun _ _ e => Or.inl e⟩
  rintro x rfl t v k a
  change v=output at k
  exact absurd (k.symm.trans a) (by intro e; cases e)
end Separation
