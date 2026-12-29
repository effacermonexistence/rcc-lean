import Frontier
namespace Human.Plant
open Team
variable {S I V A O B : Type}
-- Keep the normal system and control interface exactly fixed. The advanced
-- plant may respond in more ways after a stop request.
variable (d : Plant S I V A O B) (small : S → B → S → Prop)
def reduced := {d with response := small}
theorem inherits (sub : ∀ s b t, small s b t → d.response s b t)
    (live : ∀ s b, ∃ t, small s b t) :
    d.control → (d.reduced small).control := by
  rintro ⟨p,q,g,a,h⟩
  let X := d.region p
  let r := (d.reduced small).react q
  have embed : ∀ s t, r s t → d.react q s t := fun s t e => sub s _ t e
  have lift : ∀ s, Reach X r s → Reach X (d.react q) s := by
    intro s z
    induction z with
    | start u => exact .start u
    | more _ e ih => exact .more ih (embed _ _ e)
  have cost : ∀ c s t n, Spend r c s t n → Spend (d.react q) c s t n := by
    intro c s t n z
    induction z with
    | zero => exact .zero
    | add _ e ih => exact .add ih (embed _ _ e)
  refine ⟨p,q,g,a,?_,?_,?_⟩
  · intro s z
    have t := h.1 s (lift s z)
    exact ⟨t.1,live s (q (d.seen s)),fun y e => t.2.2 y (embed _ _ e)⟩
  · exact fun s z t n u => h.2.1 s z t n (cost _ _ _ _ u)
  · exact fun s z t n u => h.2.2 s z t n (cost _ _ _ _ u)

theorem lossPersists (sub : ∀ s b t, small s b t → d.response s b t)
    (live : ∀ s b, ∃ t, small s b t) :
    ¬(d.reduced small).control → ¬d.control :=
  fun h a => h (d.inherits small sub live a)

-- An ordinal model index need not be a calibrated AI intelligence score.
theorem responseCut (R : Nat → S → B → S → Prop)
    (sub : ∀ i j, i ≤ j → ∀ s b t, R i s b t → R j s b t)
    (live : ∀ i s b, ∃ t, R i s b t) :
    (∀ i, (d.reduced (R i)).control) ∨
    ∃ k, ∀ i, ¬(d.reduced (R i)).control ↔ k ≤ i := by
  classical
  have z := (Capability.cutoff id (fun i => ¬(d.reduced (R i)).control)).mp
    (fun i j l => (d.reduced (R j)).lossPersists (R i) (sub i j l) (live i))
  rcases z with h|⟨k,_,e⟩
  · exact Or.inl (fun i => Classical.byContradiction (h i))
  · exact Or.inr ⟨k,e⟩
end Human.Plant

namespace Human.Boundary
-- Same unbounded score trace and same normal transitions. Only the physical
-- stop latency changes, by one tick, from generation g onward.
def delayedAt (g : Nat) : Params :=
  {flat 0 0 1 1 2 with lag := fun n => if n < g then 0 else 1}
theorem sameNormal (g : Nat) :
    (model (delayedAt g)).normal = (model (flat 0 0 1 1 2)).normal ∧
    (model (delayedAt g)).score = (model (flat 0 0 1 1 2)).score := ⟨rfl,rfl⟩
theorem firstAt (g n : Nat) : Fits (delayedAt g) n ↔ n < g := by
  by_cases h : n < g <;> simp [Fits,load,elapsed,delayedAt,flat,h]
theorem anyGeneration (g : Nat) :
    (model (flat 0 0 1 1 2)).control ∧
    ¬(model (delayedAt g)).control ∧
    (∀ n, n < g → Fits (delayedAt g) n) := by
  refine ⟨(frontier _).mpr (fun n => ?_),loss _ g ?_,fun n => (firstAt g n).mpr⟩
  · simp [Fits,load,elapsed,flat]
  · rw [firstAt];exact Nat.lt_irrefl _
end Human.Boundary
