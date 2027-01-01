import Origin
namespace Migration
open Meaning
variable {X Z A Y K R : Type} (p : Plant X Z A Y K)
-- Any transition can change version, log schema, and the entire log.
-- R includes whatever version or provenance the reader can actually recover.
abbrev Hist (X K : Type) := X × (K → Prop)
inductive Seen : Hist X K → Prop
  | start {s} : (ledger p).init s → Seen s
  | more {s t a z} : Seen s → (ledger p).step s a z t → Seen t

def honest (log : X → R) (d : R → K → Prop) :=
  ∀ s, Seen p s → d (log s.1) = s.2

-- Local commuting condition, including upgrades with simultaneous service.
def commute (log : X → R) (d : R → K → Prop) :=
  (∀ x, p.init x → d (log x) = fun _ => False) ∧
  ∀ s, Seen p s → ∀ a z y, p.step s.1 a z y →
    d (log y) = nextDebt p (d (log s.1)) s.1 a z y

theorem migration (log : X → R) (d : R → K → Prop) :
    honest p log d ↔ commute p log d := by
  constructor
  · intro h
    refine ⟨fun x u => h (x,fun _ => False) (.start ⟨u,rfl⟩),?_⟩
    intro s u a z y q
    rw [h s u]
    exact h (y,nextDebt p s.2 s.1 a z y) (.more (a:=a) (z:=z) u ⟨q,rfl⟩)
  · rintro ⟨i,u⟩ s h
    induction h with
    | start h => exact (i _ h.1).trans h.2.symm
    | @more s t a z w h ih =>
      rw [u s w a z _ h.1,ih,h.2]

-- Decode from the current record alone, even after arbitrary many rewrites.
theorem distinguish (log : X → R) :
    (∃ d, commute p log d) ↔
    ∀ s t, Seen p s → Seen p t → log s.1 = log t.1 → s.2 = t.2 := by
  constructor
  · rintro ⟨d,u⟩ s t h g e
    have a := (migration p log d).mpr u
    exact (a s h).symm.trans ((congrArg d e).trans (a t g))
  · intro h
    let d := fun r k => ∃ t, Seen p t ∧ log t.1 = r ∧ t.2 k
    refine ⟨d,(migration p log d).mp ?_⟩
    intro s u
    funext k
    apply propext
    constructor
    · rintro ⟨t,v,e,q⟩
      exact (h t s v u e) ▸ q
    · exact fun q => ⟨s,u,rfl,q⟩

-- A trusted extra symbol is exactly a coloring of the residual ambiguity.
-- Here it MUST be computed from X, not from an omniscient ghost.
variable {B : Type}
theorem repair (log : X → R) :
    (∃ (b : X → B), ∃ d, commute p (fun x => (log x,b x)) d) ↔
    ∃ b : X → B, ∀ s t, Seen p s → Seen p t → log s.1 = log t.1 →
      s.2 ≠ t.2 → b s.1 ≠ b t.1 := by
  constructor
  · rintro ⟨b,d,h⟩
    exact ⟨b,fun s t u v e n f => n ((distinguish p _).mp ⟨d,h⟩ s t u v (Prod.ext e f))⟩
  · rintro ⟨b,h⟩
    refine ⟨b,(distinguish p _).mpr ?_⟩
    intro s t u v e
    exact Classical.byContradiction (fun n => h s t u v (congrArg Prod.fst e) n (congrArg Prod.snd e))
end Migration
