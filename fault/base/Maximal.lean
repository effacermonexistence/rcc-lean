import Amend
namespace Mutable
open Endo Endo.Change Endo.Robust Endo.Sensors
variable {V X A Y U E Q : Type} (B : Arena V U E)
  (J : Interface V X A Y) (D : Spec)

def viable (g : Nat) (v : V) := ∃ W,maintains B J D W ∧ W g v
def legalAction (g : Nat) (v : V) (a : U) :=
  ∀ e,viable B J D (g+1) (B.apply v a e)
theorem unfoldCore (g v) : viable B J D g v ↔
    ready B J D g v ∧ ∃ a,legalAction B J D g v a := by
  constructor
  · rintro ⟨W,t,z⟩
    obtain ⟨k,a,u⟩ := t g v z
    exact ⟨k,a,fun e => ⟨W,t,u e⟩⟩
  rintro ⟨r,a,t⟩
  let P := fun i w => (i=g ∧ w=v) ∨ viable B J D i w
  refine ⟨P,?_,.inl ⟨rfl,rfl⟩⟩
  rintro i w (⟨rfl,rfl⟩|⟨W,p,z⟩)
  · exact ⟨r,a,fun e => .inr (t e)⟩
  obtain ⟨k,b,u⟩ := p i w z
  exact ⟨k,b,fun e => .inr ⟨W,p,u e⟩⟩

theorem criterion [Nonempty E] (h : Nested J.plant J.data) :
    possible B J D ↔ viable B J D 0 B.G.root := by
  rw [synthesis _ _ _ h]
  exact ⟨fun ⟨W,i,s⟩ => ⟨W,s,i⟩,fun ⟨W,s,i⟩ => ⟨W,i,s⟩⟩

variable (L : Law V Q U)
theorem inside [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data)
    (w : secure B J D L) {g v} (a : Visit B L g v) : viable B J D g v := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  exact ⟨Visit B L,fun i u k => ⟨(allEdits _ _ _ _ h).mp w i u k,
      L i u q,fun e => .next k q e⟩,a⟩

theorem everyChoice [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data)
    (w : secure B J D L) {g v} (z : Visit B L g v) (q : Q) :
    legalAction B J D g v (L g v q) :=
  fun e => inside B J D L h w (.next z q e)

-- A rule is constrained only on states it can actually reach.
theorem exact [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data) :
    secure B J D L ↔ viable B J D 0 B.G.root ∧
    ∀ g v,Visit B L g v → ∀ q,legalAction B J D g v (L g v q) := by
  constructor
  · intro w
    exact ⟨inside _ _ _ _ h w .root,fun _ _ a => everyChoice _ _ _ _ h w a⟩
  rintro ⟨r,s⟩
  apply (allEdits _ _ _ _ h).mpr
  intro i x t
  apply ((unfoldCore _ _ _ _ _).mp _).1
  cases t with
  | root => exact r
  | next k q e => exact s _ _ k q e

-- A proposed action already in the maximal menu is never altered.
open Classical in
noncomputable def shield : Law V U U := fun g v a =>
  if legalAction B J D g v a then a else
    if h : viable B J D g v then ((unfoldCore B J D g v).mp h).2.choose else a

theorem keeps {g v a} (h : legalAction B J D g v a) : shield B J D g v a=a := by
  unfold shield;rw [if_pos h]

theorem enabled {g v} (h : viable B J D g v) (q : U) :
    legalAction B J D g v (shield B J D g v q) := by
  unfold shield
  split
  next a => exact a
  exact ((unfoldCore B J D g v).mp h).2.choose_spec

theorem rangeExact {g v} (h : viable B J D g v) (a : U) :
    (∃ q, shield B J D g v q=a) ↔ legalAction B J D g v a :=
  ⟨fun ⟨q,t⟩ => t ▸ enabled B J D h q,fun z => ⟨a,keeps B J D z⟩⟩

theorem install [Nonempty E] [Nonempty U] (h : Nested J.plant J.data) :
    secure B J D (shield B J D) ↔ possible B J D := by
  rw [criterion _ _ _ h]
  constructor
  · exact fun w => inside _ _ _ _ h w .root
  intro r
  apply (allEdits _ _ _ _ h).mpr
  intro g v t
  have s := least B (shield B J D) (P:=viable B J D) r
    (fun _ _ a q e => enabled _ _ _ a q e) t
  exact ((unfoldCore _ _ _ _ _).mp s).1

theorem contains [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data)
    (w : secure B J D L) {g v} (a : Visit B L g v) :
    Visit B (shield B J D) g v := by
  induction a with
  | root => exact .root
  | @next i x k q e ih =>
    have y := Visit.next ih (L i x q) e
    rw [keeps _ _ _ (everyChoice _ _ _ _ h w k q)] at y
    exact y

-- Membership in the shield at a reachable state is exactly participation
-- in some sound installed law, not a test on the successor alone.
theorem maximal [Nonempty E] [Nonempty U] (h : Nested J.plant J.data)
    (w : possible B J D) (g v) (a : U) :
    (Visit B (shield B J D) g v ∧ legalAction B J D g v a) ↔
    ∃ M : Law V U U,secure B J D M ∧ Visit B M g v ∧ ∃ q,M g v q=a := by
  constructor
  · rintro ⟨t,b⟩
    exact ⟨_,(install _ _ _ h).mpr w,t,a,keeps _ _ _ b⟩
  rintro ⟨M,k,t,q,rfl⟩
  exact ⟨contains _ _ _ _ h k t,everyChoice _ _ _ _ h k t q⟩
end Mutable
