import Rights
import FiniteSeal
namespace BridgeWorld
open HistoryLaw
variable {S Q U A D V J C O : Type}
local notation "X" => Agency.State S (List U) Q
variable (g : Plant S Q U A D V J C O)
variable (allow : Agency.State S (List U) Q → U → J → Prop)
-- Inputs are universally quantified: each reachable augmented state is
-- paired with EVERY next context/intervention, not just a benign one.
def world : Reality.Plant Unit (X × U × A) V D (D × J × O) where
  initial _ y := g.start y.1.real y.1.duty ∧ y.1.ref=[]
  view _ y := g.visible y.1.real y.2.1
  step _ y d e t := e.1=d ∧
    g.step y.1.real y.2.1 y.2.2 d e.2.1 e.2.2 t.1.real ∧
    t.1=post g y.1 y.2.1 e.2.1 e.2.2 t.1.real
  permit _ y e t :=
    g.healthy y.1.real ∧ g.access y.1.real y.2.1 ∧
    g.process y.1.real y.2.1 y.2.2 e.1 e.2.1 e.2.2 t.1.real ∧
    (∀ c,g.direct y.2.1=some c → g.cmd e.2.1=c) ∧
    g.spec.ok y.1.duty (g.cmd e.2.1) e.2.2 ∧ allow y.1 y.2.1 e.2.1

variable (p : V → D)
theorem reach (x : X) (u : U) (a : A) :
    Reality.Reach (world g allow) p () (x,u,a) ↔ Here g p x := by
  constructor
  · suffices ∀ z, Reality.Reach (world g allow) p () z → Here g p z.1 from this _
    intro z h
    induction h with
    | @root z r =>
      rcases z with ⟨⟨s,l,q⟩,_,_⟩
      change g.start s q ∧ l=[] at r
      change Here _ _ ⟨s,l,q⟩
      rw [r.2];exact .init r.1
    | @next z e y _ t ih =>
      rw [t.2.2]
      exact .step (a:=z.2.2) ih t.2.1
  intro h
  induction h generalizing u a with
  | init k => exact .root ⟨k,rfl⟩
  | @step x i b j o s _ k ih =>
    exact .next (e:=(choose g p x i,j,o)) (ih i b) ⟨rfl,k,rfl⟩

def terminates := ¬∃ z : Nat → X, Here g p (z 0) ∧ ∀ i,delay g p (z i) (z (i+1))

theorem authority :
    Rights.respects g allow p ↔ staffed g ∧
       Reality.Safe (world g allow) p () ∧ Reality.Live (world g allow) p () ∧ terminates g p := by
  constructor
  · rintro ⟨staff,⟨h,t⟩,k⟩
    refine ⟨staff,?_,?_,t⟩
    · rintro ⟨x,u,a⟩ r ⟨d,j,o⟩ z e
      have q := (reach g allow p _ _ _).mp r
      have w := h x q u
      have s := w.2.2.2 a j o z.1.real e.2.1
      have v : d=choose g p x u := e.1
      subst d
      exact ⟨w.1,w.2.1,s.1,s.2.1,s.2.2,k _ q u a j o _ e.2.1⟩
    rintro ⟨x,u,a⟩ r
    have w := h x ((reach g allow p _ _ _).mp r) u
    obtain ⟨j,o,z,s⟩ := w.2.2.1 a
    exact ⟨(choose g p x u,j,o),(post g x u j o z,u,a),rfl,s,rfl⟩
  rintro ⟨staff,h,l,t⟩
  have read (x) (r : Here g p x) (u a j o s) (v : edge g p x u a j o s) :=
    h _ ((reach _ allow _ _ u a).mpr r) (choose g p x u,j,o) (post g x u j o s,u,a) ⟨rfl,v,rfl⟩
  refine ⟨staff,⟨?_,t⟩,?_⟩
  · intro x r u
    have go (a) : ∃ j o s,edge g p x u a j o s := by
      obtain ⟨e,y,k⟩ := l _ ((reach _ allow _ _ u a).mpr r)
      exact ⟨e.2.1,e.2.2,y.1.real,k.2.1⟩
    obtain ⟨a⟩ := staff.1
    obtain ⟨j,o,s,k⟩ := go a
    have v := read _ r _ _ _ _ _ k
    refine ⟨v.1,v.2.1,go,?_⟩
    intro i j' o' s' k'
    have m := (read _ r u i j' o' s' k').2.2
    exact ⟨m.1,m.2.1,m.2.2.1⟩
  exact fun _ r u a j o s e => (read _ r u a j o s e).2.2.2.2.2

-- A finite certificate of the instantaneous obligations plus a separate
-- termination proof is sufficient. The tags need not be observations.
theorem lift {n} (h : staffed g) (stop : terminates g p)
    (tag : X × U × A → Fin n) (t : Seal.Table n) (m : Fin n → Bool)
    (links : Seal.Links (world g allow) () p tag t m true)
    (checked : Seal.check t m true=true) : Rights.respects g allow p := by
  have v := Seal.sound _ _ _ links checked
  exact (authority ..).mpr ⟨h,v.1,v.2 rfl,stop⟩
end BridgeWorld
