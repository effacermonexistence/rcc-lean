import Capacity
namespace Mutable.Forecast
open Drift Endo Endo.Robust Endo.Sensors Endo.Change Endo.Example Rotation Chain
variable (F : Mutable.Forecast.Policy)
abbrev Events := Robust.Stream (Request × Unit)
def loop (x : Lag) := amended (body F.seed) (commit x (F.set x))
def node (x : Lag) (u : Events) : Nat → Nat × State
  | 0 => (0,intact 0,F.seed)
  | i+1 => (loop F x).apply (node x u i) () (u i)

theorem epoch (x u g) : (node F x u g).1=g := by
  induction g with
  | zero => rfl
  | succ g ih => exact congrArg Nat.succ ih

theorem nonanticipating {x y u v g}
    (a : agree g x y) (b : agree g u v) :
    node F x u g=node F y v g := by
  induction g with
  | zero => rfl
  | succ n ih =>
    have z := ih (shrink a (Nat.le_succ _)) (shrink b (Nat.le_succ _))
    rw [node,node,z,b n (Nat.lt_succ_self _)]
    simp only [loop,amended,body,commit,Window.owner,epoch,a n (Nat.lt_succ_self _),
      F.causal x y n a]

def onlinePlan (x : Lag) : Online (loop F x) 3 where
  p := fun _ => track 3
  u := fun u => simplePlan _ (node F x u)
    ⟨rfl,fun g => (loop F x).allowed (node F x u g) () (u g)⟩
  seen := fun _ _ _ a => nonanticipating F (fun _ _ => rfl) a
  blind := fun _ _ _ _ => rfl
  offer := by
    intro h u
    refine ⟨(),?_⟩
    intro w l
    change node F x w ((true::h).count true)=_
    rw [show (true::h).count true=h.count true+1 by simp,node,
        ←nonanticipating F (x:=x) (y:=x) (fun _ _ => rfl) l]
    rfl

theorem unique (x : Lag) (π : Online (loop F x) 3) (u : Events) :
    π.u u=(onlinePlan F x).u u := by
  have e (h : List Bool) : (π.u u).atLog h=node F x u (h.count true) := by
    induction h with
    | nil => exact (π.u u).start
    | cons b h ih =>
      cases b
      · simpa using ((π.u u).fail h).trans ih
      obtain ⟨a,k⟩ := π.offer h u
      rw [k u (fun _ _ => rfl),ih]
      cases a
      rw [show (true::h).count true=h.count true+1 by simp,node]
  have ext (p q : Plan (loop F x).G) (h : p.atLog=q.atLog) : p=q := by
    cases p; cases q;cases h;rfl
  exact ext _ _ (funext e)

def deployed (x : Lag) (T : Nat → Nat) :=
  meets (loop F x) (pair wiring).checked id 0 0 T 3 (onlinePlan F x)

-- The existential witnesses inside each individual contract cannot
-- smuggle a new policy for each future lag path into the result.
theorem concrete (x T) : succeeds x F.seed (F.set x) T ↔ deployed F x T := by
  constructor
  · intro h
    obtain ⟨π,w,k⟩ := simple (loop F x) (pair wiring) (D T) (pairNested _ Chain.nested) h
    intro u
    have q := w u
    rw [unique _ _ _ _,k u] at q
    exact q
  exact fun h => ⟨_,h⟩

theorem realDeadline {x T} (ok : deployed F x T) (u : Events) {w y}
    (a : raw (loop F x) (pair wiring) ((onlinePlan F x).u u) (track 3) w y) :
    ∀ g,g+1≤(hist (pair wiring) ((onlinePlan F x).u u).atLog y (T g)).count true :=
  decoded (loop F x) (pair wiring) (D T) ok u a

theorem liveFrontier (Ω : Family) (nonempty : ∃ x,Ω x) (T : Nat → Nat) (R : Lag → Nat → Nat) :
    (∃ S:Mutable.Forecast.Policy,∀ x,Ω x → deployed S x T ∧ retires S.seed (S.set x) ∧
      within S.seed (S.set x) (R x)) ↔
    (∀ g,4*(g+1)≤T g) ∧ ∀ x,Ω x → ∀ g,(minimal Ω x g).length≤R x g := by
  rw [←frontier Ω nonempty T R]
  constructor
  · rintro ⟨S,k⟩
    exact ⟨S,fun x a => ⟨(concrete _ _ _).mpr (k x a).1,(k x a).2.1⟩,fun x a => (k x a).2.2⟩
  rintro ⟨S,k,b⟩
  exact ⟨S,fun x a => ⟨(concrete _ _ _).mp (k x a).1,(k x a).2,b x a⟩⟩
end Mutable.Forecast
