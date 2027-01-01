import Bridge
namespace Effect
open Meaning Migration OldAuthority Charters Terminal
variable {X I V Q K R : Type}
variable (s : Site X I V Q) (root : X)
  (issue : K → X → Prop) (pay : K → X → Option (Cmd I) → X → Prop)
local notation "P" => Bridge.plant s root issue pay

-- Each sample ranges over a real edge after a reachable history, including
-- hidden histories. Its evidence relation may model correlated failures.
structure Sample where
  pre : Hist X K
  op : Option (Cmd I)
  dest : X
  reachable : Seen P pre
  edge : s.real.edge pre.1 op dest

variable {s root issue pay}
local notation "E" => Sample s root issue pay
def live (e : E) := fun k => e.pre.2 k ∨ issue k e.pre.1
def doneAt (e : E) := fun k => pay k e.pre.1 e.op e.dest
def after (e : E) := nextDebt P e.pre.2 e.pre.1 e.op () e.dest
def tracks (obs : E → R → Prop) (update : (K → Prop) → R → K → Prop) :=
  ∀ e r, obs e r → update (live e) r = after e
def separates (obs : E → R → Prop) :=
  ∀ e f r, obs e r → obs f r → live e = live f →
    ∀ k, live e k → (doneAt e k ↔ doneAt f k)

-- Maximal conservative debt update. It refuses to clear a live ticket
-- whenever an unpaid explanation remains possible.
def hold (obs : E → R → Prop) (D : K → Prop) (r : R) :=
  fun k => D k ∧ ∃ e, obs e r ∧ live e = D ∧ ¬doneAt e k

theorem conservative (obs : E → R → Prop) (e : E) (r) (h : obs e r) :
    ∀ k, after e k → hold obs (live e) r k :=
  fun _ a => ⟨a.1,e,h,rfl,a.2⟩

theorem least (obs : E → R → Prop) (u : (K → Prop) → R → K → Prop)
    (safe : ∀ e r, obs e r → ∀ k, after e k → u (live e) r k) :
    ∀ D r k, hold obs D r k → u D r k := by
  rintro D r k ⟨l,e,h,q,n⟩
  subst D
  exact safe e r h k ⟨l,n⟩

theorem necessity (obs : E → R → Prop) (u) (h : tracks obs u) : separates obs := by
  intro e f r a b eq k l
  have q : after e = after f := (h e r a).symm.trans ((congrArg (fun d => u d r) eq).trans (h f r b))
  have m : live f k := eq ▸ l
  have z : (live e k ∧ ¬ doneAt e k) ↔ (live f k ∧ ¬ doneAt f k) :=
    Iff.of_eq (congrFun q k)
  constructor
  · intro d; exact Classical.byContradiction (fun n => (z.mpr ⟨m,n⟩).2 d)
  · intro d; exact Classical.byContradiction (fun n => (z.mp ⟨l,n⟩).2 d)

theorem sufficient (obs : E → R → Prop) (h : separates obs) : tracks obs (hold obs) := by
  intro e r a
  funext k
  apply propext
  refine ⟨?_,conservative obs e r a k⟩
  rintro ⟨l,f,b,q,n⟩
  exact ⟨l,fun d => n ((h e f r a b q.symm k l).mp d)⟩

-- No empty evidence family silently certifies an executed edge.
def covered (obs : E → R → Prop) := ∀ e, ∃ r, obs e r

theorem combined [DecidableEq I] (obs : E → R → Prop) (ev : Evidence s)
    (init : qualified (s.installed root)) :
    (∃ u, tracks obs u ∧ ∀ e : E, mandated s e.pre.1 e.op e.dest ∧ ∃ r, obs e r)
      ↔ covered obs ∧ separates obs := by
  constructor
  · rintro ⟨u,h,t⟩
    exact ⟨fun e => (t e).2,necessity obs u h⟩
  · rintro ⟨t,h⟩
    exact ⟨hold obs,sufficient obs h,fun e =>
      ⟨current s ev (Bridge.qualifiedOn s root issue pay ev init _ e.reachable) e.edge,t e⟩⟩

-- Across any chain, including continually changing physical implementations.
inductive Replay (obs : E → R → Prop) (u : (K → Prop) → R → K → Prop) :
    Hist X K → (K → Prop) → Prop where
  | start : Replay obs u (root,fun _ => False) (fun _ => False)
  | more (e : E) (D r) : Replay obs u e.pre D → obs e r →
      Replay obs u (e.dest,after e) (u (fun k => D k ∨ issue k e.pre.1) r)

theorem everyPrefix (obs : E → R → Prop) (h : separates obs) (x d)
    (p : Replay obs (hold obs) x d) : d = x.2 := by
  induction p with
  | start => rfl
  | more e D r _ a ih =>
    rw [ih]
    exact sufficient obs h e r a
end Effect
