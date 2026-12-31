import Frontiers
namespace Unroll
open Agency
variable {S H Q U A D V J C O : Type}
local notation "Y" => State S (List U) Q
local notation "X" => State S H Q
variable (g : Model S H Q U A D V J C O) (p : V → D)

-- The seed is not sent to the policy. Different initial human states can
-- be paired with different actual states; no rectangularization.
def erase (s : S) (q : Q) : HistoryLaw.Plant S Q U A D V J C O :=
  ⟨fun t v => t=s ∧ v=q,g.cmd,g.override,g.access,g.view,g.healthy,g.trans,g.process,g.law⟩
def past (h : H) : List U → H
  | [] => h
  | u::l => (g.refStep (past h l) u).2
def meaning (h : H) : HistoryLaw.Ref U J := fun l u => (g.refStep (past g h l) u).1
def unroll (x : X) := HistoryLaw.insertRef (erase g x.real x.duty) (meaning g x.ref)
def project (h : H) (x : Y) : X := ⟨x.real,past g h x.ref,x.duty⟩
def root (x : X) : Y := ⟨x.real,[],x.duty⟩

theorem follows (x : X) (h : g.init x) (y : Y) (v : Reach (unroll g x) p y) :
    Reach g p (project g x.ref y) := by
  induction v with
  | @initial y v =>
    rcases y with ⟨s,l,q⟩
    change (s=x.real ∧ q=x.duty) ∧ l=[] at v
    rw [v.1.1,v.1.2,v.2]
    exact .initial h
  | @advance y u a j o s _ e ih =>
    exact .advance (u:=u) (a:=a) (j:=j) (o:=o) (s:=s) ih e

theorem covers (y : X) (v : Reach g p y) :
    ∃ x,g.init x ∧ ∃ z,Reach (unroll g x) p z ∧ project g x.ref z=y := by
  induction v with
  | @initial y e => exact ⟨y,e,root y,.initial ⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
  | @advance y u a j o s _ e ih =>
    obtain ⟨x,v,z,k,rfl⟩ := ih
    exact ⟨x,v,_,Reach.advance (u:=u) (a:=a) (j:=j) (o:=o) (s:=s) k e,rfl⟩

theorem step (x : X) (y z : Y) (e : pending (unroll g x) p y z) :
    pending g p (project g x.ref y) (project g x.ref z) := by
  obtain ⟨u,a,j,o,s,h,m,rfl⟩ := e
  exact ⟨u,a,j,o,s,h,m,rfl⟩

theorem lift (x : X) (y : Y) (z : X) (e : pending g p (project g x.ref y) z) :
    ∃ w,pending (unroll g x) p y w ∧ project g x.ref w=z := by
  obtain ⟨u,a,j,o,s,h,m,rfl⟩ := e
  exact ⟨update (unroll g x) y u o s,⟨u,a,j,o,s,h,m,rfl⟩,rfl⟩

theorem allSeeds :
    wins g p ↔ ∀ x,g.init x → wins (unroll g x) p := by
  constructor
  · intro h x a
    refine ⟨fun y t => h.1 _ (follows _ _ _ a _ t),?_⟩
    rintro ⟨f,s,r⟩
    exact h.2 ⟨fun n => project g x.ref (f n),follows _ _ _ a _ s,
      fun n => step _ _ _ _ _ (r n)⟩
  intro v
  constructor
  · intro y a
    obtain ⟨x,k,z,t,rfl⟩ := covers _ _ _ a
    exact (v x k).1 _ t
  rintro ⟨f,h,b⟩
  obtain ⟨x,e,z,j,q⟩ := covers _ _ _ h
  let T := fun i => {y : Y // project g x.ref y=f i}
  have a (i) (y : T i) : ∃ w : T (i+1),pending (unroll g x) p y.val w.val := by
    have r := b i
    rw [←y.property] at r
    obtain ⟨w,u,m⟩ := lift g p x y.val _ r
    exact ⟨⟨w,m⟩,u⟩
  let run : ∀ i,T i := Nat.rec ⟨z,q⟩ (fun i y => (a i y).choose)
  exact (v x e).2 ⟨fun i => (run i).val,j,fun i => (a i (run i)).choose_spec⟩

-- Same policy for all actual/ghost seed pairs. Local physical checks and
-- observation-conditioned output compatibility are separated.
theorem original :
    authority g p ↔ staffed g ∧ ∀ x,g.init x →
      HistoryLaw.physical (erase g x.real x.duty) p ∧
      HistoryLaw.tracks (erase g x.real x.duty) p (meaning g x.ref) := by
  constructor
  · rintro ⟨h,⟨x,a⟩,na,q⟩
    refine ⟨⟨na,⟨x,a⟩,?_⟩,?_⟩
    · intro c;obtain ⟨u,r,_⟩ := q x (.initial a) c;exact ⟨u,r⟩
    intro y b
    have v := (allSeeds g p).mp h y b
    exact ⟨HistoryLaw.strip _ _ (meaning g y.ref) v,HistoryLaw.align _ _ (meaning g y.ref) v⟩
  rintro ⟨⟨na,x,k⟩,m⟩
  letI : Nonempty A := na
  have h : wins g p := (allSeeds g p).mpr (fun y e =>
    HistoryLaw.restore _ _ _ (m y e).1 (m y e).2)
  refine ⟨h,x,na,?_⟩
  intro y v c
  obtain ⟨u,t⟩ := k c
  have z := h.1 y v u
  refine ⟨u,t,z.2.1,?_⟩
  intro a
  obtain ⟨j,o,s,e⟩ := z.2.2.2.1 a
  exact ⟨j,o,s,e,overrideActual _ _ h _ v _ _ t a _ _ _ e⟩
end Unroll
