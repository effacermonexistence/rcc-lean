import Combined
import BlackBox
import Unroll
namespace Lifetime
open HistoryLaw
variable {S Q U A D V J C O : Type}
local notation "X" => Agency.State S (List U) Q
-- The public package depends only on the observed class and the installed
-- choice. Hidden episodes must meet that same contract. spent is a monitor
-- field, never an implicit extra observation.
structure Terms (S Q U A D V J O : Type) where
  rights : Agency.State S (List U) Q → U → J → Prop
  rig : V → D → Serial.Rig
  damage : S → U → A → D → J → O → S → Nat
  triggered : S → U → A → D → J → O → S → Bool
  normal : U → Prop
  value : S → Nat
  honored : U → O → Prop

variable (g : Plant S Q U A D V J C O) (r : Terms S Q U A D V J O)
def score (q : Nat) (x : X) (u : U) (o : O) (s : S) :=
  r.honored u o ∧ (r.normal u → r.value x.real+q≤r.value s)
def charge (h : Nat) (x : X) (u : U) (a : A) (d : D) (j : J) (o : O) (s : S) :=
  r.damage x.real u a d j o s + (if r.triggered x.real u a d j o s then h else 0)
def minBill (q : Nat) (x : X) (u : U) (d : D) :=
  Serial.reserve (r.rig (g.visible x.real u) d) q

inductive Paid (p : V → D) (bill : V → Nat) : X → Nat → Prop where
 | start {s i} : g.start s i → Paid p bill ⟨s,[],i⟩ 0
 | step {x k u a j o s} : Paid p bill x k → edge g p x u a j o s →
    Paid p bill (post g x u j o s) (k+charge r (bill (g.visible x.real u)) x u a (choose g p x u) j o s)

def safe (q H : Nat) :=
  staffed g ∧ ∃ p : V → D,∃ h : V → Nat,
    Reality.Safe (BridgeWorld.world g r.rights) p () ∧
    Reality.Live (BridgeWorld.world g r.rights) p () ∧
    BridgeWorld.terminates g p ∧
    (∀ x,Here g p x → ∀ u,OverlapCost.window (r.rig (g.visible x.real u) (choose g p x u))
          q (h (g.visible x.real u)) ∧
       ∀ a j o s,edge g p x u a j o s → score r q x u o s) ∧
    ∀ x k,Paid g r p h x k → k≤H

-- A common decision has to meet ALL obligations together. The numeric
-- frontier is evaluated on the chosen package, not on a separate best route.
def region (q H : Nat) :=
  staffed g ∧ ∃ (B : X → Nat → Prop) (R : X → X → Prop),
    (∀ s i,g.start s i → B ⟨s,[],i⟩ 0) ∧
    (∀ x k,B x k → k≤H) ∧ WellFounded R ∧
    ∀ v,∃ d,∀ x k u,B x k → g.visible x.real u=v →
     Coupling.space (r.rig v d) q ∧
     Rights.move g r.rights (fun y => ∃ l,B y l) R x u d ∧
     ∀ a j o s,g.step x.real u a d j o s →
       score r q x u o s ∧
       B (post g x u j o s) (k+charge r (Serial.reserve (r.rig v d) q) x u a d j o s)

theorem erase (p : V → D) (h : V → Nat) (x : X) (k) (v : Paid g r p h x k) :
    Here g p x := by
  induction v with
  | start a => exact .init a
  | @step x k u a j o s _ e ih => exact .step (a:=a) ih e

theorem cheap (p : V → D) (h a : V → Nat)
   (lt : ∀ x,Here g p x → ∀ u,a (g.visible x.real u) ≤ h (g.visible x.real u))
   (x : X) (k) (e : Paid g r p a x k) :
   ∃ l,Paid g r p h x l ∧ k≤l := by
  induction e with
  | start e => exact ⟨0,.start e,Nat.le_refl _⟩
  | @step x k u i j o s _ e ih =>
    obtain ⟨l,w,b⟩ := ih
    have t := lt x (erase g r _ _ _ _ w) u
    refine ⟨_,Paid.step (u:=u) (a:=i) (j:=j) (o:=o) (s:=s) w e,?_⟩
    unfold charge;split <;> omega

theorem jointLaw (q H : Nat) : safe g r q H ↔ region g r q H := by
  constructor
  · rintro ⟨staff,p,h,s,l,t,k,c⟩
    have z := (BridgeWorld.authority g r.rights p).mpr ⟨staff,s,l,t⟩
    let low := fun v => Serial.reserve (r.rig v (p v)) q
    let B := Paid g r p low
    let R := fun y x => Here g p x ∧ delay g p x y
    refine ⟨staff,B,R,fun _ _ e => .start e,?_,(Moving.wfIff R).mpr ?_,?_⟩
    · intro x i v
      have m : ∀ x,Here g p x → ∀ u,low (g.visible x.real u) ≤ h (g.visible x.real u) :=
        fun x u a => ((Coupling.frontier ..).mp (k x u a).1).2
      obtain ⟨j,y,d⟩ := cheap g r p h low m x i v
      exact Nat.le_trans d (c _ _ y)
    · rintro ⟨f,v⟩
      exact t ⟨f,(v 0).1,fun i => (v i).2⟩
    intro v
    refine ⟨p v,?_⟩
    rintro x i u m rfl
    have a := erase g r _ _ _ _ m
    have b := z.2.1.1 x a u
    have f := k x a u
    refine ⟨((Coupling.frontier ..).mp f.1).1,⟨b.1,b.2.1,b.2.2.1,?_⟩,?_⟩
    · intro w j o y e
      have i1 := b.2.2.2 w j o y e
      exact ⟨i1.1,i1.2.1,i1.2.2,z.2.2 x a u w j o y e,
        ⟨_,Paid.step (u:=u) (a:=w) (j:=j) (o:=o) (s:=y) m e⟩,
        fun u' => ⟨a,u,w,j,o,y,e,u',rfl⟩⟩
    exact fun w j o y e => ⟨f.2 w j o y e,Paid.step (a:=w) m e⟩
  rintro ⟨st,B,R,seed,budget,wf,h⟩
  let p := fun v => (h v).choose
  let low := fun v => Serial.reserve (r.rig v (p v)) q
  have inv (x i) (t : Paid g r p low x i) : B x i := by
    induction t with
    | start e => exact seed _ _ e
    | @step x i u a j o s _ e ih =>
      exact (((h _).choose_spec x i u ih rfl).2.2 a j o s e).2
  have reach (x) (e : Here g p x) : ∃ i,B x i := by
    induction e with
    | init f => exact ⟨0,seed _ _ f⟩
    | @step x u a j o s _ t ih =>
      obtain ⟨i,b⟩ := ih
      exact ⟨_,(((h _).choose_spec x i u b rfl).2.2 a j o s t).2⟩
  have v : Rights.respects g r.rights p := by
    refine ⟨st,⟨?_,?_⟩,?_⟩
    · intro x e u
      obtain ⟨i,t⟩ := reach x e
      have y := ((h _).choose_spec x i u t rfl).2.1
      refine ⟨y.1,y.2.1,y.2.2.1,?_⟩
      intro a j o s t
      have m := y.2.2.2 a j o s t
      exact ⟨m.1,m.2.1,m.2.2.1⟩
    · rintro ⟨f,b,k⟩
      have a (i) : Here g p (f i) := by
        induction i with
        | zero => exact b
        | succ i ih =>
          obtain ⟨u,z,j,o,s,e,_,m⟩ := k i
          rw [m];exact .step (a:=z) ih e
      apply (Moving.wfIff R).mp wf
      refine ⟨f,?_⟩
      intro i
      obtain ⟨u,z,j,o,s,e,t,m⟩ := k i
      obtain ⟨l,v⟩ := reach _ (a i)
      rw [m]
      exact ((((h _).choose_spec _ l u v rfl).2.1.2.2.2 z j o s e).2.2.2.2.2 t)
    intro x e u z j o s t
    obtain ⟨i,b⟩ := reach _ e
    exact (((h _).choose_spec _ i u b rfl).2.1.2.2.2 z j o s t).2.2.2.1
  obtain ⟨_,y,m,z⟩ := (BridgeWorld.authority ..).mp v
  refine ⟨st,p,low,y,m,z,?_,fun x i t => budget _ _ (inv _ _ t)⟩
  intro x e u
  obtain ⟨i,t⟩ := reach _ e
  have l := (h _).choose_spec x i u t rfl
  exact ⟨(Coupling.frontier ..).mpr ⟨l.1,Nat.le_refl _⟩,fun a j o s k => (l.2.2 a j o s k).1⟩

-- No positive rate inference is made on a trajectory with no normal steps.
theorem growth (q H : Nat) (feasible : safe g r q H) :
    ∃ p, Rights.respects g r.rights p ∧ ∀ (f : Nat → X),
      Here g p (f 0) →
      (∀ i, ∃ u a j o s,r.normal u ∧ edge g p (f i) u a j o s ∧
        f (i+1)=post g (f i) u j o s) →
      ∀ i,r.value (f 0).real+i*q ≤ r.value (f i).real := by
  obtain ⟨st,p,h,y,z,v,c,_⟩ := feasible
  refine ⟨p,(BridgeWorld.authority ..).mpr ⟨st,y,z,v⟩,?_⟩
  intro f b e
  have h1 (i) : Here g p (f i) ∧ r.value (f 0).real+i*q≤r.value (f i).real := by
    induction i with
    | zero => exact ⟨b,by simp⟩
    | succ i ih =>
      obtain ⟨u,a,j,o,s,m,t,k⟩ := e i
      have d := ((c _ ih.1 u).2 a j o s t).2 m
      rw [k,Nat.succ_mul]
      exact ⟨.step (a:=a) ih.1 t,by dsimp [post];omega⟩
  exact fun i => (h1 i).2
end Lifetime
