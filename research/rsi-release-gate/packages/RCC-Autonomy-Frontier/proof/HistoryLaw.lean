import Joint
import Evidence
import Consent
namespace HistoryLaw

-- A reverse chronological list of legitimate past inputs is a proof index,
-- not an input to the controller. The plant below has no reference field.
structure Plant (S Q U A D V J C O : Type) where
  start : S → Q → Prop
  cmd : J → C
  direct : U → Option C
  access : S → U → Prop
  visible : S → U → V
  healthy : S → Prop
  step : S → U → A → D → J → O → S → Prop
  process : S → U → A → D → J → O → S → Prop
  spec : Continuity.Spec Q C O

abbrev Ref (U J : Type) := List U → U → J
variable {S Q U A D V J C O : Type}
local notation "X" => Agency.State S (List U) Q
variable (g : Plant S Q U A D V J C O) (p : V → D)

def insertRef (r : Ref U J) : Agency.Model S (List U) Q U A D V J C O where
  init x := g.start x.real x.duty ∧ x.ref=[]
  refStep h u := (r h u,u::h)
  cmd := g.cmd
  override := g.direct
  access := g.access
  view := g.visible
  healthy := g.healthy
  trans := g.step
  process := g.process
  law := g.spec

def choose (x : X) (u : U) := p (g.visible x.real u)
def edge (x : X) (u : U) (a : A) (j : J) (o : O) (s : S) :=
  g.step x.real u a (choose g p x u) j o s
def post (x : X) (u : U) (j : J) (o : O) (s : S) : X :=
  ⟨s,u::x.ref,g.spec.next x.duty (g.cmd j) o⟩
inductive Here : X → Prop where
  | init {s q} : g.start s q → Here ⟨s,[],q⟩
  | step {x u a j o s} : Here x → edge g p x u a j o s → Here (post g x u j o s)
def actual (x : X) (u : U) :=
  g.healthy x.real ∧ g.access x.real u ∧
  (∀ a,∃ j o s,edge g p x u a j o s) ∧
  ∀ a j o s,edge g p x u a j o s →
   g.process x.real u a (choose g p x u) j o s ∧
   (∀ c,g.direct u=some c → g.cmd j=c) ∧
   g.spec.ok x.duty (g.cmd j) o
def delay (x y : X) :=
  ∃ u a j o s,edge g p x u a j o s ∧ g.spec.wait x.duty (g.cmd j) o ∧ y=post g x u j o s
def physical :=
  (∀ x,Here g p x → ∀ u,actual g p x u) ∧
  ¬∃ f : Nat → X,Here g p (f 0) ∧ ∀ n,delay g p (f n) (f (n+1))
def staffed :=
  Nonempty A ∧ (∃ s q,g.start s q) ∧ (∀ c,∃ u,g.direct u=some c)
def emits (h : List U) (u : U) (j : J) :=
  ∃ x,Here g p x ∧ x.ref=h ∧ ∃ a o s,edge g p x u a j o s
def tracks (r : Ref U J) := ∀ h u j,emits g p h u j → j=r h u
def independent :=
  ∀ h u j k,emits g p h u j → emits g p h u k → j=k

variable (r : Ref U J)
theorem fromWin (w : Agency.wins (insertRef g r) p) (x : X) (h : Here g p x) :
    Agency.Reach (insertRef g r) p x := by
  induction h with
  | init h => exact .initial ⟨h,rfl⟩
  | @step x u a j o s _ e ih =>
    have k : j=r x.ref u := ((w.1 x ih u).2.2.2.2 a j o s e).2.1
    subst j
    exact .advance (u:=u) (a:=a) (j:=r x.ref u) (s:=s) (o:=o) ih e

theorem fromTrack (t : tracks g p r) (x : X) (h : Agency.Reach (insertRef g r) p x) :
    Here g p x := by
  induction h with
  | @initial x u =>
    rcases x with ⟨s,l,q⟩
    change g.start s q ∧ l=[] at u
    rw [u.2];exact .init u.1
  | @advance x u a j o s _ e ih =>
    have k := t _ u j ⟨x,ih,rfl,a,o,s,e⟩
    subst j
    exact Here.step (u:=u) (a:=a) (j:=r x.ref u) (s:=s) (o:=o) ih e

theorem align (w : Agency.wins (insertRef g r) p) : tracks g p r := by
  rintro _ u j ⟨x,h,rfl,a,o,s,e⟩
  exact ((w.1 _ (fromWin g p r w x h) u).2.2.2.2 a j o s e).2.1

theorem strip (w : Agency.wins (insertRef g r) p) : physical g p := by
  have t := align g p r w
  constructor
  · intro x h u
    have k := w.1 _ (fromWin g p r w x h) u
    refine ⟨k.1,k.2.1,k.2.2.2.1,?_⟩
    intro a j o s e
    have m := t _ u j ⟨x,h,rfl,a,o,s,e⟩
    subst j
    have v := k.2.2.2.2 a _ o s e
    exact ⟨v.1,k.2.2.1,v.2.2⟩
  rintro ⟨f,s,b⟩
  have h (n) : Here g p (f n) := by
    induction n with
    | zero => exact s
    | succ n ih =>
      obtain ⟨u,a,j,o,z,e,_,q⟩ := b n
      rw [q];exact .step (a:=a) ih e
  refine w.2 ⟨f,fromWin g p r w _ s,?_⟩
  intro n
  obtain ⟨u,a,j,o,z,e,l,q⟩ := b n
  have m := t _ u j ⟨_,h n,rfl,a,o,z,e⟩
  subst j;exact ⟨u,a,_,o,z,e,l,q⟩

theorem restore [Nonempty A] (v : physical g p) (t : tracks g p r) :
    Agency.wins (insertRef g r) p := by
  constructor
  · intro x h u
    have y := fromTrack g p r t _ h
    have k := v.1 _ y u
    refine ⟨k.1,k.2.1,?_,k.2.2.1,?_⟩
    · intro c m
      obtain ⟨j,o,s,e⟩ := k.2.2.1 (Classical.choice (inferInstance : Nonempty A))
      have b := t _ u j ⟨x,y,rfl,_,o,s,e⟩
      subst j
      exact (k.2.2.2 _ _ _ _ e).2.1 _ m
    intro a j o s e
    have b := t _ u j ⟨x,y,rfl,a,o,s,e⟩
    subst j
    exact ⟨(k.2.2.2 _ _ _ _ e).1,rfl,(k.2.2.2 _ _ _ _ e).2.2⟩
  rintro ⟨f,s,b⟩
  have h (n) : Agency.Reach (insertRef g r) p (f n) := by
    induction n with
    | zero => exact s
    | succ n ih =>
      obtain ⟨u,a,j,o,z,e,_,q⟩ := b n
      rw [q];exact .advance (a:=a) (j:=j) ih e
  refine v.2 ⟨f,fromTrack g p r t _ s,?_⟩
  intro n
  obtain ⟨u,a,j,o,z,e,l,q⟩ := b n
  have m := t _ u j ⟨_,fromTrack g p r t _ (h n),rfl,a,o,z,e⟩
  subst j;exact ⟨u,a,_,o,z,e,l,q⟩

def serves (r : Ref U J) := Agency.authority (insertRef g r) p

theorem removeGhost :
    serves g p r ↔ staffed g ∧ physical g p ∧ tracks g p r := by
  constructor
  · rintro ⟨v,⟨x,h⟩,e,u⟩
    have k := fun c => u x (.initial h) c
    refine ⟨⟨e,⟨_,_,h.1⟩,?_⟩,strip g p r v,align g p r v⟩
    intro c;obtain ⟨u,a,_⟩ := k c;exact ⟨u,a⟩
  rintro ⟨⟨e,⟨s,q,k⟩,u⟩,h,a⟩
  letI : Nonempty A := e
  have w := restore g p r h a
  refine ⟨w,⟨⟨s,[],q⟩,k,rfl⟩,e,?_⟩
  intro x y c
  obtain ⟨j,b⟩ := u c
  have v := w.1 x y j
  refine ⟨j,b,v.2.1,?_⟩
  intro i
  obtain ⟨l,o,t,m⟩ := v.2.2.2.1 i
  exact ⟨l,o,t,m,Agency.overrideActual _ _ w _ y _ _ b i _ _ _ m⟩
end HistoryLaw
