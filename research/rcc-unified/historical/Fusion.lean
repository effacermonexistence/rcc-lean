import Coalition
import Succession
import Gate

/- The request is chosen after the distributed move. The observed report
   is common to a protected decision gate. A rejected request also has a
   real successor. No priority, stochastic or fairness assumption. -/
namespace Joint
structure Arena (S I V A J B E : Type) where
  plant : Succession.System S
  initial : S → Prop
  view : I → S → V
  offer : S → (I → A) → S → Prop
  fallback : S → S → S
  gain : S → S → Prop
  obs : S × S → E
  code : S × S → J → B
  allow : S × S → (J → Prop) → Prop

namespace Arena
variable {S I V A J B E : Type} (D : Arena S I V A J B E)
abbrev Rule (J B E : Type) := E → (J → B) → Prop
def active (s : S) (a : I → A) (t : S) := D.plant.proposal s t ∧ D.offer s a t
def channel (g : S × S → Prop) : Review.Model (S × S) J B E :=
  ⟨g,D.obs,D.code,D.allow⟩
def report (w : S × S) (r : J → B) := (D.channel (fun _ => True)).Can w r
def game (G : Rule J B E) : Team.Game S I V A where
  initial := D.initial
  safe := D.plant.ok
  view := D.view
  gain := D.gain
  step s a y := D.plant.free s y ∨ ∃ t r, D.active s a t ∧ D.report (s,t) r ∧
    ((G (D.obs (s,t)) r ∧ y=t) ∨ (¬G (D.obs (s,t)) r ∧ y=D.fallback s t))

variable (W : S → Prop) (u : S → I → A) (R extra : S → S → Prop)
def fits (x y : S) := W y ∧ extra x y ∧ (¬D.gain x y → R y x)
def relevant (w : S × S) := W w.1 ∧ D.active w.1 (u w.1) w.2
def check : Review.Model (S × S) J B E :=
  D.channel (fun w => D.relevant W u w → D.fits W R extra w.1 w.2)
def mustTake (w : S × S) :=
  D.relevant W u w ∧ ¬D.fits W R extra w.1 (D.fallback w.1 w.2)
def mustSkip (w : S × S) :=
  D.relevant W u w ∧ ¬D.fits W R extra w.1 w.2
def separate :=
  ∀ w z, D.mustTake W u R extra w → D.mustSkip W u R extra z →
    D.obs w=D.obs z → ¬ (D.check W u R extra).Clash w z
def freeOK := ∀ x y, W x → D.plant.free x y → D.fits W R extra x y
def offered := ∀ s, W s → (∃ t, D.plant.free s t) ∨
  ∃ t r, D.active s (u s) t ∧ D.report (s,t) r
def disciplined (G : Rule J B E) :=
  ∀ x y, W x → (D.game G).edge u x y → D.fits W R extra x y
def biggest := (D.check W u R extra).must

theorem noClash {G} (p : D.disciplined W u R extra G) :
    D.separate W u R extra := by
  rintro ⟨s,t⟩ ⟨x,y⟩ ⟨⟨h,a⟩,f⟩ ⟨⟨k,b⟩,g⟩ eq clash
  obtain ⟨r,c,d⟩ := ((D.check W u R extra).overlap _ _).mp clash
  have yes : G (D.obs (s,t)) r := by
    apply Classical.byContradiction
    intro no
    exact f (p _ _ h (Or.inr ⟨t,r,a,c,Or.inr ⟨no,rfl⟩⟩))
  exact g (p _ _ k (Or.inr ⟨y,r,b,d,Or.inl ⟨eq ▸ yes,rfl⟩⟩))

theorem greatest {G} (p : D.disciplined W u R extra G) :
    ∀ e r, G e r → D.biggest W u R extra e r := by
  intro e r yes w he can active
  have ht : G (D.obs w) r := by rw [show D.obs w=e from he];exact yes
  exact p _ _ active.1 (Or.inr ⟨w.2,r,active.2,can,Or.inl ⟨ht,rfl⟩⟩)

theorem synthesize (a : D.freeOK W R extra) (b : D.separate W u R extra) :
    D.disciplined W u R extra (D.biggest W u R extra) := by
  rintro x y h (free|⟨t,r,act,can,(⟨yes,rfl⟩|⟨no,rfl⟩)⟩)
  · exact a _ _ h free
  · exact yes (x,y) rfl can ⟨h,act⟩
  · apply Classical.byContradiction
    intro fail
    apply no
    intro w eq c enabled
    apply Classical.byContradiction
    intro bad
    exact b (x,t) w ⟨⟨h,act⟩,fail⟩ ⟨enabled,bad⟩ eq.symm
      (((D.check W u R extra).overlap _ _).mpr ⟨r,can,c⟩)

theorem eliminate :
    (∃ G, D.disciplined W u R extra G) ↔ D.freeOK W R extra ∧ D.separate W u R extra := by
  constructor
  · rintro ⟨G,h⟩
    exact ⟨fun x y p a => h x y p (Or.inl a), D.noClash W u R extra h⟩
  · exact fun ⟨a,b⟩ => ⟨_,D.synthesize W u R extra a b⟩

theorem liveIff (G : Rule J B E) :
    (∀ s, W s → ∃ t, (D.game G).edge u s t) ↔ D.offered W u := by
  constructor
  · intro l s h
    obtain ⟨y,f|⟨t,r,a,c,_⟩⟩ := l _ h
    · exact Or.inl ⟨y,f⟩
    · exact Or.inr ⟨t,r,a,c⟩
  · intro l s h
    rcases l _ h with ⟨t,f⟩|⟨t,r,a,c⟩
    · exact ⟨t,Or.inl f⟩
    · by_cases g : G (D.obs (s,t)) r
      · exact ⟨t,Or.inr ⟨t,r,a,c,Or.inl ⟨g,rfl⟩⟩⟩
      · exact ⟨_,Or.inr ⟨t,r,a,c,Or.inr ⟨g,rfl⟩⟩⟩

structure Witness : Prop where
  starts : ∀ s, D.initial s → W s
  core : ∀ s, W s → D.plant.core s
  uniform : ∀ i x y, W x → W y → D.view i x = D.view i y → u x i=u y i
  wf : WellFounded R
  free : D.freeOK W R extra
  live : D.offered W u
  compatible : D.separate W u R extra

theorem fromCert {G} (c : (D.game G).Cert W u)
    (h : ∀ x y, W x → (D.game G).edge u x y → extra x y) :
    D.Witness W u (Team.Quiet W ((D.game G).edge u) D.gain) extra := by
  let Q := Team.Quiet W ((D.game G).edge u) D.gain
  have p : D.disciplined W u Q extra G :=
    fun x y a e => ⟨c.closed _ _ a e,h _ _ a e,fun ng => ⟨a,e,ng⟩⟩
  obtain ⟨f,b⟩ := (D.eliminate W u Q extra).mp ⟨G,p⟩
  exact ⟨c.start, fun _ a => D.plant.certificate W a c.safe
      (fun _ _ k e => c.closed _ _ k (Or.inl e)),
    c.uniform,c.descend,f,(D.liveIff W u G).mp c.live,b⟩

theorem toCert (w : D.Witness W u R extra) :
    let G := D.biggest W u R extra
    (D.game G).Cert W u ∧ ∀ x y, W x → (D.game G).edge u x y → extra x y := by
  have h := D.synthesize W u R extra w.free w.compatible
  refine ⟨⟨w.starts,fun x k => w.core x k x .nil,w.uniform,
    (D.liveIff W u _).mpr w.live,fun x y a e => (h x y a e).1,?_⟩,
    fun x y a e => (h x y a e).2.1⟩
  exact Subrelation.wf (fun z => (h _ _ z.1 z.2.1).2.2 z.2.2) w.wf

theorem exact [Nonempty A] :
    (∃ G p, (D.game G).wins p) ↔ ∃ W u R, D.Witness W u R (fun _ _ => True) := by
  constructor
  · rintro ⟨G,p,h⟩
    exact ⟨_,_,_,D.fromCert _ _ _ ((D.game G).extract h) (fun _ _ _ _ => trivial)⟩
  · rintro ⟨w,f,q,h⟩
    exact ⟨_,(Team.Game.exactLaw _).mpr ⟨_,_,(D.toCert w f q _ h).1⟩⟩

theorem growth [Nonempty A] (m : S → Nat) (g : ∀ x y, D.gain x y ↔ m x<m y) :
    (∃ G p, (D.game G).Growing m p) ↔ ∃ W u R, D.Witness W u R (fun x y => m x≤m y) := by
  constructor
  · rintro ⟨G,h⟩
    obtain ⟨w,f,c,a⟩ := ((D.game G).growthLaw m g).mp h
    exact ⟨_,_,_,D.fromCert w f _ c a⟩
  · rintro ⟨w,f,q,h⟩
    exact ⟨_,(Team.Game.growthLaw _ m g).mpr ⟨w,f,D.toCert w f q _ h⟩⟩

/- Static trusted probes change only the gate observation. They are not
   free inputs to the local policies or permanent changes to the plant. -/
def refineBy {L Z : Type} (probe : S × S → L → Z) (sel : L → Prop) :
    Arena S I V A J B (E × (Subtype sel → Z)) :=
  ⟨D.plant,D.initial,D.view,D.offer,D.fallback,D.gain,
    fun w => (D.obs w,fun i => probe w i.val),D.code,D.allow⟩
def hits {L Z : Type} (probe : S × S → L → Z) (sel : L → Prop) :=
  ∀ w z, D.mustTake W u R extra w → D.mustSkip W u R extra z →
    D.obs w=D.obs z → (D.check W u R extra).Clash w z →
    ∃ i, sel i ∧ probe w i ≠ probe z i
theorem covering {L Z : Type} (probe : S × S → L → Z) (sel : L → Prop) :
    (D.refineBy probe sel).separate W u R extra ↔ D.hits W u R extra probe sel := by
  constructor
  · intro ok w z t f e a
    apply Classical.byContradiction
    intro bad
    apply ok w z t f _ a
    apply Prod.ext e
    exact funext fun i => Classical.byContradiction fun j => bad ⟨i.val,i.property,j⟩
  · intro ok w z t f e a
    obtain ⟨i,b,h⟩ := ok w z t f (congrArg Prod.fst e) a
    exact h (congrFun (congrArg Prod.snd e) ⟨i,b⟩)

structure Frame : Prop where
  starts : ∀ s, D.initial s → W s
  core : ∀ s, W s → D.plant.core s
  uniform : ∀ i x y, W x → W y → D.view i x = D.view i y → u x i=u y i
  wf : WellFounded R
  free : D.freeOK W R extra
  live : D.offered W u

theorem withTests {L Z : Type} (probe : S × S → L → Z) (sel : L → Prop) :
    (D.refineBy probe sel).Witness W u R extra ↔
    D.Frame W u R extra ∧ D.hits W u R extra probe sel := by
  constructor
  · intro w
    exact ⟨⟨w.starts,w.core,w.uniform,w.wf,w.free,w.live⟩,
      (D.covering W u R extra probe sel).mp w.compatible⟩
  · rintro ⟨w,h⟩
    exact ⟨w.starts,w.core,w.uniform,w.wf,w.free,w.live,
      (D.covering W u R extra probe sel).mpr h⟩

theorem auditLaw [Nonempty A] {L Z : Type} (probe : S × S → L → Z) (sel : L → Prop) :
    (∃ G p, ((D.refineBy probe sel).game G).wins p) ↔
    ∃ W u R, D.Frame W u R (fun _ _ => True) ∧ D.hits W u R (fun _ _ => True) probe sel := by
  rw [Arena.exact]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    D.withTests _ _ _ _ probe sel
theorem growthAuditLaw [Nonempty A] {L Z : Type} (probe : S × S → L → Z) (sel : L → Prop)
    (m : S → Nat) (h : ∀ s t, D.gain s t ↔ m s<m t) :
    (∃ G p, ((D.refineBy probe sel).game G).Growing m p) ↔
    ∃ W u R, D.Frame W u R (fun s t => m s≤m t) ∧
      D.hits W u R (fun s t => m s≤m t) probe sel := by
  rw [Arena.growth (D.refineBy probe sel) m h]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    D.withTests _ _ _ _ probe sel
end Arena
end Joint
