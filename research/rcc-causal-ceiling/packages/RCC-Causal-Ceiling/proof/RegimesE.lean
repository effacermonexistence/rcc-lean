import RealizationE

namespace EndPoint
open Charter Surface
variable {S I A T J : Type}
variable (D : Plant S I A) (s : S) (H : Nat)
variable (lo hi : Effect S I A)

def weaker (L U : Effect S I A) := ∀ x i a, L x i a → U x i a
def between (E : Effect S I A) := weaker lo E ∧ weaker E hi

-- All intermediate response maps, including those obtained by varying
-- contact topology between visits. Keep residual rights in S or A.
theorem envelopeIff (order : weaker lo hi) :
    (∀ E, between lo hi E → controls D s H E) ↔
    controls D s H lo ∧ controls D s H hi := by
  constructor
  · intro f
    exact ⟨f lo ⟨fun _ _ _ h => h,order⟩,f hi ⟨order,fun _ _ _ h => h⟩⟩
  rintro ⟨l,h⟩ E ⟨p,q⟩
  obtain ⟨i,k⟩ := (replaceIff ..).mp l
  have r := ((replaceIff ..).mp h).2
  apply (replaceIff ..).mpr
  exact ⟨i,fun x j a v => ⟨fun t => (r x j a v).mp (q x j a t),
    fun t => p x j a ((k x j a v).mpr t)⟩⟩

-- Same claim for any specified family, without requiring the two
-- extremal maps to be actual members. The family is nonempty.
def bottom (V : Effect S I A → Prop) : Effect S I A :=
  fun x i a => ∀ E, V E → E x i a
def top (V : Effect S I A → Prop) : Effect S I A :=
  fun x i a => ∃ E, V E ∧ E x i a

theorem allVariants (V : Effect S I A → Prop) (existsV : ∃ E, V E) :
    (∀ E, V E → controls D s H E) ↔
    controls D s H (bottom V) ∧ controls D s H (top V) := by
  obtain ⟨Q,u⟩ := existsV
  constructor
  · intro k
    have v := (replaceIff ..).mp (k Q u)
    have e (E) (m : V E) := ((replaceIff ..).mp (k E m)).2
    constructor
    · exact (replaceIff ..).mpr ⟨v.1,fun x i a p =>
        ⟨fun z => (v.2 _ _ _ p).mp (z Q u),fun w E m => (e E m x i a p).mpr w⟩⟩
    refine (replaceIff ..).mpr ⟨v.1,?_⟩
    intro x i a p
    constructor
    · rintro ⟨E,m,t⟩;exact (e E m x i a p).mp t
    exact fun w => ⟨Q,u,(v.2 x i a p).mpr w⟩
  intro h E m
  have ord : weaker (bottom V) (top V) :=
    fun _ _ _ a => ⟨E,m,a E m⟩
  exact (envelopeIff D s H _ _ ord).mpr h E
    ⟨fun _ _ _ k => k E m,fun _ _ _ k => ⟨E,m,k⟩⟩

-- If different choices affect future state beyond the protected bit,
-- include that choice in A. The premise quantifies over that enlarged plant.
theorem adversarialSwitch (V : Effect S I A → Prop)
    (ok : ∀ E, V E → controls D s H E)
    (pick : S → I → A → Effect S I A)
    (h : ∀ x i a, V (pick x i a)) (someV : ∃ E, V E) :
    controls D s H (fun x i a => pick x i a x i a) := by
  obtain ⟨Q,v⟩ := someV
  refine (replaceIff ..).mpr ⟨((replaceIff ..).mp (ok Q v)).1,?_⟩
  intro x i a b
  exact ((replaceIff ..).mp (ok _ (h x i a))).2 x i a b

theorem noLastPrivilege {x i a} (p : realizedAt D s x i a) (v : D.stop x i) :
    ¬∀ E, controls D s H E :=
  fun h => unilateral D p v (fun _ _ _ => True) trivial (h _)

theorem noCompulsion {x i a} (p : realizedAt D s x i a) (v : goal D x i a) :
    ¬∀ E, controls D s H E :=
  fun h => writeStrike D p v (fun _ _ _ => False) id (h _)

-- With optional installation, the cable map is fixed except for the
-- selected input coordinates. A bad path newly energized by selection
-- requires a changed model (or the joint-route construction below).
def panel (B : Board S I A T J) (P : Mask J) : Board S I A T J :=
  {B with contacts := fun x i a j => P j ∧ B.contacts x i a j}

theorem panelIff (B : Board S I A T J) (budget : Mask J → Prop) :
    (∃ P L, budget P ∧ monotone L ∧ controls D s H (acts (panel B P) L)) ↔
      controls D s H (goal D) ∧ clearCut (rows D B s) ∧
      ∃ P, budget P ∧ ∀ p n, must (rows D B s) p → deny (rows D B s) n →
       (rows D B s).mode p=(rows D B s).mode n →
       ∃ j, P j ∧ (rows D B s).active p j ∧ ¬(rows D B s).active n j := by
  constructor
  · rintro ⟨P,L,c,m,q⟩
    obtain ⟨w,k⟩ := (fixedBoard ..).mp q
    obtain ⟨u,z⟩ := (installIff (rows D B s) P).mp ⟨L,m,k⟩
    exact ⟨w,u,P,c,z⟩
  rintro ⟨u,v,P,c,z⟩
  obtain ⟨L,m,g⟩ := (installIff (rows D B s) P).mpr ⟨v,z⟩
  exact ⟨P,L,c,m,(fixedBoard ..).mpr ⟨u,g⟩⟩
end EndPoint
