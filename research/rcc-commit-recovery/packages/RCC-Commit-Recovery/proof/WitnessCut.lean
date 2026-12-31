import Conservative

/- A decision slot may be observed through different local views. The
   acceptance rule sees only a public question and its support set.
   Neither admissibility in the real world nor a list of honest voters
   is handed to the evaluator. -/
namespace WitnessCut
variable {Q I : Type}
abbrev Panel (I : Type) := I → Prop
abbrev Rule (Q I : Type) := Q → Panel I → Prop

structure Spec (Q I : Type) where
  need : Rule Q I
  -- For each possible invalid underlying transition: a set of
  -- effective detectors which cannot support this decision.
  invalid : Q → Panel I → Prop
  -- For each jointly possible competing pair: the set that cannot
  -- support both. Single and joint obligations are intentionally distinct.
  contest : Q → Q → Panel I → Prop

def hit (s d : Panel I) := ∃ i, s i ∧ d i
def shared (s t d : Panel I) := ∃ i, s i ∧ t i ∧ d i
def serves (p : Spec Q I) (a : Rule Q I) := ∀ q s, p.need q s → a q s
def blocks (p : Spec Q I) (a : Rule Q I) :=
  ∀ q s d, a q s → p.invalid q d → hit s d
def excludes (p : Spec Q I) (a : Rule Q I) :=
  ∀ q u s t d, a q s → a u t → p.contest q u d → shared s t d
def sound (p : Spec Q I) (a : Rule Q I) := blocks p a ∧ excludes p a
def feasible (p : Spec Q I) := sound p p.need

-- All sets of support disjoint from the guaranteed detectors are
-- possible in the saturated invalid-world model. Dually for pairs.
def breach (p : Spec Q I) (a : Rule Q I) :=
  ∃ q s d, a q s ∧ p.invalid q d ∧ ∀ i, d i → ¬s i
def fork (p : Spec Q I) (a : Rule Q I) :=
  ∃ q u s t d, a q s ∧ a u t ∧ p.contest q u d ∧ ∀ i, d i → ¬(s i ∧ t i)

theorem single (p : Spec Q I) (a : Rule Q I) : blocks p a ↔ ¬breach p a := by
  constructor
  · rintro b ⟨q,s,d,g,r,no⟩
    obtain ⟨i,y,z⟩ := b q s d g r
    exact no i z y
  intro h q s d g r
  apply Classical.byContradiction;intro bad
  exact h ⟨q,s,d,g,r,fun i z y => bad ⟨i,y,z⟩⟩

theorem double (p : Spec Q I) (a : Rule Q I) : excludes p a ↔ ¬fork p a := by
  constructor
  · rintro b ⟨q,u,s,t,d,g,v,e,no⟩
    obtain ⟨i,y,z,r⟩ := b q u s t d g v e
    exact no i r ⟨y,z⟩
  intro h q u s t d g v e
  apply Classical.byContradiction;intro bad
  exact h ⟨q,u,s,t,d,g,v,e,fun i z y => bad ⟨i,y.1,y.2,z⟩⟩

def extend (p : Spec Q I) : Rule Q I :=
  fun q s => ∃ t, p.need q t ∧ ∀ i, t i → s i

def upward (a : Rule Q I) := ∀ q s t, a q s → (∀ i, s i → t i) → a q t

theorem extendReady (p : Spec Q I) : serves p (extend p) ∧ upward (extend p) := by
  constructor
  · exact fun _ _ h => ⟨_,h,fun _ => id⟩
  rintro q s t ⟨v,k,m⟩ u
  exact ⟨v,k,fun i v => u i (m i v)⟩

theorem least (p : Spec Q I) (a : Rule Q I) (ready : serves p a)
    (mon : upward a) : ∀ q s, extend p q s → a q s := by
  rintro q s ⟨t,w,v⟩;exact mon q t s (ready q t w) v

theorem extendSafe (p : Spec Q I) (ok : feasible p) : sound p (extend p) := by
  constructor
  · rintro q s d ⟨t,w,m⟩ e
    obtain ⟨i,f,g⟩ := ok.1 q t d w e
    exact ⟨i,m i f,g⟩
  rintro q u s t d ⟨x,v,j⟩ ⟨y,w,k⟩ e
  obtain ⟨i,f,g,h⟩ := ok.2 q u x y d v w e
  exact ⟨i,j i f,k i g,h⟩

theorem exact (p : Spec Q I) :
    (∃ a, serves p a ∧ ¬breach p a ∧ ¬fork p a) ↔ feasible p := by
  constructor
  · rintro ⟨a,yes,b,c⟩
    exact ⟨fun q s d m => (single ..).mpr b q s d (yes q s m),
      fun q u s t d i j => (double ..).mpr c q u s t d (yes q s i) (yes u t j)⟩
  intro f
  have y := extendSafe p f
  exact ⟨extend p,(extendReady p).1,(single ..).mp y.1,(double ..).mp y.2⟩

-- Exact same criterion even when an extra endorsement cannot cause a veto.
theorem monotone (p : Spec Q I) :
    (∃ a, serves p a ∧ upward a ∧ sound p a) ↔ feasible p := by
  constructor
  · rintro ⟨a,y,_,b,c⟩
    exact (exact p).mp ⟨a,y,(single ..).mp b,(double ..).mp c⟩
  intro ok
  exact ⟨_,(extendReady p).1,(extendReady p).2,extendSafe p ok⟩
end WitnessCut
