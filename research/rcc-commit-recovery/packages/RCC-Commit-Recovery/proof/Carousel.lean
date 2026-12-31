import OldAuthority
namespace Carousel
open WitnessCut Mobile FaultCuts Charters Terminal Succession TimedSwap OldAuthority

-- Slot g uses a fresh population 4g .. 4g+3. One signer can be
-- arbitrary. Every other signer remembers its single exact choice.
def seats (g : Nat) : Row := [4*g,4*g+1,4*g+2,4*g+3]
def tolerance (g : Nat) := g%2
def risk (x : Nat) := oneWindow x 0 1 (by decide)
def book (g m : Nat) : Book Unit where
  active _ := seats g
  miss _ := m
  detectors _ := seats g
  memory _ _ := seats g
  -- Any two distinct full proposals can share this public view.
  rival _ _ := True
  rejectLoss _ := risk 2
  jointLoss _ _ := risk 1
  eligible _ := List.Subset.refl _
  sharedLeft _ _ := List.Subset.refl _
  sharedRight _ _ := List.Subset.refl _

theorem card (g : Nat) : size (seats g)=4 := by
  have no : (seats g).Nodup := by simp [seats,List.nodup_cons] <;> omega
  have a : size (seats g)≤4 := sizeBound _ _ (List.Subset.refl _)
  have z := shorter (y:=ids (seats g)) no (fun {i} p => (member i _).mpr p)
  exact Nat.le_antisymm a z

theorem price (x : Nat) : loss (risk x)=x := by simp [risk,stable]
theorem alternating (g : Nat) : ready (book g (tolerance g)) := by
  constructor
  · intro q;simp only [book,price,card];unfold tolerance;omega
  intro q u _;simp only [book,price,card];unfold tolerance;omega

theorem compromised (g : Nat) : ¬ready (book g 4) := by
  intro h
  have k := h.1 ()
  simp [book,price,card] at k

theorem disjoint (g h i : Nat) (later : g<h) (a : i∈seats g) : i∉seats h := by
  simp [seats] at *;omega

structure Room where
  turn : Nat
  tick : Nat
  omissions : Nat
  ledger : State Nat

def installed (x : Room) : Version Unit :=
  standard (book x.turn x.omissions)
theorem criterion (x : Room) :
    qualified (installed x) ↔ x.omissions≤1 := by
  rw [installed,deploy]
  constructor
  · intro h;have k := h.1 ()
    simp only [book,price,card] at k;omega
  intro h;constructor
  · intro q;simp only [book,price,card];omega
  intro q u _;simp only [book,price,card];omega

abbrev Action := Option (Cmd Nat)
structure Schedule where
  pick : Room → Nat → Action × Room
  faulty : Room → Nat
  acting : Room → Action → Room → Nat → Prop

-- Four separable duties. Each current reviewer can omit one of them.
def command (x : Room) : Action → Prop
  | none => True
  | some c => valid x.ledger c
def resulting (x : Room) : Action → State Nat
  | none => x.ledger
  | some c => step x.ledger c
def transfer (x : Room) (a : Action) (y : Room) :=
  carry (resulting x a) y.ledger

theorem splitDuty (x : Room) (a : Action) (y : Room) :
    localOK x.ledger a y.ledger ↔ command x a ∧ transfer x a y := by
  cases a with
  | none => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | some _ => exact Iff.rfl

def votes (s : Schedule) (p : Policy Nat Unit) (x : Room) (a : Action)
    (y : Room) : Panel Nat := fun i =>
  i∈seats x.turn ∧
  ((i=s.faulty x ∧ s.acting x a y i) ∨
   (s.pick x i=(a,y) ∧
     (i=4*x.turn ∨ command x a) ∧
     (i=4*x.turn+1 ∨ issued p x.tick a) ∧
     (i=4*x.turn+2 ∨ y.omissions≤1) ∧
     (i=4*x.turn+3 ∨ transfer x a y)))

-- Only the predecessor's support relation activates. The clock and
-- slot counters advance in the model independently of the applicant.
def run (s : Schedule) (p : Policy Nat Unit) : Machine Room Nat where
  view := Room.ledger
  edge x a y := y.tick=x.tick+cost a ∧ y.turn=x.turn+1 ∧
    (installed x).accepts () (votes s p x a y)

def site (s : Schedule) (p : Policy Nat Unit) : Site Room Nat Unit Unit where
  real := run s p
  externalPolicy := p
  installed := installed
  label _ _ _ := ()
  signed := votes s p
  wall := Room.tick

theorem pattern (r : Row) (c : Nat) (h : r.length≤c) :
    admissible (risk c) [[r]] := by
  refine ⟨rfl,?_⟩
  intro z m
  have k : z=[r] := by simpa using m
  subst z;refine ⟨r,h,?_⟩
  intro y v
  have i : y=r := by simpa using v
  subst y
  exact ⟨[],by simp,fun {_} t => List.mem_append_left _ t⟩

variable (s : Schedule) (p : Policy Nat Unit)
theorem detected {x : Room} {a : Action} {y : Room} (omitted : Nat)
    (blame : ∀ i, votes s p x a y i → i=s.faulty x ∨ i=omitted) :
    marked (site s p) x a y := by
  let exc := [s.faulty x,omitted]
  refine ⟨_,⟨[[exc]],pattern exc 2 (by simp [exc]),rfl⟩,?_⟩
  intro i t v
  apply t.2
  simpa [Turnover.allNames,exc] using blame i v

theorem evidence : Evidence (site s p) := by
  constructor
  · exact fun _ _ _ h => h.2.2
  · exact fun _ _ _ h => h.1
  · intro x a y _ no
    by_cases executed : command x a
    · apply detected s p (4*x.turn+3)
      intro i v;rcases v.2 with b|u
      · exact Or.inl b.1
      exact Or.inr (u.2.2.2.2.resolve_right (fun t => no ((splitDuty ..).mpr ⟨executed,t⟩)))
    apply detected s p (4*x.turn)
    intro i v;rcases v.2 with b|u
    · exact Or.inl b.1
    exact Or.inr (u.2.1.resolve_right executed)
  · intro x a y _ no
    apply detected s p (4*x.turn+1)
    intro i v;rcases v.2 with b|u
    · exact Or.inl b.1
    exact Or.inr (u.2.2.1.resolve_right no)
  intro x a y _ no
  apply detected s p (4*x.turn+2)
  intro i v;rcases v.2 with b|u
  · exact Or.inl b.1
  exact Or.inr (u.2.2.2.1.resolve_right (fun z => no ((criterion y).mpr z)))

theorem exclusive {x y z : Room} {a c : Action}
    (q : qualified (installed x))
    (l : (run s p).edge x a y) (r : (run s p).edge x c z) : (a,y)=(c,z) := by
  let exc := [s.faulty x]
  have h : (obligations (installed x).book).contest () ()
      (reliable (seats x.turn) [[exc]]) :=
    ⟨trivial,[[exc]],pattern exc 1 (by simp [exc]),rfl⟩
  obtain ⟨i,v,w,t⟩ := q.1.2 _ _ _ _ _ l.2.2 r.2.2 h
  have ne : i≠s.faulty x := by simpa [Turnover.allNames,exc] using t.2
  have chosen (a : Action) (y : Room) (yes : votes s p x a y i) : s.pick x i=(a,y) := by
    rcases yes.2 with b|u
    · exact (ne b.1).elim
    exact u.1
  exact (chosen a y v).symm.trans (chosen c z w)

theorem badHeld {x y : Room} {a : Action}
    (ok : x.omissions≤1) (bad : 1<y.omissions) :
    ¬(run s p).edge x a y := by
  intro edge
  have q := current _ (evidence s p) ((criterion x).mpr ok) edge
  have e := (criterion y).mp q.2.2
  omega
end Carousel
