import Reset
namespace Arrow.Drift

-- Normalized observations: first read reveals a regime p independent of the
-- unknown sign. Each subsequent read gives an allowed displacement y.
-- Reads are nondestructive. Any allowed reply can follow any feasible prefix.
variable {I P Y : Type}
abbrev Channel (I P Y : Type) := P → Bool → I → I → Y → Prop
structure Plan (I P Y : Type) where
  first : I
  ask : P → List Y → I

-- Replies stored newest first. A policy gets no sign or future reply.
def last (q : Plan I P Y) (p : P) : List Y → I
  | [] => q.first
  | _::l => q.ask p l

variable (R : Channel I P Y)
def feasible (q : Plan I P Y) (p : P) (d : Bool) : List Y → Prop
  | [] => True
  | y::l => feasible q p d l ∧ R p d (last q p l) (q.ask p l) y

def solvesIn (m : Nat) :=
  ∃ (q : Plan I P Y) (f : P → List Y → Bool),
    ∀ p d l, l.length=m → feasible R q p d l → f p l=d

def edge (p : P) (i j : I) :=
  ∀ y, R p true i j y → R p false i j y → False

def hub := ∃ i, ∀ p, ∃ j, edge R p i j
def covered := ∀ p, ∃ i j, edge R p i j

theorem decision (m : Nat) :
    solvesIn R m ↔ ∃ q, ∀ p l, l.length=m →
    feasible R q p true l → feasible R q p false l → False := by
  classical
  constructor
  · rintro ⟨q,f,h⟩
    exact ⟨q,fun p l a u v => (by decide : true≠false)
      ((h p true l a u).symm.trans (h p false l a v))⟩
  rintro ⟨q,h⟩
  refine ⟨q,fun p l => decide (feasible R q p true l),?_⟩
  intro p d l a b
  cases d with
  | true => exact decide_eq_true b
  | false => exact decide_eq_false fun z => h p l a z b

theorem one [Nonempty P] : ¬solvesIn R 0 := by
  rintro ⟨q,f,h⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  exact (by decide : true≠false) ((h p true [] rfl trivial).symm.trans (h p false [] rfl trivial))

theorem two : solvesIn R 1 ↔ hub R := by
  rw [decision]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q.first,fun p => ⟨q.ask p [],fun y a b => h p [y] rfl ⟨trivial,a⟩ ⟨trivial,b⟩⟩⟩
  rintro ⟨i,k⟩
  refine ⟨⟨i,fun p _ => Classical.choose (k p)⟩,?_⟩
  intro p l a u v
  match l with
  | [y] => exact Classical.choose_spec (k p) y u.2 v.2
  | [] | _::_::_ => simp at a

theorem badRegime (p : P) (bad : ¬∃ i j, edge R p i j) (q : Plan I P Y) :
    ∃ tape : Nat → List Y, (tape 0=[]) ∧
    (∀ t, ∃ y, tape (t+1)=y::tape t) ∧
    (∀ t, (tape t).length=t ∧ feasible R q p true (tape t) ∧ feasible R q p false (tape t)) := by
  classical
  have same (l : List Y) :
      ∃ y, R p true (last q p l) (q.ask p l) y ∧ R p false (last q p l) (q.ask p l) y := by
    apply Classical.byContradiction
    intro e
    exact bad ⟨_,_,fun y a b => e ⟨y,a,b⟩⟩
  let tape := fun n => Nat.rec (motive:=fun _ => List Y) [] (fun _ l => Classical.choose (same l)::l) n
  refine ⟨tape,rfl,fun _ => ⟨_,rfl⟩,?_⟩
  intro t
  induction t with
  | zero => exact ⟨rfl,trivial,trivial⟩
  | succ t h =>
    have e := Classical.choose_spec (same (tape t))
    exact ⟨congrArg Nat.succ h.1,⟨h.2.1,e.1⟩,⟨h.2.2,e.2⟩⟩

theorem requiresPair (m : Nat) (ok : solvesIn R m) : covered R := by
  obtain ⟨q,h⟩ := (decision R m).mp ok
  intro p
  apply Classical.byContradiction
  intro bad
  obtain ⟨tape,_,_,u⟩ := badRegime R p bad q
  exact h p _ (u m).1 (u m).2.1 (u m).2.2

theorem three [Nonempty I] : solvesIn R 2 ↔ covered R := by
  refine ⟨requiresPair R 2,?_⟩
  intro h
  let i := fun p => Classical.choose (h p)
  have k (p) : ∃ j, edge R p (i p) j := Classical.choose_spec (h p)
  obtain ⟨r⟩ := (inferInstance : Nonempty I)
  apply (decision R 2).mpr
  refine ⟨⟨r,fun p l => if l.isEmpty then i p else Classical.choose (k p)⟩,?_⟩
  intro p l a u v
  match l with
  | [y,z] => exact Classical.choose_spec (k p) y u.2 v.2
  | [] | [_] | _::_::_::_ => simp at a

theorem trichotomy [Nonempty I] [Nonempty P] :
    ¬solvesIn R 0 ∧ (solvesIn R 1 ↔ hub R) ∧ (solvesIn R 2 ↔ covered R) ∧
      ((∃ m, solvesIn R m) ↔ solvesIn R 2) :=
  ⟨one R,two R,three R,fun ⟨m,h⟩ => (three R).mpr (requiresPair R m h),fun h => ⟨_,h⟩⟩
end Arrow.Drift
