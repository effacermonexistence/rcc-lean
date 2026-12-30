import ResidualPool
namespace Meter
open Drain Drain.Machine
variable {K V Y : Type} (k : Eye K) (P Q : Y → Belief V)

abbrev Step (K : Type) := Pool → K → Nat → Nat → Prop
def current (P : Y → Belief V) (x : V ⊕ Pool) (a : Y) : Pool :=
  match x with
  | .inl v => slice P a v
  | .inr C => C

def probe (F : Step K) : Device K (V ⊕ Pool) Y Unit where
  quiet x := match x with
    | .inl v => forced P v
    | .inr C => zero C
  secured _ := True
  fire x q a _ y d c :=
    F (current P x a) q d c ∧ y=.inr (post k (current P x a) q d c)
  allow _ _ _ _ _ := True

structure Valid (F : Step K) : Prop where
  cheap : ∀ C q d c,F C q d c → legal k C q d c
  live : ∀ C t h,C t h → ¬zero C → ∃ d c,F C (k t h) d c

theorem testOld {F : Step K} (a : Valid k F) (p : Controller Unit Y)
    (x : V ⊕ Pool) (t h) (u : current P x (p []) t h) :
    (probe k P F).Safe k p x t h := by
  induction t using Nat.strongRecOn generalizing h x p with
  | ind t ih =>
    by_cases z : (probe k P F).quiet x
    · exact .rest z trivial
    have b : ¬zero (current P x (p [])) := by
      cases x with
      | inl v => exact fun g => z ⟨_,g⟩
      | inr _ => exact z
    refine .play z ?_ ?_ ?_
    · obtain ⟨d,c,e⟩ := a.live _ _ _ u b
      exact ⟨(),_,d,c,e,rfl⟩
    · rintro _ _ d c ⟨l,_⟩
      have j := a.cheap _ _ _ _ l
      exact ⟨trivial,j.1,j.2 _ _ u rfl⟩
    rintro o _ d c ⟨l,rfl⟩
    have j := a.cheap _ _ _ _ l
    obtain ⟨m,n⟩ := j.2 _ _ u rfl
    apply ih _ (by have := j.1;omega)
    change post _ _ _ _ _ _ _
    unfold post
    rw [Nat.sub_add_cancel m,Nat.sub_add_cancel n]
    exact ⟨u,rfl⟩

theorem oldPass {F : Step K} (a : Valid k F) :
    ∀ y,(probe k P F).pass k Sum.inl (P y) :=
  fun y => ⟨fun _ => y,fun _ b => testOld k P a _ _ _ _ b⟩

theorem allLegal : Valid k (legal k) := by
  refine ⟨fun _ _ _ _ a => a,?_⟩
  intro C t h _ z
  refine ⟨1,0,Nat.le_refl _,?_⟩
  intro i j u _
  exact ⟨Nat.pos_of_ne_zero (fun e => z ⟨j,e ▸ u⟩),Nat.zero_le _⟩

theorem testNew {p x t h} (s : (probe k P (legal k)).Safe k p x t h) :
    (probe k P (legal k)).quiet x ∨ Good k (current P x (p [])) t h := by
  induction s with
  | rest v => exact .inl v
  | @play p x t h _ _ a _ ih =>
    right
    refine .advance (fun d c l => (a () _ d c ⟨l,rfl⟩).2.2) ?_
    intro d c l
    rcases ih () _ _ _ ⟨l,rfl⟩ with z|j
    · exact .settled z
    exact j

theorem characteristic :
    (∀ z,(probe k P (legal k)).pass k Sum.inl (Q z)) ↔ order k P Q := by
  constructor
  · intro v z
    obtain ⟨p,a⟩ := v z
    exact ⟨p [],fun u b => testNew k P (a _ b)⟩
  exact fun h => sufficesFor k P Q h _ _ _ _ _ (oldPass k P (allLegal k))

theorem law : refines k P Q ↔ order k P Q :=
  ⟨fun h => (characteristic k P Q).mp (h _ _ _ _ _ (oldPass k P (allLegal k))),
    sufficesFor k P Q⟩

theorem reflexive : order k P P := (law _ _ _).mp (fun _ _ _ _ _ x => x)
theorem transitive (R : Y → Belief V) (a : order k P Q) (b : order k Q R) :
    order k P R := (law _ _ _).mp (fun _ _ _ m e x =>
    sufficesFor k Q R b _ _ _ m e (sufficesFor k P Q a _ _ _ m e x))
end Meter
