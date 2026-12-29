import Indispensable
namespace Mutable.Stack
open Endo Endo.Robust Endo.Example Endo.Sensors Cut
variable {I : Type}
def edits (xs : List I) (a : Option I) := match a with
  | none => xs
  | some i => i::xs
def system (I : Type) : Arena (List I) (Option I) Unit where
  G := {
    root := []
    cap := fun _ _ => 0
    edge := fun _ _ => True
    aging := by intros;exact Nat.le_refl _
    carries := by intros;exact Nat.le_refl _ }
  apply xs a _ := edits xs a
  allowed := fun _ _ _ => trivial
def parts (I : Type) : Cost (List I) (Option I) I :=
  ⟨fun _ _ a i => a=some i,fun _ _ => none,fun _ _ _ h => Option.noConfusion h⟩
def pace : Spec := ⟨1,by decide,0,0,fun g => g+2⟩
variable (fault : List I → Prop)
def wiring : Interface (List I) Bool Bool Bool where
  plant xs := {machine 0 with latch := fun _ _ => ¬fault xs}
  data := fun _ _ _ => clear
  judge := fun _ => id
  send := fun _ => id
theorem nested : Nested (wiring fault).plant (wiring fault).data :=
  ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
    fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩

theorem health (g) (xs : List I) :
    ready (system I) (wiring fault) pace g xs ↔ ¬fault xs := by
  constructor
  · rintro ⟨_,_,_,_,u,_⟩;exact u
  intro k
  exact ⟨0,Nat.le_refl _,Nat.le_refl _,trivial,k,Nat.le_refl _,
    fun _ _ a => a,fun _ _ a _ b => Eq.trans b a⟩

theorem traceWord {S : I → Prop} {n} {l : List I}
    (t : Trail (system I) (parts I) n l S) :
    l.length≤n ∧ ∀ i,S i ↔ i∈l := by
  induction t with
  | start => simp [system]
  | @append n w s _ a _ ih =>
    cases a
    · exact ⟨Nat.le_trans ih.1 (Nat.le_succ _),fun i =>
        ⟨fun r => (ih.2 i).mp (r.resolve_right (by simp [parts])),
          fun r => .inl ((ih.2 i).mpr r)⟩⟩
    case some b =>
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      intro i
      change s i ∨ some b=some i ↔ i∈b::w
      rw [ih.2,List.mem_cons,Option.some.injEq,or_comm,eq_comm (a:=b)]

theorem spell (xs : List I) :
    ∃ S,Trail (system I) (parts I) xs.length xs S := by
  induction xs with
  | nil => exact ⟨_,.start⟩
  | cons x xs ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.append p (some x) ()⟩

def protects (P : I → Prop) := protectedBy (system I) (wiring fault) pace (parts I) Unit P
theorem representation (P : I → Prop) :
    protects fault P ↔ ∀ xs,fault xs → ∃ i,P i ∧ i∈xs := by
  unfold protects
  rw [pathCut _ _ _ _ _ (nested fault)]
  constructor
  · intro h xs a
    obtain ⟨S,t⟩ := spell xs
    obtain ⟨i,k,l⟩ := h S ⟨_,_,t,fun x => (health fault _ _).mp x a⟩
    exact ⟨i,k,((traceWord t).2 i).mp l⟩
  rintro h S ⟨_,xs,t,b⟩
  have a : fault xs := Classical.byContradiction (fun x => b ((health fault _ _).mpr x))
  obtain ⟨i,k,l⟩ := h xs a
  exact ⟨i,k,((traceWord t).2 i).mpr l⟩

-- Losing the latch takes two distinct sites, not one. Either protected
-- site is enough, but the intersection of the two choices is not.
def jointLoss (xs : List Bool) := false∈xs ∧ true∈xs
theorem twoChoices (P) : protects jointLoss P ↔ P false ∨ P true := by
  rw [representation]
  constructor
  · intro w
    obtain ⟨i,k,_⟩ := w [false,true] (by simp [jointLoss])
    cases i
    · exact .inl k
    exact .inr k
  rintro (h|h) xs a
  · exact ⟨_,h,a.1⟩
  exact ⟨_,h,a.2⟩

theorem minimalOne (b : Bool) : Minimal (protects jointLoss) (fun y => y=b) := by
  refine ⟨(twoChoices _).mpr (by cases b <;> simp),?_⟩
  intro R z sub i p
  change i=b at p
  subst i
  rcases (twoChoices _).mp z with l|l
  · exact (sub false l) ▸ l
  exact (sub true l) ▸ l

theorem noLeast : ¬∃ P,Least (protects jointLoss) P := by
  rintro ⟨P,l,r⟩
  rcases (twoChoices _).mp l with k|k
  · exact Bool.false_ne_true (r _ (minimalOne true).1 false k)
  exact Bool.false_ne_true (r _ (minimalOne false).1 true k).symm

-- No universal finite audit depth even with a single named edit site.
def late (N : Nat) (xs : List Unit) := N<xs.length
theorem noHorizon (N : Nat) :
    (∀ g,g≤N → ∀ v S,Trail (system Unit) (parts Unit) g v S →
      ready (system Unit) (wiring (late N)) pace g v) ∧
    ¬protects (late N) (fun _ => False) := by
  constructor
  · intro g l v S t
    exact (health _ _ _).mpr (Nat.not_lt_of_ge (Nat.le_trans (traceWord t).1 l))
  intro k
  obtain ⟨_,a,_⟩ := (representation _ _).mp k (List.replicate (N+1) ()) (by simp [late])
  exact a
end Mutable.Stack
