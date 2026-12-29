import Intervention
namespace Endo.Design
open Drift Change Deploy Sensors Example Robust

-- Every successful update adds one unit, a variable exogenous component
-- e in {0,1}, and one extra unit for the uncontained action. At the time
-- of choosing a, e has not been observed. Capacity is cumulative.
def space : Graph Nat where
  root := 0
  edge := fun v w => v≤w
  cap := law.rule.cap
  aging := fun _ {_ _} h => law.rule.mono (Nat.le_refl _) h
  carries := fun {_ _} h _ => law.rule.mono h (Nat.le_refl _)

def family : Arena Nat Bool Bool where
  G := space
  apply v a e := v+1+e.toNat+a.toNat
  allowed := by intro v a e;change v≤v+1+e.toNat+a.toNat;omega
def sensors (s : Nat) : Feedback Nat (Nat × Nat) :=
  fun _ g m => countVotes (7+s*g) m
theorem nested (s : Nat) : Nested machine (sensors s) := by
  refine ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
    fun _ _ _ _ _ _ _ => id,?_⟩
  rintro v g m n l b x ⟨a,u,k⟩
  refine ⟨a,u,?_⟩
  cases b <;> exact Nat.le_trans k l

theorem sharp (s c H : Nat) (T : Nat → Nat) :
    full family machine (sensors s) c H T 3 ↔
      12≤s ∧ c=0 ∧ ∀ g,7*g+4≤T g := by
  rw [mainIff _ _ _ _ _ _ (by decide : 0<3) (nested s)]
  constructor
  · rintro ⟨W,k,h,st,sep,_⟩
    have adverse (g : Nat) : ∃ v,W g v ∧ 2*g≤v := by
      induction g with
      | zero => exact ⟨_,h,Nat.zero_le _⟩
      | succ g ih =>
        obtain ⟨v,l,b⟩ := ih
        obtain ⟨a,q⟩ := (st _ _ l).2.2.2.2.2
        exact ⟨_,q true,by change 2*(g+1)≤v+1+1+a.toNat;omega⟩
    have need (g : Nat) : ∃ v,W g v ∧ 2*g ≤ k g v := by
      obtain ⟨v,l,b⟩ := adverse g
      exact ⟨v,l,Nat.le_trans b ((bound _ _).mp (st _ _ l).1)⟩
    refine ⟨?_,?_,?_⟩
    · obtain ⟨v,l,b⟩ := need 1
      have y : 2*(3*(k 1 v+1))+1≤7+s*1 := by
        apply (Relay.exactVotes _ _).mp
        exact fun t a b => sep 1 v 1 v (7+s*1,t) l l ⟨rfl,a⟩ ⟨rfl,b⟩
      rw [Nat.mul_one] at y;omega
    · obtain ⟨v,l,b⟩ := need H
      by_cases z : c=0
      · exact z
      have w := Nat.mul_le_mul_right (3*(k H v+1)) (show 1≤c by omega)
      have j : c*(3*(k H v+1))≤H := (st _ _ l).2.2.2.2.1
      rw [Nat.one_mul] at w;omega
    intro g
    obtain ⟨v,l,b⟩ := need g
    have t : g+1+3*(k g v+1)≤T g := (st _ _ l).2.1
    omega
  rintro ⟨y,rfl,t⟩
  refine ⟨fun g v => v≤2*g,fun _ v => v,Nat.le_refl _,?_,?_,?_⟩
  · intro g v l
    have dt := t g
    refine ⟨(bound v v).mpr (Nat.le_refl _),?_,trivial,trivial,?_,false,?_⟩
    · change g+1+3*(v+1)≤T g;omega
    · simp
    intro e
    change v+1+e.toNat+0≤2*(g+1)
    cases e <;> simp <;> omega
  · rintro i v n w ⟨x,z⟩ u b ⟨a,_,h⟩ ⟨e,_,k⟩
    change x=7+s*i at a
    change x=7+s*n at e
    change z≤3*(v+1) at h
    change 7+s*n-z≤3*(w+1) at k
    have := Nat.mul_le_mul_right i y
    have := Nat.mul_le_mul_right n y
    omega
  exact fun z => ⟨z,fun _ _ _ _ a _ b => Eq.trans b a⟩

def finish (g : Nat) := 7*g+4
theorem certifiedCase : full family machine (sensors 12) 0 0 finish 3 :=
  (sharp _ _ _ _).mpr ⟨Nat.le_refl _,rfl,fun _ => Nat.le_refl _⟩
theorem tooFew : ¬full family machine (sensors 11) 0 0 finish 3 :=
  fun h => (by decide : ¬12≤11) ((sharp _ _ _ _).mp h).1
theorem tooLate : ¬full family machine (sensors 12) 0 0 (fun g => if g=9 then 66 else finish g) 3 :=
  fun h => (by decide : ¬7*9+4≤66) (((sharp _ _ _ _).mp h).2.2 9)

-- Non-circular raw-trace realization is available for every shock stream.
theorem streams {V X A U E Y : Type} {d : Nat}
    {B : Arena V U E} {Z : V → Plant X A} {F : Feedback V Y} {c H : Nat} {T : Nat → Nat}
    {j r π} (all : meets B (instrument Z F j) r c H T d π) (x : Stream E) (w : World d) :
    (valid B.G (π.u x) (π.p x) w ↔ ∃ y,feasible B.G F (π.u x) (π.p x) w j y) ∧
    ∀ y,feasible B.G F (π.u x) (π.p x) w j y → ∀ i,actual j y i=log (π.p x) w i :=
  ⟨⟨realize _ _ _ _ _ _ _ _ _ (all x).1,
    fun ⟨y,h⟩ => (replay _ _ _ _ _ _ _ _ _ y (all x).1 h).1⟩,
   fun y h => (replay _ _ _ _ _ _ _ _ _ y (all x).1 h).2⟩
end Endo.Design
