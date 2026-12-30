import DepthGap
import OptimalSuite7
namespace Meter.Audit
open Drain Drain.Machine Portfolio7
variable {I J V Y K : Type} (k : Eye K)
-- A single query returns one existential bit, at any chosen price.
structure Query (K V : Type) where
  S : Type
  A : Type
  O : Type
  m : Device K S A O
  e : V → S
  budget : Nat
def offers (L : Library I V Y) (q : Query K V) (i : I) :=
  L.enabled i ∧ L.cost i≤q.budget ∧ ∀ y,q.m.pass k q.e (L.cells i y)
def yes (L : Library I V Y) (q : Query K V) := ∃ i,offers k L q i
def guarantee (L : Library I V Y) (R : Library J V Y) (loss : Nat) :=
  ∀ q,yes k L q → yes k R {q with budget := q.budget+loss}
def cover (L : Library I V Y) (R : Library J V Y) (loss : Nat) :=
  ∀ i,L.enabled i → ∃ j,R.enabled j ∧ R.cost j≤L.cost i+loss ∧
    order k (L.cells i) (R.cells j)
def challenge (L : Library I V Y) (loss : Nat) (i : I) : Query K V :=
  ⟨_,_,_,probe k (L.cells i) (legal k),Sum.inl,L.cost i+loss⟩
theorem price (L : Library I V Y) (R : Library J V Y) (loss) :
    guarantee k L R loss ↔ cover k L R loss := by
  constructor
  · intro h i e
    obtain ⟨j,w,b,l⟩ := h (challenge k L 0 i)
      ⟨i,e,Nat.le_refl _,oldPass _ _ (allLegal _)⟩
    exact ⟨j,w,b,(characteristic _ _ _).mp l⟩
  rintro h q ⟨i,e,b,y⟩
  obtain ⟨j,w,l,z⟩ := h i e
  exact ⟨j,w,Nat.le_trans l (Nat.add_le_add_right b loss),
    sufficesFor _ _ _ z _ _ _ q.m q.e y⟩

inductive Test (K V : Type) where
| leaf (accept : Bool)
| ask (q : Query K V) (positive negative : Test K V)
def depth : Test K V → Nat
| .leaf _ => 0
| .ask _ a b => max (depth a) (depth b)+1
open Classical in
noncomputable def verdict (L : Library I V Y) : Test K V → Bool
| .leaf a => a
| .ask q a b => if yes k L q then verdict L a else verdict L b
def shifted (L : Library I V Y) (loss : Nat) : Library I V Y :=
  ⟨L.enabled,fun i => L.cost i+loss,L.cells⟩
def copied (L : Library I V Y) (loss : Nat) (l : List I) : Library I V Y :=
  ⟨fun i => i∈l ∧ L.enabled i,fun i => L.cost i+loss,L.cells⟩
def basis (L : Library I V Y) (l : List I) :=
  ∀ i,L.enabled i → ∃ j,j∈l ∧ L.enabled j ∧ L.cost j≤L.cost i ∧ order k (L.cells i) (L.cells j)
def correct (L : Library I V Y) (loss : Nat) (a : Test K V) :=
  ∀ (J : Type) (R : Library J V Y),verdict k R a=true ↔ guarantee k L R loss

variable (L : Library I V Y) (loss : Nat)
theorem trace (t : Test K V) :
    ∃ l : List I,l.length≤depth t ∧
      ∀ u : List I,(∀ i,i∈l → i∈u) →
        verdict k (copied L loss u) t = verdict k (shifted L loss) t := by
  classical
  induction t with
  | leaf => exact ⟨[],Nat.le_refl _,fun _ _ => rfl⟩
  | ask q a b ha hb =>
    by_cases y : yes k (shifted L loss) q
    · obtain ⟨i,e,l,z⟩ := y
      obtain ⟨w,m,f⟩ := ha
      refine ⟨i::w,by rw [depth,List.length_cons];omega,?_⟩
      intro u h
      have j : yes k (copied L loss u) q := ⟨i,⟨h _ List.mem_cons_self,e⟩,l,z⟩
      rw [verdict,verdict,if_pos j,if_pos (show yes k (shifted L loss) q from ⟨i,e,l,z⟩)]
      exact f u (fun _ x => h _ (List.mem_cons_of_mem _ x))
    obtain ⟨w,m,f⟩ := hb
    refine ⟨w,by rw [depth];omega,?_⟩
    intro u h
    have j : ¬yes k (copied L loss u) q := by
      rintro ⟨i,⟨_,a⟩,l,z⟩;exact y ⟨i,a,l,z⟩
    rw [verdict,verdict,if_neg j,if_neg y]
    exact f u h

theorem lower (t : Test K V) (h : correct k L loss t) :
    ∃ l : List I,l.length≤depth t ∧ basis k L l := by
  obtain ⟨l,b,x⟩ := trace k L loss t
  have passes : verdict k (shifted L loss) t=true :=
    (h _ _).mpr ((price _ _ _ _).mpr (fun i e => ⟨i,e,Nat.le_refl _,reflexive _ _⟩))
  have test := (h _ _).mp ((x l (fun _ u => u)).trans passes)
  refine ⟨l,b,?_⟩
  intro i a
  obtain ⟨j,⟨w,e⟩,c,q⟩ := (price _ _ _ _).mp test i a
  change L.cost j+loss≤L.cost i+loss at c
  exact ⟨j,w,e,by omega,q⟩

def fixed : List I → Test K V
| [] => .leaf true
| i::l => .ask (challenge k L loss i) (fixed l) (.leaf false)
theorem fixedDepth (l : List I) : depth (fixed k L loss l)=l.length := by
  induction l <;> simp_all [fixed,depth]
theorem positive (R : Library J V Y) (l : List I) :
    verdict k R (fixed k L loss l)=true ↔ ∀ i,i∈l → yes k R (challenge k L loss i) := by
  classical
  induction l with
  | nil => simp [verdict,fixed]
  | cons i l ih =>
    rw [fixed,verdict];by_cases a : yes k R (challenge k L loss i) <;> simp [a,verdict,ih]

-- The basis list is pruned to enabled entries when necessary.
theorem upper (l : List I) (v : basis k L l) :
    ∃ t,correct k L loss t ∧ depth t≤l.length := by
  classical
  let s := l.filter (fun i => decide (L.enabled i))
  refine ⟨fixed k L loss s,?_,by rw [fixedDepth];exact List.length_filter_le _ _⟩
  intro J R
  rw [positive,price]
  constructor
  · intro h i a
    obtain ⟨j,x,b,c,r⟩ := v _ a
    obtain ⟨m,w,y,t⟩ := h j (List.mem_filter.mpr ⟨x,decide_eq_true b⟩)
    change R.cost m≤L.cost j+loss at y
    exact ⟨m,w,by omega,transitive _ _ _ _ r ((characteristic _ _ _).mp t)⟩
  intro h i a
  obtain ⟨j,e,b,m⟩ := h i (of_decide_eq_true (List.mem_filter.mp a).2)
  exact ⟨j,e,b,(characteristic _ _ _).mpr m⟩

theorem optimal (n : Nat) :
    (∃ t,correct k L loss t ∧ depth t≤n) ↔ ∃ l : List I,l.length≤n ∧ basis k L l := by
  constructor
  · rintro ⟨t,h,a⟩
    obtain ⟨l,b,z⟩ := lower _ _ _ t h
    exact ⟨l,Nat.le_trans b a,z⟩
  rintro ⟨l,b,z⟩
  obtain ⟨t,a,u⟩ := upper _ _ _ _ z
  exact ⟨t,a,Nat.le_trans u b⟩
end Meter.Audit
