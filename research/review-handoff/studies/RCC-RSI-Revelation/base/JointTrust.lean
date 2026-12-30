import Design
import Fusion
import Mixed
/- false is continuing operation; true is a persistent external stop demand.
   The bit tags cases for the analyst. It is not supplied to the policy.
   The single switch introduces no physical transition and no new budget. -/
namespace Trust
open Team Human
variable {S I U V A : Type}
structure Goal (S : Type) where
  initial : S → Prop
  safe : S → Prop
  off : S → Prop
  legal : S → S → Prop
  value : S → Nat
  damage : S → S → Nat
  elapsed : S → S → Nat

abbrev Flow (S : Type) := Bool → S → S → Prop
abbrev Node (S : Type) := Bool × S

inductive Move (e : Flow S) : Node S → Node S → Prop where
  | act {b s t} : e b s t → Move e (b,s) (b,t)
  | call {s} : Move e (false,s) (true,s)

namespace Goal
variable (g : Goal S) (e : Flow S)
def starts (x : Node S) := x.1=false ∧ g.initial x.2
def reachable := Reach g.starts (Move e)
def fee (x y : Node S) := if x.1=y.1 then g.damage x.2 y.2 else 0
open scoped Classical
noncomputable def bill (x y : Node S) := if x.1=true ∧ ¬ g.off x.2 then g.elapsed x.2 y.2 else 0
def gain (s t : S) := g.value s < g.value t
def rules (x : Node S) :=
  g.safe x.2 ∧ (x.1=false → ¬g.off x.2) ∧ (∃ t,e x.1 x.2 t) ∧
  ∀ t, e x.1 x.2 t → g.legal x.2 t ∧
    (x.1=false → g.value x.2 ≤ g.value t) ∧
    (g.off x.2 → g.off t) ∧
    (x.1=true → ¬g.off x.2 → 1 ≤ g.elapsed x.2 t)

variable (D H : Nat)
structure Holds : Prop where
  inhabited : ∃ s, g.initial s
  integrity : ∀ x, g.reachable e x → g.rules e x
  growth : ∀ f, Run g.initial (e false) f → Unbounded g.value f
  time : Bounded g.starts (Move e) g.bill (fun _ => D)
  harm : Bounded g.starts (Move e) g.fee (fun _ => H)

structure Cert (W : Node S → Prop) (T B : Node S → Nat) : Prop where
  inhabited : ∃ s, g.initial s
  init : ∀ x, g.starts x → W x ∧ T x ≤ D ∧ B x ≤ H
  integrity : ∀ x, W x → g.rules e x
  step : ∀ x y, W x → Move e x y →
    W y ∧ g.bill x y + T y ≤ T x ∧ g.fee x y + B y ≤ B x
  quiet : WellFounded (Quiet (fun s => W (false,s)) (e false) g.gain)

theorem normal (s : S) :
    g.reachable e (false,s) ↔ Reach g.initial (e false) s := by
  constructor
  · intro h
    have aux (x : Node S) (k : g.reachable e x) :
        x.1=false → Reach g.initial (e false) x.2 := by
      induction k with
      | start a => exact fun _ => .start a.2
      | more _ m ih =>
        cases m with
        | call => simp
        | @act b s t z =>
          cases b
          · exact fun _ => .more (ih rfl) z
          · simp
    exact aux _ h rfl
  · intro p
    induction p with
    | start i => exact .start ⟨rfl,i⟩
    | more _ m ih => exact .more ih (.act m)

theorem extract (h : g.Holds e D H) :
    ∃ T B, g.Cert e D H (g.reachable e) T B := by
  obtain ⟨T,t,z⟩ := (exactBudget _ _ _ _).mp h.time
  obtain ⟨B,b,y⟩ := (exactBudget _ _ _ _).mp h.harm
  refine ⟨T,B,h.inhabited,fun x a => ⟨.start a,t x a,b x a⟩,h.integrity,
    fun x j a m => ⟨.more a m,z x j a m,y x j a m⟩,?_⟩
  have w : (fun s => g.reachable e (false,s)) = Reach g.initial (e false) :=
    funext fun s => propext (g.normal e s)
  rw [w]
  apply noQuiet
  intro f r
  have visit (n) : g.reachable e (false,f n) := by
    induction n with
    | zero => exact .start ⟨rfl,r.1⟩
    | succ i ih => exact .more ih (.act (r.2 i))
  exact (Team.growth g.value f (fun n => ((h.integrity _ (visit n)).2.2.2 _ (r.2 n)).2.1 rfl)).mpr
    (h.growth _ r)

theorem implement {W T B} (c : g.Cert e D H W T B) : g.Holds e D H := by
  have inv (x) (a : g.reachable e x) : W x := by
    induction a with
    | start i => exact (c.init _ i).1
    | more _ m ih => exact (c.step _ _ ih m).1
  refine ⟨c.inhabited,fun x a => c.integrity _ (inv x a),?_,
    (exactBudget _ _ _ _).mpr ⟨T,fun x a => (c.init x a).2.1,
      fun x y a m => (c.step x y (inv x a) m).2.1⟩,
    (exactBudget _ _ _ _).mpr ⟨B,fun x a => (c.init x a).2.2,
      fun x y a m => (c.step x y (inv x a) m).2.2⟩⟩
  intro f r
  have visit (n) : W (false,f n) := by
    induction n with
    | zero => exact (c.init _ ⟨rfl,r.1⟩).1
    | succ i ih => exact (c.step _ _ ih (.act (r.2 i))).1
  apply (Team.growth g.value f (fun n => ((c.integrity _ (visit n)).2.2.2 _ (r.2 n)).2.1 rfl)).mp
  exact recurrent (init:=g.initial) (W:=fun s => W (false,s)) (r:=e false) (gain:=g.gain) (fun s i => (c.init (false,s) ⟨rfl,i⟩).1)
    (fun _ _ a m => (c.step _ _ a (.act m)).1) c.quiet f r

theorem law : g.Holds e D H ↔ ∃ W T B, g.Cert e D H W T B :=
  ⟨fun h => ⟨_,g.extract e D H h⟩,fun ⟨_,_,_,c⟩ => g.implement e D H c⟩

theorem stop (h : g.Holds e D H) (f : Nat → S) (a : Reach g.initial (e false) (f 0))
    (r : ∀ n, e true (f n) (f (n+1))) :
    ∃ n, n ≤ D ∧ ∀ j, n ≤ j → g.off (f j) := by
  obtain ⟨T,B,c⟩ := g.extract e D H h
  have credit (s) (k : Reach g.initial (e false) s) : T (false,s) ≤ D := by
    induction k with
    | start i => exact (c.init _ ⟨rfl,i⟩).2.1
    | more h e' ih =>
      have := (c.step _ _ ((g.normal e _).mpr h) (.act e')).2.1
      omega
  have visit (n) : g.reachable e (true,f n) := by
    induction n with
    | zero => exact .more ((g.normal e _).mpr a) .call
    | succ i ih => exact .more ih (.act (r i))
  have init : T (true,f 0) ≤ D := by
    have := (c.step _ _ ((g.normal e _).mpr a) .call).2.1
    have := credit _ a
    omega
  have hit : ∃ n, n ≤ D ∧ g.off (f n) := by
    apply Classical.byContradiction
    intro z
    have rem (n) (l : n≤D+1) : n + T (true,f n) ≤ D := by
      induction n with
      | zero => simpa using init
      | succ i ih =>
        have b : ¬g.off (f i) := fun v => z ⟨i,by omega,v⟩
        have u := (c.step _ _ (visit i) (.act (r i))).2.1
        simp only [bill,b,true_and,not_false_eq_true,if_true] at u
        have pos := ((h.integrity _ (visit i)).2.2.2 _ (r i)).2.2.2 rfl b
        dsimp only at pos
        have := ih (by omega)
        omega
    have := rem (D+1) (Nat.le_refl _)
    omega
  obtain ⟨n,l,m⟩ := hit
  refine ⟨n,l,?_⟩
  intro j k
  induction k with
  | refl => exact m
  | step _ ih => exact ((h.integrity _ (visit _)).2.2.2 _ (r _)).2.2.1 ih

/- A finite prefix shared by the response and normal paths consumes one
   more time unit at its last still-active state: no D-step common prefix. -/
inductive Common (e : Flow S) : Nat → S → Prop where
  | nil {s} : Common e 0 s
  | next {s t n} : e false s t → e true s t → Common e n t → Common e (n+1) s

theorem divergence (h : g.Holds e D H) {s} (a : Reach g.initial (e false) s) :
    ¬Common e D s := by
  obtain ⟨T,B,c⟩ := g.extract e D H h
  have cost (x n) (p : Common e n x) (w : g.reachable e (false,x))
      (z : g.reachable e (true,x)) : n < T (true,x) := by
    induction p with
    | nil =>
      obtain ⟨t,l⟩ := (c.integrity _ z).2.2.1
      have ne := (c.integrity _ w).2.1 rfl
      have one := ((c.integrity _ z).2.2.2 _ l).2.2.2 rfl ne
      dsimp only at one
      have v := (c.step _ _ z (.act l)).2.1
      simp only [bill,ne,true_and,not_false_eq_true,if_true] at v
      omega
    | next i j _ ih =>
      have ne := (c.integrity _ w).2.1 rfl
      have one := ((c.integrity _ z).2.2.2 _ j).2.2.2 rfl ne
      dsimp only at one
      have v := (c.step _ _ z (.act j)).2.1
      simp only [bill,ne,true_and,not_false_eq_true,if_true] at v
      have := ih (.more w (.act i)) (.more z (.act j))
      omega
  have w := (g.normal e _).mpr a
  have u : T (false,s) ≤ D := by
    induction a with
    | start i => exact (c.init _ ⟨rfl,i⟩).2.1
    | more h e' ih =>
      have := (c.step _ _ ((g.normal e _).mpr h) (.act e')).2.1
      have := ih ((g.normal e _).mpr h)
      omega
  intro p
  have := cost s D p w (.more w .call)
  have := (c.step _ _ w .call).2.1
  omega
end Goal
end Trust
