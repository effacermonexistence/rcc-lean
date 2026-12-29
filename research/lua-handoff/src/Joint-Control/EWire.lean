import EClasses
import Conclusions
namespace RCC17
open RCC14.Deadline (oddFan)
open RCC16
abbrev Path := (i : Nat) → Fin (oddFan i)
def positive (i : Nat) : 0 < oddFan i := by unfold oddFan;split <;> decide
def blank : Path := fun i => ⟨0,positive i⟩

/- An actual initial message and one actual letter at each time. No
   condition on advance knowledge until a separate source is fixed. -/
abbrev Sent (g : Stream) := (t : Nat) → Fin (radix g t)
variable {W X : Type}
def recordAt {g : Stream} {k : Nat} (e : W → Fin k) (s : W → Sent g) (t : Nat) (w : W) :=
  (e w,takePath s t w)

def Timely {g : Stream} {k : Nat} (a : W → Path) (e : W → Fin k)
    (s : W → Sent g) (h : Nat) :=
  ∀ t, t<h → ∀ x y, recordAt e s (t+1) x = recordAt e s (t+1) y → a x t = a y t

def Full (a : W → Path) := ∀ path : Path, ∃ w, a w = path

def cell (a : W → Path) (z : Path) (i : Nat) (x : W) :=
  ∀ j, j<i → a x j = z j

theorem nextRecord {g : Stream} {k : Nat} (e : W → Fin k) (s : W → Sent g)
    (t : Nat) (x y : W) :
    recordAt e s (t+1) x = recordAt e s (t+1) y ↔
    recordAt e s t x = recordAt e s t y ∧ s x t = s y t := by
  constructor
  · intro eq
    have q := congrArg Prod.snd eq
    exact ⟨Prod.ext (show e x = e y from congrArg (fun t => t.1) eq) (funext fun i => congrFun q ⟨i.val,by omega⟩),
      congrFun q ⟨t,by omega⟩⟩
  · rintro ⟨eq,j⟩
    refine Prod.ext (show e x = e y from congrArg (fun t => t.1) eq) (funext fun i => ?_)
    by_cases b : i.val=t
    · exact (show s x i.val = s y i.val by rw [b];exact j)
    · exact congrFun (congrArg Prod.snd eq) ⟨i.val,by omega⟩

theorem distinctRecords {a : W → Path} (rich : Full a) {g : Stream} {k : Nat}
    (e : W → Fin k) (s : W → Sent g) {H : Nat} (safe : Timely a e s H)
    (n t : Nat) (endBy : t+n ≤ H) (z : Path) :
    Pack (cell a z t) (recordAt e s t) (need g t n) := by
  classical
  induction n generalizing t z with
  | zero =>
    obtain ⟨w,h⟩ := rich z
    rw [need]
    exact ⟨fun _ => w,fun _ _ _ => congrFun h _,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let child (i : Fin (oddFan t)) : Path :=
      fun j => if h : t=j then h ▸ i else z j
    let q := need g (t+1) n
    have p (i : Fin (oddFan t)) := ih (t+1) (by omega) (child i)
    let f := fun i => Classical.choose (p i)
    have prior (i) (j : Fin q) : cell a z t (f i j) := by
      intro u lt
      rw [(Classical.choose_spec (p i)).1 j u (by omega)]
      simp [child,show t ≠ u by omega]
    have lab (i) (j : Fin q) : a (f i j) t = i := by
      rw [(Classical.choose_spec (p i)).1 j t (by omega)]
      simp [child]
    let m := need g t (n+1)
    have pos : 0<m := by
      have v := live g (t+(n+1)) t
      unfold w at v
      rw [Nat.add_sub_cancel_left] at v
      exact v
    apply Classical.byContradiction
    intro no
    have cov := (coverIff (cell a z t) (recordAt e s t) (m-1)).mpr
      (by rwa [Nat.sub_add_cancel pos])
    obtain ⟨c,hc⟩ := cov
    let b := fun i j => (c (f i j) (prior i j)).val
    let enc := fun i j => b i j * radix g t + (s (f i j) t).val
    have bounds (i j) : enc i j < (m-1)*radix g t := by
      have r := Nat.mul_le_mul_right (radix g t)
        (show b i j + 1 ≤ m-1 from (c _ (prior i j)).isLt)
      rw [Nat.succ_mul] at r
      unfold enc
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (s (f i j) t).isLt _) r
    have sp : RCC15.Tree.Space (n:=oddFan t) (fun _ => q) ((m-1)*radix g t) := by
      refine ⟨fun i j => ⟨enc i j,bounds i j⟩,?_⟩
      intro i l j u eq
      have E : enc i j = enc l u := congrArg Fin.val eq
      have lt (i j l u) (sm : b i j < b l u) : enc i j < enc l u := by
        have v := Nat.mul_le_mul_right (radix g t) (show b i j+1 ≤ b l u from sm)
        rw [Nat.succ_mul] at v
        unfold enc
        have := (s (f i j) t).isLt
        omega
      have same : b i j = b l u := by
        rcases Nat.lt_trichotomy (b i j) (b l u) with h|h|h
        · exact False.elim (Nat.ne_of_lt (lt i j l u h) E)
        · exact h
        · exact False.elim (Nat.ne_of_lt (lt l u i j h) E.symm)
      have base := hc _ _ (prior i j) (prior l u) (Fin.ext same)
      unfold enc at E
      rw [same] at E
      have nxt := (nextRecord e s t _ _).mpr ⟨base,Fin.ext (Nat.add_left_cancel E)⟩
      have sameI := safe t (by omega) _ _ nxt
      rw [lab,lab] at sameI
      subst l
      exact ⟨rfl,congrArg Fin.val ((Classical.choose_spec (p i)).2 j u nxt)⟩
    have low := (RCC15.Tree.spaceIff _ _).mp sp
    rw [copies,Nat.mul_comm (m-1)] at low
    have fit : RCC16.Fits g t (n+1) (m-1) :=
      ⟨q,low,(least _ _ _ _).mpr (Nat.le_refl _)⟩
    have bad : m ≤ m-1 := (least _ _ _ _).mp fit
    omega

theorem wireLower {a : W → Path} (rich : Full a) {g : Stream} {k h : Nat}
    (e : W → Fin k) (s : W → Sent g) (safe : Timely a e s h) :
    messages g h ≤ k := by
  have d := distinctRecords rich e s safe h 0 (by omega) blank
  apply packBound d
  refine ⟨fun x _ => e x,?_⟩
  exact fun _ _ _ _ eq => Prod.ext eq (funext fun i => Fin.elim0 i)
end RCC17

#print axioms RCC17.nextRecord
#print axioms RCC17.distinctRecords
#print axioms RCC17.wireLower
