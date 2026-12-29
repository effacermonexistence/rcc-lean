import Selector
namespace Challenge.Decode
open RCC14.Deadline (oddFan)
open RCC16 (Stream)
open RCC17 (Path blank)
open RCC18.Raw (Sent recordAt)
open RCC18.Time (inc)
open Challenge.Block (matchAt)
open Challenge.Selector

def changeAt (x : Path) (i : Nat) (v : Fin (oddFan i)) : Path :=
  fun j => if e : i=j then e ▸ v else x j
def cylinders : Nat → List Path
  | 0 => [blank]
  | i+1 => (cylinders i).flatMap (fun x => List.ofFn (changeAt x i))
theorem enumerate (m : Nat) (x : Path) :
    ∃ y, y ∈ cylinders m ∧ matchAt x y m := by
  induction m with
  | zero => exact ⟨blank,List.Mem.head _,fun _ l => by omega⟩
  | succ i ih =>
    obtain ⟨y,h,s⟩ := ih
    refine ⟨changeAt y i (x i),List.mem_flatMap.mpr
      ⟨y,h,List.mem_ofFn.mpr ⟨x i,rfl⟩⟩,?_⟩
    intro j l
    by_cases a : i=j
    · subst j;simp [changeAt]
    · simp [changeAt,a,s j (by omega)]
def limit (d k i) := cut d k (i+2)
def test (d : Stream) (k tag : Nat) (s : Sent (inc d)) (i : Nat) (y : Path) : Bool :=
  (incoming d k 0 y == tag) &&
    (List.range (i+1)).all (fun j => wire d k y j == s j)
def decode (d : Stream) (k tag : Nat) (s : Sent (inc d)) (i : Nat) : Fin (oddFan i) :=
  match (cylinders (limit d k i)).find? (test d k tag s i) with
  | some y => y i
  | none => blank i
variable {d : Stream} {k : Nat}
theorem finiteUse (v : Ready d k) (i : Nat) (x y : Path) (m : matchAt x y (limit d k i)) :
    incoming d k 0 x=incoming d k 0 y ∧ ∀ j, j≤i → wire d k x j=wire d k y j := by
  refine ⟨localPort v 0 (fun j l => m j (Nat.lt_of_lt_of_le l (order v 1 (i+2) (by omega)))),?_⟩
  intro j p
  have u (a b) : owner d k a b≤b := by
    induction b with
    | zero => exact Nat.le_refl _
    | succ b ih => rw [owner];split <;> omega
  apply modulus v
  intro a l
  exact m a (Nat.lt_of_lt_of_le l (order v _ (i+2) (by have := u j j;omega)))
theorem roundTrip (v : Ready d k) (x : Path) (i : Nat) :
    decode d k (incoming d k 0 x) (wire d k x) i = x i := by
  unfold decode
  split
  · rename_i y h
    have z := List.find?_some h
    simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at z
    have e : recordAt (initTag v) (wire d k) (i+1) y =
        recordAt (initTag v) (wire d k) (i+1) x :=
      Prod.ext (Fin.ext z.1) (funext fun j => z.2 _ j.isLt)
    exact exactK v (i+1) i (Nat.lt_succ_self _) _ _ e
  · rename_i h
    obtain ⟨y,p,e⟩ := enumerate (limit d k i) x
    obtain ⟨a,b⟩ := finiteUse v i x y e
    apply False.elim
    apply (List.find?_eq_none.mp h) y p
    simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
    exact ⟨a.symm,fun j l => (b j (by omega)).symm⟩

theorem exactReleased (md : RCC16.Mono d) (z : d 0=0)
    (h : RCC18.Raw.Delivery id (id : Path → Path) (inc d) 1 k (fun _ => True)) :
    ∀ x : Path, incoming d k 0 x<k ∧ decode d k (incoming d k 0 x) (wire d k x)=x := by
  intro x
  have u := fromReleased md z h
  exact ⟨(port u 0 x).1,funext (roundTrip u x)⟩
end Challenge.Decode

#print axioms Challenge.Decode.enumerate
#print axioms Challenge.Decode.finiteUse
#print axioms Challenge.Decode.roundTrip
#print axioms Challenge.Decode.exactReleased
