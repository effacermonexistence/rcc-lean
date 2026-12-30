import VEnd
namespace RCC18.Causal
open RCC16 (Stream Mono)
open RCC17 (Path blank)
open RCC14.Deadline (oddFan)
open RCC18.Resource RCC18.Margin RCC18.Time

def Now (d : Stream) := ∃ K, ∃ (e : Path → Fin K) (s : Path → Raw.Sent (inc d)),
  (∀ t, Raw.Timely id e s t) ∧ ∀ t x y, (∀ i, i<t → x i=y i) →
    Raw.recordAt e s t x=Raw.recordAt e s t y

theorem noPreview (d : Stream) : Now d ↔ ∀ i, oddFan i ≤ 2^(inc d i) := by
  constructor
  · rintro ⟨_,e,s,safe,causal⟩ i
    let w := fun j : Fin (oddFan i) => (fun n => if h : i=n then h ▸ j else blank n : Path)
    refine RCC17.sizeBound (fun j => s (w j) i) ?_
    intro j k eq
    have p := causal i (w j) (w k) (fun r hr => by simp [w,show i≠r by omega])
    have a := safe (i+1) i (Nat.lt_succ_self _) _ _ ((Raw.nextRecord e s _ _ _).mpr ⟨p,eq⟩)
    simpa [w] using a
  · intro cap
    let s : Path → Raw.Sent (inc d) := fun x i => Fin.castLE (cap i) (x i)
    refine ⟨1,fun _ => 0,s,?_,?_⟩
    · intro n t _ x y eq
      have e := (Raw.nextRecord _ _ _ _ _).mp eq
      exact Fin.ext (show (s x t).val = (s y t).val from congrArg Fin.val e.2)
    · intro t x y h
      exact Prod.ext rfl (funext fun i => congrArg (Fin.castLE (cap i.val)) (h _ i.isLt))

def limited (N : Stream) :=
  Clock N ∧ ∃ d, Clock d ∧ Block.Bounded d ∧ ∀ t, d (N t) ≤ t

theorem strict (N : Stream) (h : limited N) : ¬ Sustains N 1 1 := by
  obtain ⟨_,d,dc,small,used⟩ := h
  obtain ⟨B,p,window⟩ := (Block.stateIff _ dc.2).mp small
  have bound (n : Nat) : (B+2)*n ≤ B*d n + (B+2)*B := by
    have a := EndToEnd.uniformGrowth window (n/B)
    have l := Nat.le_trans a (dc.2 _ _ (Nat.div_mul_le_self n B))
    have x := Nat.mul_le_mul_left B l
    have b : n ≤ n/B*B+B := by
      have := Nat.mod_lt n p
      have := Nat.mod_add_div n B
      rw [Nat.mul_comm (n/B)]
      omega
    have c := Nat.mul_le_mul_left (B+2) b
    rw [Nat.mul_add] at c
    have e : (B+2)*(n/B*B)=B*(n/B*B+2*(n/B)) := by
      rw [Nat.add_mul,Nat.mul_add];ac_rfl
    rw [e] at c;omega
  intro r
  have q := cut ((B+2)*B) B (B+2) r (fun t =>
    Nat.le_trans (bound (N t)) (Nat.add_le_add_right (Nat.mul_le_mul_left B (used t)) _))
  omega

def paced (b n : Nat) := n+2*(n/b)

theorem near (b : Nat) (pos : 0<b) :
    limited (beat b (b+2) 0) ∧ Sustains (beat b (b+2) 0) b (b+2) := by
  have mono : Mono (paced b) :=
    fun i j h => Nat.add_le_add h (Nat.mul_le_mul_left _ (divMono h))
  have u : Uniform (paced b) := by
    refine ⟨b,pos,fun i => ?_⟩
    unfold paced
    rw [Nat.add_div_right _ pos];omega
  refine ⟨⟨beatClock ..,paced b,⟨by simp [paced],mono⟩,
    (Block.stateIff _ mono).mpr u,?_⟩,beatRate _ _ _ (by omega)⟩
  intro t
  let n := beat b (b+2) 0 t
  have e : (b+2)*n ≤ b*t := by simpa [beat] using Nat.mul_div_le (b*t) (b+2)
  have h := Nat.mul_div_le n b
  apply Nat.le_of_mul_le_mul_left _ pos
  change b*(n+2*(n/b))≤_
  rw [Nat.mul_add,Nat.mul_left_comm b 2]
  rw [Nat.add_mul] at e
  omega
end RCC18.Causal

#print axioms RCC18.Causal.noPreview
#print axioms RCC18.Causal.strict
#print axioms RCC18.Causal.near
