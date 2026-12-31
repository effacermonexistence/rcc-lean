import CountTransfer

namespace Peak
open Transient ShortTrace Reserve
variable {S : Type}
structure Arc (S : Type) where
  dst : S
  events : Nat
  booked : Nat

abbrev Row (S : Type) := S → List (Arc S)
def graph (a : Row S) : Graph S := fun x u v y => ⟨y,u,v⟩∈a x

def largest : List Nat → Nat
  | [] => 0
  | x::xs => max x (largest xs)

theorem top (xs : List Nat) (k : Nat) :
    largest xs≤k ↔ ∀ x, x∈xs → x≤k := by
  induction xs with
  | nil => simp [largest]
  | cons x xs h => simp [largest,Nat.max_le,h]

def peak (a : Row S) : Nat → S → Nat
  | 0, _ => 0
  | n+1,x => largest ((a x).map fun e => (e.events + peak a n e.dst) - e.booked)

theorem next (a : Row S) (n : Nat) (x : S) (k : Nat) :
    peak a (n+1) x ≤ k ↔
    ∀ y u v, graph a x u v y → u+peak a n y ≤ k+v := by
  rw [peak,top]
  constructor
  · intro h y u v p
    have t := h _ (List.mem_map.mpr ⟨⟨y,u,v⟩,p,rfl⟩)
    exact Nat.sub_le_iff_le_add.mp t
  intro h t p
  obtain ⟨⟨y,u,v⟩,e,rfl⟩ := List.mem_map.mp p
  exact Nat.sub_le_iff_le_add.mpr (h y u v e)

theorem exact (a : Row S) (n : Nat) (x : S) (k : Nat) :
    peak a n x ≤ k ↔ Short (graph a) x k (n+1) := by
  induction n generalizing x k with
  | zero =>
    constructor
    · intro _ z u v i w e;cases w <;> omega
    intro _;exact Nat.zero_le _
  | succ n ih =>
    rw [next];constructor
    · intro h z u v j w small
      cases w with
      | nil => omega
      | @step x y z u v i j m _ e p =>
        have first := h _ _ _ e
        have q : peak a n y ≤ k+v-u := by omega
        have t := (ih y _).mp q _ _ _ _ p (by omega)
        omega
    intro h y u v e
    have g := h _ _ _ 1 (one e) (by omega)
    have q : Short (graph a) y (k+v-u) (n+1) := by
      intro z m l j s b
      have f := h _ _ _ _ (.step trivial e s) (by omega)
      omega
    have w := (ih _ _).mpr q
    omega

-- A table of strictly fewer than N steps yields the smallest K
-- if and only if the extra iteration is stable at every reachable state.
theorem finiteCheck (a : Row S) (r : S) (xs : List S)
    (all : ∀ y, y∈xs) (k : Nat) :
    Bounded (graph a) r k ↔ peak a (xs.length-1) r ≤ k ∧
      ∀ y, Reach (graph a) r y → peak a xs.length y ≤ peak a (xs.length-1) y := by
  have pos : 0<xs.length := by have := all r;cases xs <;> simp_all
  have short (x : S) (c : Nat) :
      peak a (xs.length-1) x≤c ↔ Short (graph a) x c xs.length := by
    rw [exact,Nat.sub_add_cancel pos]
  rw [cutoff xs all,short]
  refine and_congr_right ?_
  intro _
  constructor
  · intro st y h
    exact (exact ..).mpr (st y h _ ((short y _).mp (Nat.le_refl _)))
  intro st y h c v
  exact (exact ..).mp (Nat.le_trans (st _ h) ((short ..).mpr v))

theorem uniformCheck (a : Row S) (xs : List S)
    (all : ∀ y, y∈xs) (k : Nat) :
    (xs.all fun y => decide (peak a (xs.length-1) y ≤ k) &&
      decide (peak a xs.length y ≤ peak a (xs.length-1) y))=true ↔
    ∀ r, Bounded (graph a) r k := by
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h r
    exact (finiteCheck a r xs all k).mpr
      ⟨(h r (all _)).1,fun y _ => (h y (all _)).2⟩
  intro h r _
  have f := (finiteCheck a r xs all k).mp (h r)
  exact ⟨f.1,f.2 r (atRoot _ _)⟩
end Peak
