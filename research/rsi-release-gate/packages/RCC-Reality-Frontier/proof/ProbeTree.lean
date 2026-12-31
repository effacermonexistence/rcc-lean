import QueryBound
import Boundary
namespace ProbeTree
open Poll Assurance BoundedPoll
variable {W Q : Type}
def calm (_ : Unit) (_ : Q) := false
variable (hit : W → Q → Bool)
def charge (d : Bool) : Nat := if d then 1 else 0
def hits (w : W) : List Q → Nat
 | [] => 0
 | i::l => charge (hit w i) + hits w l
def covers (b : W → Nat) (l : List Q) := ∀ w,b w < hits hit w l
-- a is the safe-world false-positive budget. b w is total adversarial
-- mismatch budget in unsafe world w. Costs count individual replies.
def separates {n : Nat} (a : Nat) (b : W → Nat) (t : Tree Q n) :=
  ∀ w z,errors calm t () z≤a → b w<errors hit t w z
def exact {n : Nat} (a : Nat) (b : W → Nat) (t : Tree Q n) :=
  ∃ accept : Word n → Bool,
    (∀ z,errors calm t () z≤a → accept z=true) ∧
    ∀ w z,errors hit t w z≤b w → accept z=false

theorem criterion {n : Nat} (a b) (t : Tree Q n) :
    exact hit a b t ↔ separates hit a b t := by
  constructor
  · rintro ⟨d,s,u⟩ w z h
    exact Nat.lt_of_not_ge (fun e => Bool.noConfusion ((s _ h).symm.trans (u _ _ e)))
  intro h
  refine ⟨fun z => decide (errors calm t () z≤a),fun _ k => decide_eq_true k,?_⟩
  intro w z e
  exact decide_eq_false (fun k => Nat.not_lt_of_ge e (h w z k))

-- The zero branch, truncated so that at most a further replies remain.
def trunk {n : Nat} (t : Tree Q n) (a : Nat) : List Q :=
  match t with
  | .leaf => []
  | @Tree.ask _ k i c => if k<a then [] else i::trunk (c false) a

theorem length {n : Nat} (t : Tree Q n) (a) :
    (trunk t a).length=n-a := by
  induction t with
  | leaf => simp [trunk]
  | ask _ _ ih => rw [trunk];split <;> simp only [List.length_nil,List.length_cons,ih] <;> omega

theorem imitate {n : Nat} (t : Tree Q n) (a : Nat) (w : W) :
    ∃ z,errors calm t () z≤a ∧ errors hit t w z≤hits hit w (trunk t a) := by
  induction t with
  | leaf => exact ⟨fun _ => false,Nat.zero_le _,Nat.zero_le _⟩
  | @ask n i c ih =>
    rw [trunk]
    by_cases e : n<a
    · rw [if_pos e,hits]
      obtain ⟨l,p,r⟩ := ih (hit w i)
      have k : trunk (c (hit w i)) a=[] :=
        List.eq_nil_of_length_eq_zero (by rw [length];omega)
      rw [k,hits] at r
      have ub (m) (s : Tree Q m) (z : Word m) : errors calm s () z≤m := by
        induction s with
        | leaf => exact Nat.zero_le _
        | ask _ _ h =>
          have := h (z 0) (tail z)
          rw [errors];split <;> omega
      have x := ub _ (c (hit w i)) l
      refine ⟨head (hit w i) l,?_⟩
      have v : tail (head (hit w i) l)=l := by funext j;simp [tail,head]
      rw [errors,errors,v,show head (hit w i) l 0=hit w i from rfl,if_pos rfl]
      split <;> omega
    rw [if_neg e,hits]
    obtain ⟨l,p,r⟩ := ih false
    refine ⟨head false l,?_⟩
    have v : tail (head false l)=l := by funext j;simp [tail,head]
    rw [errors,errors,v,show head false l 0=false from rfl]
    cases b : hit w i <;> simp [charge,calm] <;> omega

theorem necessary [Nonempty W] {n : Nat} {a b} {t : Tree Q n} (h : separates hit a b t) :
    ∃ l,covers hit b l ∧ l.length+a≤n := by
  have k : covers hit b (trunk t a) := by
    intro w
    obtain ⟨z,p,r⟩ := imitate hit t a w
    exact Nat.lt_of_lt_of_le (h w z p) r
  refine ⟨_,k,?_⟩
  have q : 0<(trunk t a).length := by
    obtain ⟨w⟩ := ‹Nonempty W›
    have := k w
    cases e : trunk t a with
    | nil => rw [e,hits] at this;omega
    | cons => simp
  rw [length] at q ⊢;omega

-- Repeat a question until a negative reply discharges it. The deployed
-- answer is unsafe once more than a positive replies have appeared.
def askAgain (idle : Q) : (n : Nat) → List Q → Tree Q n
 | 0,_ => .leaf
 | k+1,[] => .ask idle (fun _ => askAgain idle k [])
 | k+1,i::l => .ask i (fun z => askAgain idle k (if z then i::l else l))

theorem spent (idle : Q) (n : Nat) (l : List Q) (z : Word n)
    (paid : l.length+errors calm (askAgain idle n l) () z≤n) (w : W) :
    hits hit w l ≤ errors hit (askAgain idle n l) w z := by
  induction n generalizing l with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (by omega : l.length=0)
    rw [e];exact Nat.zero_le _
  | succ n ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons i l =>
      rw [List.length_cons,askAgain,errors] at paid
      rw [askAgain,errors,hits]
      cases e : z 0
      · rw [e] at paid
        simp only [calm,if_pos rfl,Bool.false_eq_true,if_false] at paid ⊢
        have q := ih l (tail z) (by omega)
        cases b : hit w i <;> simp [charge] <;> omega
      rw [e] at paid
      simp [calm] at paid ⊢
      have q := ih (i::l) (tail z) (by simp only [List.length_cons];omega)
      rw [hits] at q;split <;> omega

theorem adaptive [Nonempty W] [Nonempty Q] (a : Nat) (b : W → Nat) (n : Nat) :
    (∃ t : Tree Q n,exact hit a b t) ↔ ∃ l,covers hit b l ∧ l.length+a≤n := by
  constructor
  · rintro ⟨t,h⟩;exact necessary hit ((criterion ..).mp h)
  rintro ⟨l,g,k⟩
  obtain ⟨i⟩ := ‹Nonempty Q›
  refine ⟨askAgain i n l,(criterion ..).mpr ?_⟩
  intro w z t
  exact Nat.lt_of_lt_of_le (g w) (spent hit i n l z (by omega) w)
end ProbeTree
