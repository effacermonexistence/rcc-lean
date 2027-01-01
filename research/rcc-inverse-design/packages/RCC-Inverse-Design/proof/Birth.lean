import Circulation
namespace Arrow
open Cell

def start (n : Nat) (on refractory forward : Bool) : Ring :=
  fun i => if on && i==0 then fire
           else if refractory && i==(if forward then n-1 else 1) then cool else quiet

def radius (n i : Nat) := min i (n-i)
def front (n t i : Nat) :=
  if radius n i=t then fire else if radius n i+1=t then cool else quiet

theorem nearby {n i : Nat} (h : i<n) :
    radius n i ≤ radius n (prev n i)+1 ∧ radius n (prev n i)≤radius n i+1 ∧
    radius n i ≤ radius n (next n i)+1 ∧ radius n (next n i)≤radius n i+1 ∧
    (0<radius n i → radius n (prev n i)+1=radius n i ∨ radius n (next n i)+1=radius n i) := by
  unfold radius next prev
  split <;> split <;> omega

theorem frontAdvance {n i : Nat} (h : i<n) (t : Nat) :
    tick n (front n t) i=front n (t+1) i := by
  have p := nearby h
  have hot (j : Nat) : front n t j=fire ↔ radius n j=t := by
    unfold front
    split
    · simp_all
    split <;> simp_all
  unfold tick
  by_cases a : radius n i=t
  · rw [show front n t i=fire from (hot i).mpr a]
    simp [rule,front,a]
  by_cases b : radius n i+1=t
  · rw [show front n t i=cool by simp [front,a,b]]
    rw [show front n (t+1) i=quiet by unfold front;split <;> first | omega | (split <;> first | omega | rfl)]
    rfl
  rw [show front n t i=quiet by simp [front,a,b]]
  simp only [rule,hot]
  by_cases l : radius n i=t+1
  · have e : radius n (prev n i)=t ∨ radius n (next n i)=t := by omega
    rw [if_pos e];simp [front,l]
  have e : ¬(radius n (prev n i)=t ∨ radius n (next n i)=t) := by omega
  rw [if_neg e]
  simp [front,l,a]

theorem lone {n : Nat} (t i : Nat) (h : i<n) (f : Bool) :
    atTime n (start n true false f) t i=front n t i := by
  induction t generalizing i with
  | zero =>
    change start n true false f i=_
    have z : radius n i=0 ↔ i=0 := by unfold radius; omega
    simp [start,front,z]
  | succ t ih =>
    change tick n (atTime n _ t) i=_
    rw [←frontAdvance h t]
    unfold tick
    rw [ih _ h,ih _ (neighbors h).1,ih _ (neighbors h).2]

theorem fade {n : Nat} (f : Bool) {t : Nat} (late : n/2+2≤t)
    (i : Nat) (h : i<n) : atTime n (start n true false f) t i=quiet := by
  rw [lone t i h f]
  unfold front radius
  split <;> first | omega | (split <;> first | omega | rfl)

theorem noTrigger {n : Nat} (f cool : Bool) (t i : Nat) (h : i<n) :
    atTime n (start n false cool f) (t+1) i=quiet := by
  induction t generalizing i with
  | zero =>
    change tick n (start n false cool f) i=quiet
    have no (j) : start n false cool f j≠fire := by
      simp only [start,Bool.false_and,Bool.false_eq_true,if_false];split <;> split <;> decide
    have here := no i
    unfold tick
    cases e : start n false cool f i <;> simp [rule,no,e] at here ⊢
  | succ t ih =>
    change tick n (atTime n _ (t+1)) i=_
    unfold tick
    rw [ih _ h,ih _ (neighbors h).1,ih _ (neighbors h).2]
    rfl

theorem seed {n i : Nat} (g : 3≤n) (f : Bool) (h : i<n) :
    start n true true f i=wave n f 0 0 i := by
  have z : 0%n=0 := Nat.mod_eq_of_lt (by omega)
  have m : (n-i)%n = if i=0 then 0 else n-i := by
    split
    · subst i;simp
    exact Nat.mod_eq_of_lt (by omega)
  cases f
  · by_cases b : i=0
    · subst i;simp [start,wave,schedule,tone,z]
    simp [start,wave,schedule,tone,z,m,b,next,show 0≠n-i by omega]
    split <;> split <;> first | omega | rfl
  simp [start,wave,schedule,tone,z,Nat.mod_eq_of_lt h,next]
  have q : (0=if i+1<n then i+1 else 0) ↔ i=n-1 := by split <;> omega
  simp only [q,show (0=i)↔(i=0) from eq_comm]

theorem combined {n : Nat} (g : 3≤n) (f : Bool) (t i : Nat) (h : i<n) :
    atTime n (start n true true f) t i=wave n f 0 t i :=
  orbit g f 0 (fun _ k => seed g f k) t i h

theorem visits {n : Nat} (g : 3≤n) (f : Bool) (i : Nat) (h : i<n) (N : Nat) :
    ∃ t≥N, atTime n (start n true true f) t i=fire := by
  let a := schedule n f 0 i
  have k : a<n := by unfold a schedule;split <;> exact Nat.mod_lt _ (by omega)
  have b : N≤N*n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨a+N*n,by omega,?_⟩
  rw [combined g f _ _ h]
  change tone n a ((a+N*n)%n)=fire
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt k]
  simp [tone]

def persistent (n : Nat) (x : Ring) :=
  ∀ i, i<n → ∀ N, ∃ t≥N, atTime n x t i=fire

theorem interactionIff {n : Nat} (g : 3≤n) (a b f : Bool) :
    persistent n (start n a b f) ↔ a=true ∧ b=true := by
  constructor
  · intro p
    obtain ⟨t,l,e⟩ := p 0 (by omega) (n/2+2)
    cases a
    · cases t with
      | zero => omega
      | succ k => rw [noTrigger f b k _ (by omega)] at e;contradiction
    cases b
    · rw [fade f l _ (by omega)] at e;contradiction
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact visits g f
end Arrow
