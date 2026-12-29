import TransferProof

/- A restricted identity-dependent noise family: possible reports when the
   desired output is 0 are 000,100,010; when 1 they are 111,011,110.
   One identity may change in either world, but the sets eligible to do
   so differ. Distinct from an unrestricted budget of one per world. -/
namespace Asymmetry
abbrev Word := Bool × Bool × Bool
def r (i : Fin 3) : Word :=
  if i=0 then (false,false,false) else if i=1 then (true,false,false) else (false,true,false)
def s (i : Fin 3) : Word :=
  if i=0 then (true,true,true) else if i=1 then (false,true,true) else (true,true,false)
def read (i : Fin 3) (x : Word) := if i=0 then x.1 else if i=1 then x.2.1 else x.2.2
def query (x : Word) := read (if read 0 x then 1 else 2) x
theorem adaptive : (∀ i, query (r i)=false) ∧ (∀ i,query (s i)=true) := by decide
theorem fixedFails : ∀ i j, ∃ a b, read i (r a)=read i (s b) ∧ read j (r a)=read j (s b) := by
  have choose : ∀ i j : Fin 3,
      let a : Fin 3 := if i=1 ∨ j=1 then 2 else 1
      let b : Fin 3 := if (i=1 ∨ j=1) ∧ ¬(i=2 ∨ j=2) then 1 else 2
      read i (r a)=read i (s b) ∧ read j (r a)=read j (s b) := by decide
  exact fun i j => ⟨_,_,choose i j⟩
theorem noDecoder (i j : Fin 3) (f : Bool → Bool → Bool) :
    ¬((∀ a,f (read i (r a)) (read j (r a))=false) ∧
      ∀ b,f (read i (s b)) (read j (s b))=true) := by
  obtain ⟨a,b,u,v⟩ := fixedFails i j
  rintro ⟨l,q⟩
  have z := l a
  rw [u,v,q] at z
  contradiction
end Asymmetry

namespace WhileChanging
/- If verification improves as fast as arrivals, an unbounded workload input
   can be sustained. Conversely even a one-unit persistent deficit accumulates. -/
open Changing
theorem matched (a v : Nat → Nat) (q : Nat) (h : ∀ i,a i≤v i) (n : Nat) :
    queue a v q n ≤ q := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := h i
    rw [queue];omega
theorem deficit (a v : Nat → Nat) (q : Nat) (h : ∀ i,v i<a i) (n : Nat) :
    q+n ≤ queue a v q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := h i
    rw [queue];omega

-- Increasing capacity cannot compensate unbounded live work at shutdown
-- if the emergency channel is flat. Let the emergency service scale as well.
def fast (tracks : Bool) : Envelope where
  ttl _ := 1
  growth i := i+1
  predService i := if tracks then i else 0
  stalls _ := 0
  hazard _ := 1
  spent _ := 0
  fee _ := 0
  init := rfl
  law _ := rfl
  pos _ := Nat.zero_lt_succ _
def increase (i : Nat) := i+1
theorem tandem : (profile increase increase 0 (fast true)).ok 2 2 ∧
    ∀ D H, ¬(profile increase increase 0 (fast false)).ok D H := by
  have q (i) : queue increase increase 0 i=0 :=
    Nat.eq_zero_of_le_zero (matched _ _ _ (fun _ => Nat.le_refl _) i)
  constructor
  · intro i
    have j : Drain.rounds i (i+1) ≤ 1 := (Drain.roundsIff _ _ _).mpr (by simp)
    simp only [profile,needed,fast,q,if_true,Nat.zero_add,Nat.one_mul]
    constructor <;> omega
  · intro D H h
    have t := (h D).1
    simp [profile,needed,fast,q,Drain.rounds] at t
    omega
end WhileChanging
