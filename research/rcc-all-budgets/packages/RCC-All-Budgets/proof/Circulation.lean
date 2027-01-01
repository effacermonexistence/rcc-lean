import Cosmos

/- Unforced, synchronous three-state Greenberg-Hastings dynamics.
   The time variable in the wave below is a proof coordinate, not
   an input to the update. Only the sites 0,...,n-1 belong to the ring. -/
namespace Arrow
inductive Cell where
  | quiet
  | fire
  | cool
  deriving DecidableEq, Repr
open Cell
abbrev Ring := Nat → Cell
def prev (n i : Nat) := if i=0 then n-1 else i-1
def next (n i : Nat) := if i+1<n then i+1 else 0
def rule (l x r : Cell) : Cell :=
  match x with
  | .fire => .cool
  | .cool => .quiet
  | .quiet => if l=fire ∨ r=fire then fire else quiet
def tick (n : Nat) (x : Ring) : Ring :=
  fun i => rule (x (prev n i)) (x i) (x (next n i))
def atTime (n : Nat) (x : Ring) := AtlasCosmos.run (tick n) x

theorem symmetric (l x r : Cell) : rule l x r=rule r x l := by
  cases x <;> simp [rule,or_comm]

theorem neighbors {n i : Nat} (h : i<n) : prev n i<n ∧ next n i<n := by
  unfold prev next;split <;> split <;> omega

theorem inv {n i : Nat} (h : i<n) :
    next n (prev n i)=i ∧ prev n (next n i)=i := by
  constructor
  · by_cases j : i=0
    · subst i; simp [prev,next,show ¬n-1+1<n by omega]
    simp [prev,next,j,show i-1+1=i by omega,h]
  by_cases q : i+1<n
  · simp [prev,next,q]
  simp [prev,next,q];omega

theorem different {n i : Nat} (h : i<n) (g : 3≤n) :
    next n i ≠ i ∧ prev n i ≠ i ∧ next n i ≠ prev n i := by
  unfold next prev;split <;> split <;> omega

theorem stepMod {n i : Nat} (h : i<n) : (i+1)%n=next n i := by
  unfold next
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [show i+1=n by omega,Nat.mod_self]

theorem successor {n : Nat} (hn : 0<n) (t : Nat) :
    (t+1)%n=next n (t%n) := by
  rw [←stepMod (Nat.mod_lt t hn),Nat.mod_add_mod]

def tone (n i t : Nat) : Cell :=
  if t=i then fire else if t=next n i then cool else quiet

theorem advance {n i t : Nat} (hn : 3≤n) (hi : i<n) (ht : t<n) :
    rule (tone n (prev n i) t) (tone n i t) (tone n (next n i) t)
       = tone n i (next n t) := by
  have e : next n t=i ↔ t=prev n i := by
    constructor
    · intro k; exact (inv ht).2.symm.trans (congrArg (prev n) k)
    intro k; rw [k,(inv hi).1]
  have f : next n t=next n i ↔ t=i := by
    constructor
    · intro h;exact (inv ht).2.symm.trans ((congrArg (prev n) h).trans (inv hi).2)
    exact congrArg _
  have a := different hi hn
  have fires (j) : tone n j t=fire ↔ t=j := by
    by_cases k : t=j
    · simp [tone,k]
    by_cases s : t=next n j <;> simp [tone,k,s]
  have r : tone n i (next n t) =
      if t=prev n i then fire else if t=i then cool else quiet := by
    simp only [tone,e,f]
  rw [r]
  by_cases u : t=i
  · have v : t≠prev n i := by rw [u];exact Ne.symm a.2.1
    rw [if_neg v,if_pos u,show tone n i t=fire by simp [tone,u]];rfl
  by_cases v : t=next n i
  · rw [if_neg (show t≠prev n i by rw [v];exact a.2.2),if_neg u,
         show tone n i t=cool by simp [tone,u,v,a.1]]
    rfl
  rw [if_neg u,show tone n i t=quiet by simp [tone,u,v]]
  simp [rule,fires,v]

def schedule (n : Nat) (forward : Bool) (a i : Nat) :=
  if forward then (a+i)%n else (a+(n-i))%n
def wave (n : Nat) (f : Bool) (a t : Nat) : Ring :=
  fun i => tone n (schedule n f a i) (t%n)

theorem ordered {n i : Nat} (hi : i<n) (a : Nat) :
    schedule n true a (next n i)=next n (schedule n true a i) ∧
    schedule n false a i=next n (schedule n false a (next n i)) := by
  have p : 0<n := by omega
  simp only [schedule,if_true,Bool.false_eq_true,if_false,←successor p]
  unfold next
  split
  · constructor
    · rw [Nat.add_assoc]
    rw [show a+(n-(i+1))+1=a+(n-i) by omega]
  have q : i+1=n := by omega
  rw [show a+i+1=a+n by omega,show a+(n-i)=a+1 by omega,Nat.sub_zero,Nat.add_zero,
    Nat.add_mod_right,show a+n+1=a+1+n by omega,Nat.add_mod_right]
  exact ⟨rfl,rfl⟩

theorem moves {n : Nat} (g : 3≤n) (f : Bool) (a t i : Nat) (hi : i<n) :
    tick n (wave n f a t) i=wave n f a (t+1) i := by
  have p : 0<n := by omega
  have valid (j) : schedule n f a j<n := by unfold schedule;split <;> exact Nat.mod_lt _ p
  have left := ordered (neighbors hi).1 a
  rw [(inv hi).1] at left
  have right := ordered hi a
  have e := advance g (valid i) (Nat.mod_lt t p)
  unfold tick wave
  rw [successor p]
  cases f with
  | true =>
    have v : schedule n true a (prev n i)=prev n (schedule n true a i) := by
      rw [left.1,(inv (valid (prev n i))).2]
    rw [v,right.1];exact e
  | false =>
    have v : schedule n false a (next n i)=prev n (schedule n false a i) := by
      rw [right.2,(inv (valid (next n i))).2]
    rw [symmetric,v,left.2];exact e

theorem orbit {n : Nat} (g : 3≤n) {x : Ring} (f : Bool) (a : Nat)
    (init : ∀ i, i<n → x i=wave n f a 0 i) (t i : Nat) (hi : i<n) :
    atTime n x t i=wave n f a t i := by
  induction t generalizing i with
  | zero => exact init _ hi
  | succ t ih =>
    change tick n (atTime n x t) i=_
    rw [←moves g f a t i hi]
    unfold tick
    rw [ih _ hi,ih _ (neighbors hi).1,ih _ (neighbors hi).2]

theorem repeats {n : Nat} (g : 3≤n) (f : Bool) (a t i : Nat) (h : i<n) :
    atTime n (wave n f a 0) (t+n) i = atTime n (wave n f a 0) t i := by
  rw [orbit g f a (fun _ _ => rfl) _ _ h,orbit g f a (fun _ _ => rfl) _ _ h]
  simp [wave,Nat.add_mod_right]
end Arrow
