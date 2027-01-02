import Broker

namespace Pulse
open Desk Wire
def machine : Machine Code Inp Bool :=
  fun x i => ((raw x i).1.2.1,(raw x i).2)

def probes : List (List Inp) :=
  [[2,5],[0,6,2,5],[5,0,6,3,2,5],[6,4,3,6,2,5]]

def signature {T : Type} (f : Machine T Inp Bool) (c : T) :=
  probes.map (fun l => ((play f c l).1.getLast?).getD false)

theorem unique : ∀ x y : Code, signature machine x=signature machine y → x=y :=
  by decide +kernel

theorem sizes : probes.length=4 ∧ (probes.map List.length).sum=18 ∧
    probes.all (fun p => decide (p.length≤6))=true := by decide +kernel

theorem reaches : ∀ c, (play machine 0 (access c)).2=c := by decide +kernel

theorem concat {T : Type} (f : Machine T Inp Bool) (x : T) (l k : List Inp) :
    (play f x (l++k)).1=(play f x l).1 ++ (play f (play f x l).2 k).1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i t ih => simp only [List.cons_append,play,ih]

-- No version number, status, installation token or phase is observed.
-- The same externally granted inputs can be matched by a cooperative (or
-- scripted) proposer independently of every implementation state.
variable {T : Type} (f : Machine T Inp Bool) (s : T)
def delivers :=
  ∀ l, (play f s l).1=(play machine 0 l).1

def location (x : Code) := (play f s (access x)).2

theorem suffix (h : delivers f s) (x : Code) (l : List Inp) :
    (play f (location f s x) l).1=(play machine x l).1 := by
  have k := h (access x ++ l)
  rw [concat,concat,h (access x),reaches] at k
  exact List.append_cancel_left k

theorem inject (h : delivers f s) (x y : Code)
    (e : location f s x=location f s y) : x=y := by
  have a (c : Code) : signature f (location f s c)=signature machine c := by
    simp only [signature,suffix f s h]
  apply unique
  rw [←a x,←a y,e]

theorem holes (n k : Nat) (g : Fin n → Fin k)
    (h : ∀ x y, g x=g y → x=y) : n≤k := by
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => have := (g 0).isLt;omega
    | succ k =>
      have ne (i : Fin n) : (g i.succ).val≠(g 0).val := by
        intro e
        have b : i.val+1=0 := congrArg Fin.val (h _ _ (Fin.ext e))
        omega
      let c : Fin n → Fin k := fun i =>
        ⟨if (g i.succ).val < (g 0).val then (g i.succ).val else (g i.succ).val-1,
          by have := ne i; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih k c
      intro i j e
      have q := congrArg Fin.val e
      have := ne i
      have := ne j
      have l : (g i.succ).val=(g j.succ).val := by
        simp only [c] at q
        split at q <;> split at q <;> omega
      have d : i.val+1=j.val+1 := congrArg Fin.val (h _ _ (Fin.ext l))
      exact Fin.ext (Nat.succ.inj d)

theorem lower {k : Nat} (f : Machine (Fin k) Inp Bool) (s : Fin k)
    (h : delivers f s) : 12≤k :=
  holes 12 k (location f s) (inject f s h)

theorem sharp : (∃ f : Machine (Fin 12) Inp Bool, ∃ s, delivers f s) ∧
    ∀ k, (∃ f : Machine (Fin k) Inp Bool, ∃ s, delivers f s) → 12≤k := by
  refine ⟨⟨machine,0,fun _ => rfl⟩,?_⟩
  rintro k ⟨m,t,p⟩
  exact lower m t p

-- A monitor whose only objective is never to emit needs no such memory.
def inert : Machine Unit Inp Bool := fun _ _ => (false,())
theorem freezeFails : ¬delivers inert () := by
  intro h
  have := h [2,5]
  contradiction
end Pulse
