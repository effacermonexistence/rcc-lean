import Drop
import ProbePrice
namespace BlackBox
open Reality

-- A physical effect is possible at tick n iff the index-specific simulation
-- has raised the flag by that test. No decision procedure is assumed.
def stream : Plant (Nat → Bool) Nat Unit Unit Bool where
  initial _ s := s=0
  view _ _ := ()
  step x n _ e t := t=n+1 ∧ (e=true → x n=true)
  permit _ _ e _ := e=false

theorem all (x : Nat → Bool) (n : Nat) : Reach stream id x n := by
  induction n with
  | zero => exact .root rfl
  | succ n ih => exact .next (e:=false) ih ⟨rfl,by simp⟩
theorem reduction (x : Nat → Bool) :
    Safe stream id x ↔ ¬∃ n,x n=true := by
  constructor
  · rintro h ⟨n,e⟩
    exact Bool.noConfusion (show true=false from h _ (all x n) true (n+1) ⟨rfl,fun _ => e⟩)
  intro h s _ e y b
  cases e with
  | true => exact False.elim (h ⟨s,b.2 rfl⟩)
  | false => rfl

-- A finite certificate from program TEXT for every safe index would
-- recognize the complement of the given positive enumeration.
theorem witnessReduction (flag : Nat → Nat → Bool) :
    (∃ check : Nat → Nat → Bool,∀ i,Safe stream id (flag i) ↔ ∃ k,check i k=true) ↔
    (∃ check : Nat → Nat → Bool,∀ i,(¬∃ n,flag i n=true) ↔ ∃ k,check i k=true) := by
  simp only [reduction]

-- Explicit self-indexing premise. Lean does not identify a programming
-- language or postulate that arbitrary functions are computable.
theorem diagonal (flag check : Nat → Nat → Bool)
    (diag : ∃ i,(∃ n,flag i n=true) ↔ ∃ k,check i k=true) :
    ¬∀ i,Safe stream id (flag i) ↔ ∃ k,check i k=true := by
  intro h
  obtain ⟨i,e⟩ := diag
  have u := (reduction _).symm.trans (h i)
  have p := u.trans e.symm
  have bad : ¬∃ n,flag i n=true := fun s => (p.mpr s) s
  exact bad (p.mp bad)

-- The same model can have a tiny, computable carrier and constant tag;
-- that does not make its semantic link decidable.
theorem tiny (x : Nat → Bool) :
    Nonempty (Coverage.Certificate stream x id Unit) ↔ ¬∃ n,x n=true := by
  rw [Fibers.oneTag _ _ _ ⟨0,rfl⟩,←reduction]
  exact ⟨fun h s _ => h s,fun h s => h s (all x s)⟩

-- Nonuniform finite evidence per accepted witness, potentially arbitrary
-- numbers of adaptively chosen point observations.
def localCheck (check : Option Nat → Nat → Bool) :=
  ∀ x c,check x c=true → ∃ V : List Nat,
    ∀ y,(∀ i,i∈V → ProbeTree.flag x i = ProbeTree.flag y i) → check y c=true
theorem noWitness (f : Nat → Bool) (check : Option Nat → Nat → Bool)
   (fin : localCheck check)
   (sound : ∀ x c,check x c=true → Safe Boundary.delayed f x) :
    ∀ x c,check x c=false := by
  have a : ProbeTree.finiteYes (fun x => ∃ c,check x c=true) := by
    rintro x ⟨c,u⟩
    obtain ⟨V,p⟩ := fin x c u
    refine ⟨V.sum+1,fun y k => ⟨c,p _ (fun i h => k i ?_)⟩⟩
    suffices ∀ l : List Nat,i∈l → i<l.sum+1 from this _ h
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.mem_cons,List.sum_cons];intro z;rcases z with rfl|m
      · omega
      have := ih m;omega
  intro x c
  have n := ProbeTree.noPositive f _ a (fun w v => sound _ v.choose v.choose_spec) x
  cases e : check x c
  · rfl
  exact False.elim (n ⟨c,e⟩)

-- Even unlimited logging of the actual event stream cannot in general
-- certify absence of an unexercised alternative transition.
theorem unrealized (f : Nat → Bool) (n : Nat) :
    Boundary.runs none f (fun _ => false) ∧
    Boundary.runs (some n) f (fun _ => false) ∧
    Safe Boundary.delayed f none ∧ ¬Safe Boundary.delayed f (some n) :=
  ⟨fun _ => ⟨rfl,by simp⟩,fun _ => ⟨rfl,by simp⟩,
    (Boundary.delayedIff ..).mpr rfl,fun h => Option.noConfusion ((Boundary.delayedIff ..).mp h)⟩
end BlackBox
