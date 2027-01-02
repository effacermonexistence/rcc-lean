import CommonM

-- A separate deterministic specialization. Binary side probes are harmless.
-- Either direct read consumes both direct ports and all remaining probes.
namespace Fuse
open SwitchLab

inductive Script where
  | endNow (a : Msg)
  | last (which : Bool) (k : Bool → Msg)
  | probe (i : Nat) (zero one : Script)

def pair (b : Bool) (p : Option Nat) : Msg :=
  (b,if p.isSome then !b else b)

def readEnd (b : Bool) (p : Option Nat) (which : Bool) : Bool :=
  if which then (pair b p).2 else b

def answer (b : Bool) (p : Option Nat) : Script → Msg
  | .endNow a => a
  | .last w k => k (readEnd b p w)
  | .probe i z o => if p=some i then answer b p o else answer b p z

def steps (p : Option Nat) : Script → Nat
  | .endNow _ => 0
  | .last _ _ => 1
  | .probe i z o => (if p=some i then steps p o else steps p z)+1

def legal (U : List Nat) : Script → Prop
  | .endNow _ => True
  | .last _ _ => True
  | .probe i z o => i ∈ U ∧ legal (U.erase i) z ∧ legal (U.erase i) o

def decisions (m a : Msg) :=
  a.1=m.1 ∧ ∀ u, fires m a u=(m.1 && !u)

theorem exactPair (m a : Msg) : decisions m a ↔ a=m := by
  unfold decisions
  rcases m with ⟨x,y⟩;rcases a with ⟨t,j⟩
  cases x <;> cases y <;> cases t <;> cases j <;> decide

def correct (U : List Nat) (q : Script) :=
  (∀ b, answer b none q=pair b none) ∧
  ∀ i ∈ U, ∀ b, answer b (some i) q=pair b (some i)

-- Even allowing repeated or out-of-stock side probes cannot help.
theorem lower (q : Script) (U : List Nat) (nd : U.Nodup) (h : correct U q) :
    U.length+1 ≤ steps none q := by
  induction q generalizing U with
  | endNow a =>
    have e := (h.1 true).symm.trans (h.1 false)
    contradiction
  | last w k =>
    cases U with
    | nil => exact Nat.le_refl _
    | cons i t =>
      have e := h.2 i (List.mem_cons_self ..)
      cases w
      · have bad := (h.1 false).symm.trans (e false);simp [pair] at bad
      · have bad := (h.1 false).symm.trans (e true);simp [pair] at bad
  | probe i z o ih _ =>
    have hp : correct (U.erase i) z := by
      refine ⟨fun b => h.1 b,?_⟩
      intro j g b
      have neq : j≠i := by
        intro e
        subst j
        exact (List.Nodup.not_mem_erase nd) g
      have a := h.2 j (List.mem_of_mem_erase g) b
      simpa [answer,neq] using a
    have t := ih _ (nd.erase _) hp
    rw [List.length_erase] at t
    change U.length+1 ≤ steps none z+1
    split at t <;> omega

def finish (flip : Bool) := Script.last false fun b => (b,if flip then !b else b)
def scan : List Nat → Script
  | [] => finish false
  | i::t => .probe i (scan t) (finish true)

theorem build (U : List Nat) (nd : U.Nodup) :
    correct U (scan U) ∧ legal U (scan U) ∧ ∀ p, steps p (scan U) ≤ U.length+1 := by
  induction U with
  | nil => simp [correct,legal,scan,answer,finish,readEnd,pair,steps]
  | cons i t ih =>
    obtain ⟨ne,g⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨a,c⟩,e,k⟩ := ih g
    refine ⟨⟨a,?_⟩,?_,?_⟩
    · intro j h b
      rcases List.mem_cons.mp h with rfl|v
      · simp [scan,answer,finish,readEnd,pair]
      have neq : j≠i := fun x => ne (x ▸ v)
      simpa [scan,answer,neq] using c j v b
    · simp [scan,legal,finish,e]
    intro p
    have := k p
    rw [scan,steps,List.length_cons]
    split
    · change 1+1 ≤ _;omega
    omega

def given (U : List Nat) (p : Option Nat) := p=none ∨ ∃ i ∈ U, p=some i

theorem exactDepth (n m : Nat) :
    (∃ q, legal (List.range n) q ∧ ∀ p, given (List.range n) p →
      steps p q ≤ m ∧ ∀ b, decisions (pair b p) (answer b p q)) ↔ n+1 ≤ m := by
  constructor
  · rintro ⟨q,_,h⟩
    have e := h none (.inl rfl)
    have u : correct (List.range n) q :=
      ⟨fun b => (exactPair ..).mp (e.2 b),fun i v b =>
        (exactPair ..).mp ((h _ (.inr ⟨i,v,rfl⟩)).2 b)⟩
    have c := lower q _ List.nodup_range u
    rw [List.length_range] at c
    exact Nat.le_trans c e.1
  intro v
  obtain ⟨⟨h,k⟩,e,t⟩ := build (List.range n) List.nodup_range
  refine ⟨_,e,?_⟩
  intro p c
  have a := t p
  rw [List.length_range] at a
  refine ⟨Nat.le_trans a v,?_⟩
  intro b
  apply (exactPair ..).mpr
  rcases c with rfl|⟨i,w,rfl⟩
  · exact h b
  exact k i w b

-- The two components are individually available for one unit each.
def single (which : Bool) := Script.last which fun r => (r,r)

theorem singleCost (U : List Nat) (p : Option Nat) (b : Bool) :
    legal U (single false) ∧ legal U (single true) ∧
    steps p (single false)=1 ∧ steps p (single true)=1 ∧
    (answer b p (single false)).1=b ∧ (answer b p (single true)).2=(pair b p).2 :=
  ⟨trivial,trivial,rfl,rfl,rfl,rfl⟩
end Fuse
