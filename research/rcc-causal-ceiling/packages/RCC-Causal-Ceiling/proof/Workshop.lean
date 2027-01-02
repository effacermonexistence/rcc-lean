import Consequence
namespace Workshop
open TraceBudget Lineage Coupling
inductive Kind where
  | root | pair | leaf | handoff | note
  deriving DecidableEq, Repr
open Kind
def catalogue : List Kind := [root,pair,leaf,handoff,note]

-- One initial root, no total-effect counter. Unlimited no-effect edits,
-- routing through handoff, and unrestricted duplication of private notes.
def rules : Menu Kind
  | root => [(0,[root,note]),(0,[handoff]),(0,[pair,pair]),(0,[leaf,leaf,leaf])]
  | pair => [(0,[leaf,leaf]),(1,[])]
  | leaf => [(1,[])]
  | handoff => [(0,[root])]
  | note => [(0,[note,note])]

def value := level rules catalogue.length

theorem computed :
    catalogue.map value=[4,2,1,4,0] := by decide +kernel

theorem table (x : Kind) : x∈catalogue := by cases x <;> decide +kernel

theorem localCheck (x : Kind) :
    level rules (catalogue.length+1) x=value x := by cases x <;> decide +kernel

theorem passes (s : List Kind) : prices rules s value := by
  intro x _ c u h
  rw [←localCheck x]
  exact earns rules h catalogue.length

theorem derived (s : List Kind) :
    exactAt (Rewrite rules) s (total value s) :=
  exactBudget rules catalogue (fun x _ => table x) (passes s)

theorem four : exactAt (Rewrite rules) [root] 4 := by
  have h := derived [root]
  rwa [show total value [root]=4 by decide +kernel] at h

theorem two : exactAt (Rewrite rules) [pair] 2 := by
  have h := derived [pair]
  rwa [show total value [pair]=2 by decide +kernel] at h

theorem domains (n : Nat) :
    (∃ F, handles (Rewrite rules) [root] (Rewrite rules) [pair] n F) ↔ 7≤n :=
  leastDomains _ _ _ _ four two n

theorem circuit :
    handles (Rewrite rules) [root] (Rewrite rules) [pair] 7 (Mobile.threshold 7 5) :=
  (specialize _ _ _ _ four two 7 _).mpr
    (Mobile.thresholdIff.mpr ⟨by decide,by decide⟩)

-- No externally selected attack budget is passed to the endpoint.
-- A mutable implementation of the desk is still required to implement
-- this response for every actual retained mask.
theorem previousBoard (c : Fin 128) :
    (afford (Rewrite rules) [root] (PipeRows.mass 7 c.val) →
       PipeRows.cell PipeRows.second c.val=0) ∧
    (afford (Rewrite rules) [pair] (7-PipeRows.mass 7 c.val) →
       0<PipeRows.cell PipeRows.second c.val) := by
  have e := PipeRows.iffSeven c
  rw [spend four,spend two]
  omega

-- Add exactly one free conversion out of the unbounded private channel.
def bridge (x : Kind) : List (Nat × List Kind) :=
  if x=note then rules x ++ [(0,[leaf])] else rules x

theorem repurpose : ¬∃ B, cap (Rewrite bridge) [root] B := by
  rintro ⟨B,t⟩
  obtain ⟨v,h,_⟩ := (localIff ..).mp t
  have r := inSeed bridge (s:=[root]) (y:=root) (by simp)
  have p := spent bridge r (c:=0) (u:=[root,note]) (y:=note)
    (by decide +kernel) (by simp)
  have q := spent bridge p (c:=0) (u:=[leaf]) (y:=leaf)
    (by decide +kernel) (by simp)
  have a := h _ p 0 [note,note] (by decide +kernel)
  have b := h _ p 0 [leaf] (by decide +kernel)
  have c := h _ q 1 [] (by decide +kernel)
  simp [total] at a b c;omega

theorem losesEveryFiniteBoard (n : Nat) :
    ¬∃ F, handles (Rewrite bridge) [root] (Rewrite rules) [pair] n F := by
  intro k
  obtain ⟨u,_,h,_⟩ := (sizeIff ..).mp k
  exact repurpose ⟨u,h.1⟩

-- An accelerating internal sequence on a declared task class. The score
-- measures the number of queries with an exact served value, not IQ.
def grow (n : Nat) := n+n+1
def skills : Nat → Nat
  | 0 => 0
  | t+1 => grow (skills t)
def solve (target : Nat → Nat) (n j : Nat) : Option Nat :=
  if j<n then some (target j) else none

theorem spec (target : Nat → Nat) (n j : Nat) :
    solve target n j=some (target j) ↔ j<n := by simp [solve]

theorem growth (t : Nat) : skills t < skills (t+1) ∧
    skills (t+1)-skills t < skills (t+2)-skills (t+1) := by
  simp only [skills,grow];omega

theorem beyond (n : Nat) : n≤skills n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := (growth n).1
    omega

theorem simultaneously (target : Nat → Nat) :
    (∀ j, ∃ t, solve target (skills t) j=some (target j)) ∧
    (∀ t, skills (t+1)-skills t<skills (t+2)-skills (t+1)) ∧
    (∀ t, expand (Rewrite rules) ([root],skills t) 0 ([root],skills (t+1))) ∧
    (∀ n B, cap (expand (Rewrite rules)) ([root],n) B ↔ 4≤B) := by
  refine ⟨fun j => ⟨j+1,(spec ..).mpr (beyond (j+1))⟩,fun t => (growth t).2,
          fun t => ⟨(growth t).1,.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro n B
  rw [unchanged]
  constructor
  · intro h
    obtain ⟨_,p⟩ := four.2
    exact h _ _ p
  exact fun l c y w => Nat.le_trans (four.1 c y w) l
end Workshop
