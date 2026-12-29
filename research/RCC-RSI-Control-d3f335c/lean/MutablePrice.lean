import Mutable
namespace Mutable
open Trust
variable {C : Type} (d : Layout C) (price : C → Nat)

-- Match the original warranty model rather than assigning cost by definition
-- to a successful behavior. Bad worlds are concrete version obligations.
abbrev Demand := Option (Nat × Bool)
def hit (c : C) (j : Nat) (b : Bool) :=
  if b then d.blocks c j else d.sees c j
def warranties : Trust.Model Demand C Unit where
  holds c w := match w with
    | none => True
    | some (i,b) => ¬hit d c i b
  price := price
  success _ w := match w with
    | none => True
    | some (i,b) => b=true ∧ ¬d.leak i
  feasible := ⟨none,fun _ => trivial⟩
theorem robust (L : List C) :
   (warranties d price).robust L () ↔ (pub d L).possible target 1 0 := by
  rw [exact]
  constructor
  · intro h i
    constructor
    · apply Classical.byContradiction
      intro no
      have v := h (some (i,false)) (fun c k p => no ⟨c,k,p⟩)
      exact Bool.noConfusion v.1
    · intro u
      apply Classical.byContradiction
      intro no
      have v := h (some (i,true)) (fun c k p => no ⟨c,k,p⟩)
      exact v.2 u
  · intro h w
    rcases w with _|⟨i,b⟩
    · exact fun _ => trivial
    intro k
    cases b
    · obtain ⟨j,l,t⟩ := (h i).1
      exact False.elim (k j l t)
    · refine ⟨rfl,fun v => ?_⟩
      obtain ⟨j,l,t⟩ := (h i).2 v
      exact k j l t

theorem budget (b : Nat) :
    (warranties d price).budget b ↔
      (system d).affordable 1 0 (fun L => (L.map price).sum) b := by
  constructor
  · rintro ⟨L,⟨⟩,p,r⟩
    exact ⟨L,total d L,p,(robust d price L).mp r⟩
  · rintro ⟨L,v,p,u⟩
    exact ⟨L,(),p,(robust d price L).mpr u⟩

theorem unitPrice (b : Nat) :
    (system d).affordable 1 0 List.length b ↔ ∃ L, L.length ≤ b ∧ covered d L :=
  ⟨fun ⟨L,_,j,h⟩ => ⟨L,j,necessary d L h⟩,
   fun ⟨L,j,h⟩ => ⟨L,total d L,j,sufficient d L h⟩⟩

-- With a fixed upgrade-independent observation path, audits restricted to
-- any finite set of generations can miss the first newly enabled rearm.
def growing : Layout Nat := ⟨fun _ => True,fun _ _ => True,fun j i => i<j⟩
def partialCover (N : Nat) (L : List Nat) :=
  ∀ i,i<N → (∃ j ∈ L,growing.sees j i) ∧ (growing.leak i → ∃ j ∈ L,growing.blocks j i)
theorem lateGap :
    (∀ n,∃ L : List Nat,L.length=1 ∧ partialCover n L) ∧
    (∀ b, ¬(system growing).affordable 1 0 List.length b) := by
  constructor
  · exact fun n => ⟨[n],rfl,fun _ v => ⟨⟨n,by simp,trivial⟩,fun _ => ⟨n,by simp,v⟩⟩⟩
  · intro b a
    obtain ⟨l,_,w⟩ := (unitPrice growing b).mp a
    obtain ⟨j,k,h⟩ := (w l.sum).2 trivial
    have le (L : List Nat) (q : j∈L) : j≤L.sum := by
      induction L with
      | nil => cases q
      | cons x xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp q with rfl|p
        · omega
        · have := ih p;omega
    exact Nat.not_lt_of_le (le l k) h

-- Only modifications currently live in each version count. Neither
-- component alone covers all versions but a finite rotating coalition can.
def swap : Layout Bool :=
  ⟨fun _ => True,fun j i => j=decide (i%2=0),fun j i => j=decide (i%2=0)⟩
def bundled : Layout Bool := ⟨fun _ => True,fun _ _ => True,fun _ _ => True⟩
theorem alternating (b : Nat) :
    (system swap).affordable 1 0 List.length b ↔ 2≤b := by
  rw [unitPrice]
  constructor
  · rintro ⟨l,p,s⟩
    obtain ⟨i,t,a⟩ := (s 0).1
    obtain ⟨j,u,k⟩ := (s 1).1
    have diff : i ≠ j := by simp [swap] at a k;rw [a,k];decide
    have mem := (List.mem_erase_of_ne (l:=l) diff).mpr t
    have z := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem u] at z
    omega
  · intro a
    refine ⟨[true,false],a,fun i => ?_⟩
    let j := decide (i%2=0)
    have t : j ∈ [true,false] := by cases j <;> simp
    exact ⟨⟨j,t,rfl⟩,fun _ => ⟨j,t,rfl⟩⟩

theorem paysOnce :
    (system bundled).affordable 1 0 List.length 1 ∧
    ¬(system bundled).affordable 1 0 List.length 0 := by
  rw [unitPrice,unitPrice]
  constructor
  · exact ⟨[true],Nat.le_refl _,fun _ =>
      ⟨⟨true,by simp,trivial⟩,fun _ => ⟨true,by simp,trivial⟩⟩⟩
  · rintro ⟨l,p,w⟩
    obtain ⟨i,q,_⟩ := (w 0).1
    exact Nat.not_lt_of_le p (List.length_pos_of_mem q)
end Mutable
