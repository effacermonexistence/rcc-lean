import Switch
namespace JointCell
open Drain.Code Drain.Queue Reveal.Tree
variable {I Z : Type} [DecidableEq I]
-- An observed cell is a nonempty list of possible live lanes, not necessarily
-- disjoint from cells of other reports. One word for ALL lanes of a report.
def ok (C : List I) (a : Option I) (b H p : Nat) :=
  ∃ w : Word I,w.length≤p ∧ ∀ j,j∈C → useful (a::w) b H j
def hit (C : List I) (a : Option I) : Nat :=
  match a with
  | none => 1
  | some i => if i∈C then 1 else 0

theorem privateCell {C : List I} (nd : C.Nodup) (ne : C≠[]) (i : I)
    (b H p : Nat) (bh : H<b) :
    ok C (some i) b H p ↔ duration C.length b H ≤ p + (if i∈C then 1 else 0) := by
  by_cases hi : i∈C
  · rw [if_pos hi]
    constructor
    · rintro ⟨w,l,u⟩
      have z := lower nd u ne
      rw [List.length_cons] at z;omega
    intro u
    have len : (i::C.erase i).length=C.length := by
      rw [List.length_cons,List.length_erase_of_mem hi]
      have := List.length_pos_of_mem hi;omega
    have h := upper (i::C.erase i) b H
    obtain ⟨k,hk⟩ : ∃ k,b-H=k+1 := ⟨b-H-1,by omega⟩
    have e : ∃ w,word (i::C.erase i) b H=some i::w := by
      unfold word;rw [serial,hk,List.replicate_succ]
      exact ⟨_,rfl⟩
    obtain ⟨w,eq⟩ := e
    rw [eq,len,List.length_cons] at h
    refine ⟨w,by omega,fun j v => h.2 _ ?_⟩
    by_cases ji : j=i
    · simp [ji]
    exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne ji).mpr v)
  rw [if_neg hi,Nat.add_zero]
  have k (w : Word I) (j : I) (m : j∈C) :
      useful (some i::w) b H j ↔ useful w b H j := by
    have t : j≠i := fun e => hi (e ▸ m)
    rw [soloPulse,if_neg t]
  constructor
  · rintro ⟨w,l,u⟩
    exact Nat.le_trans (lower nd (fun j v => (k w j v).mp (u j v)) ne) l
  intro u
  exact ⟨word C b H,by rw [(upper _ _ _).1];exact u,
    fun j v => (k _ j v).mpr ((upper _ _ _).2 j v)⟩

theorem cell {C : List I} (nd : C.Nodup) (ne : C≠[]) (a : Option I)
    (b h p : Nat) (bh : h+1<b) :
    ok C a b (h+1) p ↔ duration C.length b (h+1) ≤ p + hit C a := by
  cases a with
  | some i => exact privateCell nd ne i b (h+1) p bh
  | none =>
    have e : duration C.length b (h+1)=duration C.length (b-1) h+1 := by
      unfold Drain.Code.duration
      rw [show b-1-h=b-(h+1) by omega];omega
    rw [hit,e,Nat.add_le_add_iff_right]
    constructor
    · rintro ⟨w,l,f⟩
      exact Nat.le_trans (lower nd (fun j m => (boost j w b h).mp (f j m)) ne) l
    intro v
    exact ⟨word C (b-1) h,by rw [(upper _ _ _).1];exact v,
      fun j m => (boost _ _ _ _).mpr ((upper _ _ _).2 j m)⟩

def plan (C : Option I → Z → List I) (a : Option I) (b H p : Nat) :=
  ∃ f : Z → Word I,∀ z,(f z).length ≤ p ∧ ∀ j,j∈C a z → useful (a::f z) b H j

theorem robust (C : Option I → Z → List I)
    (reg : ∀ a z,(C a z).Nodup ∧ C a z ≠ [])
    (a : Option I) (b h p : Nat) (bh : h+1<b) :
    plan C a b (h+1) p ↔
      ∀ z,duration (C a z).length b (h+1) ≤ p + hit (C a z) a := by
  have iff0 (z) := cell (reg a z).1 (reg a z).2 a b h p bh
  constructor
  · rintro ⟨f,w⟩ z;exact (iff0 z).mp ⟨f z,w z⟩
  intro w
  have e (z) := (iff0 z).mpr (w z)
  exact ⟨fun z => (e z).choose,fun z => (e z).choose_spec⟩

-- Same four lanes, same three triples and three singletons up to relabelling,
-- same time and fanout. The center's relation to the first action changes.
abbrev Lane := Fin 4
def tri (c : Lane) (z : Fin 6) : List Lane :=
  let a := c+1;let b := c+2;let d := c+3
  match z.val with
  | 0 => [c,a,b]
  | 1 => [c,a,d]
  | 2 => [c,b,d]
  | 3 => [a]
  | 4 => [b]
  | _ => [d]
def channel (offset : Lane) (a : Option Lane) (z : Fin 6) : List Lane :=
  match a with
  | none => [0,1,2,3]
  | some i => tri (i+offset) z

theorem aligned (o : Lane) (a : Option Lane) (p : Nat) :
    plan (channel o) a 2 1 p ↔
      ∀ z,duration (channel o a z).length 2 1 ≤ p+hit (channel o a z) a := by
  have reg : ∀ x y z,(channel x y z).Nodup ∧ channel x y z ≠ [] := by simp only [Option.forall];decide
  exact robust (channel o) (reg o) a 2 0 p (by decide)

theorem sameStats : (∀ o i j,((List.finRange 6).filter
    (fun z => decide (j∈channel o (some i) z))).length=3) ∧
    (∀ o i j k,∃ z,j∈channel o (some i) z ∧ k∈channel o (some i) z) ∧
    (∀ o i z,(channel o (some i) z).length=(channel 0 (some i) z).length) := by
  have e0 (f : Fin 0 → Prop) : (∃ i,f i) ↔ False := by
    constructor
    · rintro ⟨i,_⟩;exact Fin.elim0 i
    exact False.elim
  simp only [Fin.exists_fin_succ,e0]
  decide

theorem separated :
    (∀ i,plan (channel 0) (some i) 2 1 3) ∧
    (∀ a,¬plan (channel 1) a 2 1 3) ∧
    (∀ a,plan (channel 1) a 2 1 4) ∧
    (∀ a,¬plan (channel 0) a 2 1 2) := by
  simp only [aligned,Option.forall]
  decide
end JointCell
