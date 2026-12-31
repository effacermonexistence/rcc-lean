import Terminal
namespace Futures
open Terminal Slot
variable {I : Type} [DecidableEq I]

theorem now {s t : State I} (f : refines s t) (c : Cmd I) (ok : valid t c) :
    valid s c := (f [c] ⟨ok,trivial⟩).1

theorem tail {s t : State I} (f : refines s t) (c : Cmd I) (ok : valid t c) :
    refines (step s c) (step t c) :=
  fun w u => (f (c::w) ⟨ok,u⟩).2

-- Clear every pending ticket of the successor except the target.
-- The same word must be accepted by its predecessor. The target in
-- either ledger is left untouched.
theorem isolate {s t : State I} (f : refines s t) (i : I) (pool : List I) :
    ∃ a b : State I, refines a b ∧ a.atId i=s.atId i ∧ b.atId i=t.atId i ∧
      ∀ j, j∈pool → j≠i → ¬debt (b.atId j) := by
  induction pool with
  | nil => exact ⟨s,t,f,rfl,rfl,by simp⟩
  | cons j xs ih =>
    obtain ⟨a,b,g,u,v,r⟩ := ih
    by_cases hit : j≠i ∧ debt (b.atId j)
    · have ne : i≠j := Ne.symm hit.1
      refine ⟨_,_,tail g (.emit j) hit.2,by simp [step,write,ne,u],
        by simp [step,write,ne,v],?_⟩
      intro k mem diff
      by_cases z : k=j
      · simp [step,write,z,debt]
      have m := r k ((List.mem_cons.mp mem).resolve_left z) diff
      simpa [step,write,z] using m
    refine ⟨a,b,g,u,v,?_⟩
    intro k mem diff
    rcases List.mem_cons.mp mem with rfl|e
    · exact fun d => hit ⟨diff,d⟩
    exact r _ e diff

theorem keepDebt {s t : State I} (f : refines s t) (i : I)
    (all : ∀ j, j≠i → ¬debt (t.atId j)) :
    debt (s.atId i) → debt (t.atId i) := by
  intro d
  apply Classical.byContradiction;intro none
  have quiet : valid (step t .veto) .quiet := by
    refine ⟨rfl,?_⟩
    intro j
    by_cases eq : j=i
    · subst j;exact none
    exact all j eq
  have bad := now (tail f .veto trivial) .quiet quiet
  exact bad.2 i d

theorem timing {s t : State I} (f : refines s t) (i : I)
    (all : ∀ j, j≠i → ¬debt (t.atId j))
    (a b : Nat) (u : s.atId i=due a) (v : t.atId i=due b) : b≤a := by
  induction b generalizing a s t with
  | zero => omega
  | succ b ih =>
    have tick : valid t .tick := by
      intro j k
      by_cases e : j=i
      · subst j;rw [v] at k;simp at k
      have d := all j e
      rw [k] at d;exact d trivial
    have early := now f .tick tick
    have pos : a≠0 := by intro z;subst a;exact early i u
    have quiet : ∀ j, j≠i → ¬debt ((step t .tick).atId j) := by
      intro j h
      have k := all j h
      cases e : t.atId j <;> simp_all only [debt,step,down,not_false_eq_true,not_true_eq_false]
    have x := ih (tail f .tick tick) quiet (a-1)
      (by simp [step,u,down]) (by simp [step,v,down])
    omega

theorem necessary (pool : List I) (full : ∀ i, i∈pool)
    {s t : State I} (f : refines s t) : carry s t := by
  refine ⟨(show s.stopped=t.stopped from now f (.status t.stopped) rfl).symm,
    fun i h => now f (.reserve i 0) h,?_⟩
  intro i
  obtain ⟨a,b,g,x,y,r⟩ := isolate f i pool
  have clear := fun j h => r j (full j) h
  have forward := keepDebt g i clear
  have back : debt (b.atId i) → debt (a.atId i) := now g (.emit i)
  rw [←x,←y]
  cases u : a.atId i <;> cases v : b.atId i <;>
    simp [u,v,debt,matchSlot] at forward back ⊢
  all_goals first | contradiction | exact timing g i clear _ _ u v

theorem exact (pool : List I) (full : ∀ i, i∈pool) (s t : State I) :
    refines s t ↔ carry s t :=
  ⟨necessary pool full,sufficient⟩

def canonical (s : State I) : State I :=
  ⟨s.stopped,fun i => match s.atId i with
    | due n => due n
    | free => if s.stopped then spent else free
    | spent => spent⟩

theorem same (s : State I) : equivalent s (canonical s) := by
  constructor <;> apply sufficient <;> refine ⟨rfl,?_,?_⟩
  all_goals intro i;cases k : s.atId i <;> cases e : s.stopped <;>
    simp [canonical,capable,k,e,matchSlot]

theorem quotient (pool : List I) (full : ∀ i, i∈pool) (s t : State I) :
    equivalent s t ↔ canonical s=canonical t := by
  constructor
  · rintro ⟨left,right⟩
    have a := necessary pool full left
    have b := necessary pool full right
    have k := a.1
    unfold canonical
    congr 1
    · exact k.symm
    funext i
    have p := a.2.2 i
    have q := b.2.2 i
    have u := a.2.1 i
    have v := b.2.1 i
    unfold capable at u v
    cases l : s.atId i <;> cases r : t.atId i <;> cases w : s.stopped <;>
      simp [k,l,r,w,matchSlot] at p q u v ⊢ <;> first | contradiction | omega
  intro h
  have j := same s
  rw [h] at j
  exact ⟨trans j.1 (same t).2,trans (same t).1 j.2⟩
end Futures
