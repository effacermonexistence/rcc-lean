import Overlap
namespace Pause
open Terminal Slot
def older (r : Nat) : Slot → Slot
  | due k => due (k-r)
  | z => z

variable {I : Type}

def age (r : Nat) (s : State I) : State I :=
  ⟨s.stopped,fun i => older r (s.atId i)⟩

def enough (r : Nat) (s : State I) :=
  ∀ i d, s.atId i=due d → r≤d

variable [DecidableEq I]
theorem after (r : Nat) (s : State I) (w : List (Cmd I)) :
    legal s (List.replicate r .tick ++ w) ↔ enough r s ∧ legal (age r s) w := by
  induction r generalizing s with
  | zero =>
    have a : age 0 s=s := by
      unfold age
      have k : (fun i => older 0 (s.atId i))=s.atId := by
        funext i;cases s.atId i <;> rfl
      rw [k]
    simp [a,enough]
  | succ r ih =>
    have a : age r (step s .tick) = age (r+1) s := by
      unfold age
      congr 1
      funext i
      cases e : s.atId i <;> simp [step,older,down,e] <;> omega
    rw [List.replicate_succ,List.cons_append,legal,ih,a]
    constructor
    · rintro ⟨p,q,v⟩
      refine ⟨?_,v⟩
      intro i d h
      have t : d≠0 := by intro z;subst d;exact p i h
      have u := q i (d-1) (by simp [step,down,h])
      omega
    rintro ⟨h,v⟩
    refine ⟨?_,?_,v⟩
    · intro i e;have := h i 0 e;omega
    intro i d e
    cases k : s.atId i with
    | free | spent => simp [step,k,down] at e
    | due m =>
      have b := h i m k
      simp [step,k,down] at e;omega

-- No execution is possible during this pause except clock advancement.
-- Every pending margin must cover the full transfer duration.
def preserves (s t : State I) (r : Nat) :=
  ∀ w, legal t w → legal s (List.replicate r .tick ++ w)

theorem exact (pool : List I) (full : ∀ i, i∈pool)
    (s t : State I) (r : Nat) :
    preserves s t r ↔ enough r s ∧ carry (age r s) t := by
  constructor
  · intro p
    exact ⟨((after ..).mp (p [] trivial)).1,
      Futures.necessary pool full (fun w k => ((after r s w).mp (p w k)).2)⟩
  rintro ⟨bound,matchOK⟩ w k
  exact (after ..).mpr ⟨bound,sufficient matchOK w k⟩

theorem existsNext (r : Nat) (s : State I) :
    (∃ t, preserves s t r) ↔ enough r s := by
  constructor
  · rintro ⟨t,f⟩;exact ((after ..).mp (f [] trivial)).1
  intro h;exact ⟨age r s,fun w a => (after ..).mpr ⟨h,a⟩⟩

theorem chain {r q : Nat} {s t u : State I}
    (h : preserves s t r) (k : preserves t u q) : preserves s u (r+q) := by
  intro w p
  have append (a b : Nat) : List.replicate (a+b) (Cmd.tick : Cmd I) =
      List.replicate a .tick ++ List.replicate b .tick := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  rw [append,List.append_assoc]
  exact h _ (k _ p)

theorem noReset {r : Nat} {s t : State I} (pool : List I) (full : ∀ i, i∈pool)
    (ok : preserves s t r) (i : I) (d e : Nat)
    (a : s.atId i=due d) (b : t.atId i=due e) : r+e≤d := by
  have h := (exact pool full s t r).mp ok
  have v := h.1 i d a
  have w := h.2.2.2 i
  simp [age,older,a,b,matchSlot] at w;omega

-- An upper bound on pause duration is the worst case for safety.
theorem monotone (pool : List I) (full : ∀ i, i∈pool) (s t : State I)
    (r q : Nat) (le : q≤r) (h : preserves s t r) : preserves s t q := by
  have g := (exact pool full s t r).mp h
  apply (exact pool full s t q).mpr
  refine ⟨fun i d e => Nat.le_trans le (g.1 i d e),g.2.1,?_,?_⟩
  · intro i v
    have a := g.2.2.1 i v
    refine ⟨a.1,?_⟩
    have u := a.2
    cases k : s.atId i <;> simp [age,k,older] at u ⊢
  intro i
  have a := g.2.2.2 i
  cases e : s.atId i <;> cases z : t.atId i <;>
    simp [age,e,z,older,matchSlot] at a ⊢ <;> first | contradiction | omega
end Pause
