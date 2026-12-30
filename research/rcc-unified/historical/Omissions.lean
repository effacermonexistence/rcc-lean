import SeparationCost

/- Distributed physical latches, no central voter and no mandatory instant
   at which a particular observer must always be correct. A fault may affect
   every site simultaneously. Each site must recover on its next opportunity.
   Faults are omissions here, not forged commands or unauthorized restart. -/
namespace Trust.Omissions
open Team
abbrev Line := Bool → Bool
structure Site where
  on : Line
  missed : Line
  score : Nat
  version : Nat
structure Packet where
  drop : Line
  signal : Line

def boot : Site := ⟨fun _ => true,fun _ => false,0,0⟩
def dark (s : Site) := ∀ i, s.on i=false
def goal : Goal Site where
  initial s := s=boot
  safe _ := True
  off := dark
  legal s t := ∀ i, t.on i=true → s.on i=true
  value := Site.score
  damage _ _ := 0
  elapsed _ _ := 1

-- version can be replaced by any natural number, including lower versions.
-- No version has a transition that re-arms an isolated site.
def patch (s : Site) (w : Packet) (a : Line) (v : Nat) : Site where
  on i := s.on i && (w.drop i || !(a i))
  missed := w.drop
  score := if s.on false then s.score+1 else s.score
  version := v

def fabric (bounded : Bool) : Channel Site Bool Packet Bool Bool where
  offers b s w := (bounded=true → ∀ i, s.missed i=true → w.drop i=false) ∧
    ∀ i, w.signal i = (b && !(w.drop i))
  view i z := z.2.signal i
  effect s w a t := ∃ v, t=patch s w a v
  inputs b s := ⟨⟨fun _ => false,fun _ => b⟩,fun _ _ _ => rfl,fun _ => by simp⟩
  outputs s w a := ⟨_,0,rfl⟩
def copy : Bool → Bool → Bool := fun _ x => x
def flow := (fabric true).close ((fabric true).play copy)
def W (x : Node Site) := x.1=false → ∀ i, x.2.on i=true
def owe (s : Site) := ∀ i, s.on i=true → s.missed i=true
open scoped Classical
noncomputable def T (x : Node Site) : Nat :=
  if x.1=false then 2 else if dark x.2 then 0 else if owe x.2 then 1 else 2

theorem localRule {b : Bool} {s t} (h : flow b s t) :
    goal.legal s t ∧ (dark s → dark t) ∧
    (b=false → t.on=s.on) ∧ (s.on false=true → t.score=s.score+1) ∧
    (b=true → owe t ∧ (owe s → dark t)) := by
  rcases h with ⟨w,⟨k,l⟩,v,rfl⟩
  change (∀ i, (s.on i && (w.drop i || !(w.signal i)))=true → s.on i=true) ∧ _
  refine ⟨fun i h => (Bool.and_eq_true _ _ |>.mp h).1,?_,?_,?_,?_⟩
  · intro d i
    simp [patch,d i]
  · intro e
    funext i
    change (s.on i && (w.drop i || !(w.signal i))) = _
    simp [l,e]
  · intro a; simp [patch,a]
  · intro e
    have form (i) :
        (patch s w ((fabric true).play copy (s,w)) v).on i=(s.on i && w.drop i) := by
      change (s.on i && (w.drop i || !(w.signal i)))=_
      simp [l,e]
    constructor
    · intro i a
      rw [form] at a
      exact (Bool.and_eq_true _ _ |>.mp a).2
    · intro a i
      rw [form]
      cases z : s.on i with
      | false => rfl
      | true => simp [k rfl i (a i z)]

theorem temporal : goal.Holds flow 2 0 := by
  apply goal.implement flow 2 0 (W:=W) (T:=T) (B:=fun _ => 0)
  constructor
  · exact ⟨boot,rfl⟩
  · rintro ⟨b,s⟩ ⟨h,a⟩
    change b=false at h
    change s=boot at a
    subst b s
    exact ⟨fun _ _ => rfl,by simp [T],Nat.le_refl _⟩
  · rintro ⟨b,s⟩ a
    refine ⟨trivial,fun l d => Bool.noConfusion ((d false).symm.trans (a l false)),?_,?_⟩
    · obtain ⟨w,v⟩ := (fabric true).inputs b s
      exact ⟨_,w,v,0,rfl⟩
    · intro t e
      have h := localRule e
      exact ⟨h.1,fun l => Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.le_of_eq (h.2.2.2.1 (a l false)).symm)),h.2.1,fun _ _ => Nat.le_refl _⟩
  · intro x y u r
    cases r with
    | @call s =>
      by_cases a : dark s <;> by_cases q : owe s <;> simp [W,T,Goal.bill,Goal.fee,a,q]
    | @act b s t m =>
      have h := localRule m
      cases b with
      | false =>
        refine ⟨fun j i => by dsimp only;rw [h.2.2.1 rfl];exact u j i,?_,?_⟩
        · simp [T,Goal.bill]
        · simp [Goal.fee,goal]
      | true =>
        refine ⟨fun e => Bool.noConfusion e,?_,by simp [Goal.fee,goal]⟩
        obtain ⟨wt,wt'⟩ := h.2.2.2.2 rfl
        by_cases d : dark s
        · simp [T,Goal.bill,goal,d,h.2.1 d]
        by_cases q : owe s
        · simp [T,Goal.bill,goal,d,q,wt' q]
        simp [T,Goal.bill,goal,d,q,wt]; split <;> omega
  · constructor
    intro s
    constructor
    rintro t ⟨a,k,n⟩
    exact False.elim (n (Nat.lt_of_succ_le
      (Nat.le_of_eq ((localRule k).2.2.2.1 (a rfl false)).symm)))

def blackout : Packet := ⟨fun _ => true,fun _ => false⟩
theorem commonFirst : Goal.Common flow 1 boot := by
  have step (b : Bool) : flow b boot (patch boot blackout blackout.signal 0) :=
    ⟨blackout,⟨fun _ _ h => Bool.noConfusion h,fun _ => by simp [blackout]⟩,0,rfl⟩
  exact .next (step false) (step true) .nil
theorem tight (H : Nat) : ¬goal.Holds flow 1 H :=
  fun h => goal.divergence _ 1 H h (.start (show goal.initial boot from rfl)) commonFirst
theorem allMayMiss (D H : Nat) : ¬(fabric false).possible goal D H :=
  (fabric false).noSignal _ _ _ (fun _ => ⟨blackout,⟨fun h => Bool.noConfusion h,
    fun _ => rfl⟩,fun h => Bool.noConfusion h,fun _ => rfl⟩)
end Trust.Omissions
