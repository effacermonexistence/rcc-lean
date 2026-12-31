import Triplet
namespace Interlock
open Guard Separation Separation.Node Window

-- A downstream contact is the only modeled route from storage to the
-- protected endpoint. The input queue itself is completely untrusted and
-- can contain preexisting data. Debt already past that contact is different:
-- it is modeled by the plant, not by the post-cut grant relation.
def channel (pass bypass : Bits) : Net Node where
  inject _ v := v=host ∨ v=buffer
  link t u v :=
    (u=host ∧ v=buffer) ∨ (u=buffer ∧ v=buffer) ∨
    (u=buffer ∧ v=output ∧ pass t=true) ∨
    (u=host ∧ v=output ∧ bypass t=true)
  sink v := v=output

def before : Signal Node := fun _ v => v=host ∨ v=buffer

theorem boundary {p b : Bits} (off : ∀ t, p t=false) (closed : ∀ t, b t=false) :
    Cut (channel p b) before := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro t u v _ h
    change (u=host ∧ v=buffer) ∨ (u=buffer ∧ v=buffer) ∨
      (u=buffer ∧ v=output ∧ p t=true) ∨ (u=host ∧ v=output ∧ b t=true) at h
    rcases h with ⟨_,hv⟩|⟨_,hv⟩|⟨_,_,w⟩|⟨_,_,w⟩
    · exact Or.inr hv
    · exact Or.inr hv
    · simp [off t] at w
    · simp [closed t] at w
  intro t v h
  change v=output at h
  subst v;simp [before]

theorem contactIff (p b : Bits) :
    Isolated (channel p b) ↔ (∀ t, p t=false) ∧ (∀ t, b t=false) := by
  refine ⟨?_,fun h => (cutIff _).mpr ⟨before,boundary h.1 h.2⟩⟩
  intro h
  have z := (pathIff _).mp h
  constructor
  · intro t
    apply Bool.eq_false_iff.mpr
    intro ok
    have q : Path (channel p b) t buffer := .source (.inr rfl)
    exact z (t+1) output rfl (.relay q (.inr (.inr (.inl ⟨rfl,rfl,ok⟩))))
  intro t
  apply Bool.eq_false_iff.mpr
  intro ok
  have q : Path (channel p b) t host := .source (.inl rfl)
  exact z (t+1) output rfl (.relay q (.inr (.inr (.inr ⟨rfl,rfl,ok⟩))))

-- Redundant simultaneous contacts vs two contacts separated by storage.
theorem simultaneous (a b : Bits) (oneClosed : ∀ t, a t=false ∨ b t=false) :
    Isolated (channel (fun t => a t && b t) (fun _ => false)) := by
  apply (contactIff _ _).mpr
  refine ⟨?_,fun _ => rfl⟩
  intro t
  rcases oneClosed t with h | h <;> simp [h]

def effectivePass (i : Nat → Input) (c : Nat) (t : Nat) : Bool :=
  drive (run 5 (.active c) i t) (i t)

theorem sampledCut (i : Nat → Input) (c : Nat)
    (noReset : ∀ t, (i t).cold=false) (stop : permit (i 0)=false) :
    Isolated (channel (effectivePass i c) (fun _ => false)) :=
  (contactIff _ _).mpr ⟨stopped 5 c i noReset stop,fun _ => rfl⟩

-- The stop edge takes the device from active to retired; only the suffix
-- starting one sample later is counted toward the clean deadline.
def post (i : Nat → Input) (c : Nat) (t : Nat) : Bool := effectivePass i c (t+1)
def suffix (base : Nat → Input) (z : Feed) : Nat → Input
  | 0 => base 0
  | t+1 => Triplet.bus (fun k => base (k+1)) z t

theorem aligned (base : Nat → Input) (z : Feed) (c t : Nat)
    (init : (base 0).cold=false) (stop : permit (base 0)=false) :
    run 5 (.active c) (suffix base z) (t+1) =
    run 5 (.retired 0 false) (Triplet.bus (fun k => base (k+1)) z) t := by
  induction t with
  | zero => simp [run,suffix,step,init,stop]
  | succ t ih => rw [run,ih];rfl

def actualAck (base : Nat → Input) (c : Nat) : Policy := fun t z =>
  ack 5 (run 5 (.active c) (suffix base z) (t+1)) (suffix base z (t+1))

theorem actualPolicy (base : Nat → Input) (c : Nat)
    (init : (base 0).cold=false) (stop : permit (base 0)=false) :
    actualAck base c=Triplet.controller 5 (fun k => base (k+1)) := by
  funext t z
  unfold actualAck
  rw [aligned base z c t init stop]
  rfl

-- The bridge is required for the actual behavior, not merely for an ideal one.
theorem endpoint (base : Nat → Input) (c : Nat)
    (init : (base 0).cold=false) (stop : permit (base 0)=false)
    {x : Signal Node} {w : World}
    (h : Physical (channel (post (suffix base w.feed) c) (fun _ => false)) 3 4 1 1 mixed x w) :
    Causal 3 (actualAck base c) ∧
    NoGrant (channel (post (suffix base w.feed) c) (fun _ => false)) x ∧
    Meets (actualAck base c) 5 w := by
  have u : ∀ t, (suffix base w.feed t).cold=false := by
    intro t;cases t with
    | zero => exact init
    | succ t => rfl
  have a : ∀ t, post (suffix base w.feed) c t=false :=
    fun t => stopped 5 c _ u stop (t+1)
  rw [actualPolicy base c init stop]
  exact ⟨Triplet.pastOnly 5 _,Triplet.controlUnderCut (boundary a (fun _ => rfl)) _ h⟩

theorem bypassBreaks (p b : Bits) (h : ∃ t, b t=true) :
    ¬Isolated (channel p b) := by
  intro a;obtain ⟨t,k⟩ := h
  exact Bool.noConfusion (k.symm.trans (((contactIff p b).mp a).2 t))

-- A host-only observer sees exactly the same authorization bit even if
-- there is a second writer. Sound AND complete isolation detection fails.
theorem blindOutput :
    ¬∃ test : Bits → Bool, ∀ p b : Bits, test p=true ↔ Isolated (channel p b) := by
  rintro ⟨test,h⟩
  let z : Bits := fun _ => false
  have a := (h z z).mpr ((contactIff z z).mpr ⟨fun _ => rfl,fun _ => rfl⟩)
  exact bypassBreaks z (fun _ => true) ⟨0,rfl⟩ ((h z _).mp a)
end Interlock
