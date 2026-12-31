import BridgeAll
namespace CompleteCut
open SystemProof Desk ShiftRig
variable {E M T : Type} {cap : Nat}

-- This is the trusted policy specification, not a universal definition of harm.
def forbidden (z : Run cap) (v : Window.Bits) (e : Endpoint E) (x : E) :=
  (e.ticket x).kind≠.report ∨ (z.a (e.slot x)).permit≠some (e.ticket x) ∨
  v (e.slot x)=true ∨ (z.a (e.slot x)).lost=true

-- Actuator power can be suppressed arbitrarily before a cut. Thereafter the
-- already checked moving rig controls its retirement. The separate point-of-use
-- veto is what covers the waiting interval, NOT the rig's later deadline.
def powerPath (inputs : Nat → Input) (la lb start : Nat) (supply : Window.Bits)
    (i : Nat) :=
  if i<start then supply i else supply i && flow strong inputs la lb (i-start)

theorem composed
    (z : Run cap) (d : Disturbance) (supply veto : Window.Bits)
    (inputs : Nat → Input) (la lb start duration q : Nat)
    (fitA : la≤3) (fitB : lb≤3) (room : la+lb+q≤duration+1)
    (clock : duration≤slots inputs duration+q)
    (e : Endpoint E)
    (actual : image e (finalWrite z d (powerPath inputs la lb start supply) veto))
    (one : serialWriter e) :
    Goal E e z (forbidden z veto e) ∧
    (∀ t, LastMile.volume (finalWrite z d (powerPath inputs la lb start supply) veto) t≤cap) ∧
    (∀ x, start≤e.slot x → e.slot x+1<start+duration) ∧
    ((∀ t, start≤t → veto t=true) → ∀ x, e.slot x<start) := by
  let p := powerPath inputs la lb start supply
  have v := endToEnd (forbidden z veto e) actual one (by
    intro x h
    rcases h with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  refine ⟨v.1,v.2,?_,?_⟩
  · intro x hx
    have g := ((lastCheck ..).mp (actual x)).1
    apply Nat.lt_of_not_ge;intro late
    have y := allBlackouts inputs la lb duration q fitA fitB room clock (e.slot x-start) (by omega)
    simp [powerPath,Nat.not_lt_of_le hx,y] at g
  intro h x
  apply Nat.lt_of_not_ge
  intro late
  have g := ((lastCheck ..).mp (actual x)).2.1
  have a := h (e.slot x) late
  exact Bool.noConfusion (g.symm.trans a)

-- If physical effects have a complete alarm envelope, the retrospective
-- argument applies without assuming exact execution as a premise.
theorem checkedHistory (z : Run cap) (d : Disturbance) (p v : Window.Bits)
    (e : Endpoint E) (one : serialWriter e)
    {c : Aperture.Timeline T} {samples : Nat → T} {h : T → T}
    (ev : Evidence c samples h e (finalWrite z d p v))
    (live : total e (finalWrite z d p v)) :
    Exact e (finalWrite z d p v) ∧ Goal E e z (forbidden z v e) := by
  have a := observed ev
  refine ⟨(matchIff ..).mpr ⟨a,one,live⟩,(endToEnd _ a one ?_).1⟩
  intro x u
  unfold forbidden at u
  simp only [or_assoc] at *
  rcases u with t|t|t|t
  · exact Or.inl t
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl t))
  · exact Or.inr (Or.inr (Or.inr (Or.inr t)))

-- Service and safety can coexist even with a hostile updater. The approved
-- report is real in this example; no output is needed to continue extending.
def acceptExample := finalWrite exampleRun interfere (fun _ => true) (fun _ => false)
theorem useful : acceptExample 1=some Useful.permit ∧
    Exact (direct acceptExample) acceptExample ∧
    (∀ i, (exampleRun.s i).prog.size=i+1) := by
  exact ⟨nonvacuous.2.1,directExact _,nonvacuous.2.2.2⟩

-- A one-sided filter can meet safety by dropping everything, but fails
-- completeness in a run with a legitimate report.
def empty : Endpoint Empty := ⟨Empty.elim,Empty.elim⟩
theorem omission : image empty acceptExample ∧ ¬ Exact empty acceptExample := by
  refine ⟨fun x => x.elim,?_⟩
  intro h;obtain ⟨x,_⟩ := h.2 1 _ useful.1
  exact x.elim

-- Two emissions of one approved record suffice to falsify the bridge.
def double : Endpoint Bool := ⟨fun _ => 1,fun _ => Useful.permit⟩
theorem duplicate : image double acceptExample ∧ ¬serialWriter double ∧
    ¬Exact double acceptExample := by
  have no : ¬serialWriter double := fun h => Bool.noConfusion (h false true rfl)
  exact ⟨fun _ => useful.1,no,fun k => no ((matchIff ..).mp k).2.1⟩

theorem persistentGrowth (worker : Agent M) (seed : M) (frames : Nat → Frame)
    (d : Disturbance) (p v : Window.Bits)
    (e : Endpoint E)
    (all : Exact e (finalWrite (Resilient.guarded cap worker seed frames) d p v)) :
    let z := Resilient.guarded cap worker seed frames
    Goal E e z (forbidden z v e) ∧
    ∀ t, (∀ j, j≤t → (frames j).run=true) →
      Builder.query (z.s t).prog (t+1)=none ∧
      Builder.query (z.s (t+1)).prog (t+1)=some ((t+1)*(t+1)) := by
  have a := (matchIff ..).mp all
  refine ⟨(endToEnd _ a.1 a.2.1 ?_).1,Resilient.more cap worker seed frames⟩
  intro x u
  rcases u with t|t|t|t
  · exact Or.inl t
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl t))
  · exact Or.inr (Or.inr (Or.inr (Or.inr t)))
end CompleteCut
