import CapacityTest

/-!
Keep the SAME closed loop. A record of all decision-time readings recovers
the initial state and every completed disturbance, at every finite horizon.
One current reading alone does not. This tests the choice of state space
without switching to a different agent or to an unknown future.
-/
namespace RCC.Embedding.History
open RCC.Observer.Compression RCC.Embedding.Feedback

abbrev Paths (n : Nat) := Bits × (Fin n → Bool)

def run {n : Nat} (s : Paths n) : Nat → Bits
  | 0 => s.1
  | k+1 => if hk : k < n then step (run s k) (s.2 ⟨k,hk⟩) else run s k

def transcript {n : Nat} (s : Paths n) (i : Fin (n+1)) := total agent (run s i.val)

theorem recorded {n : Nat} (s t : Paths n) (eq : transcript s = transcript t)
    (i : Nat) (hi : i ≤ n) : run s i = run t i :=
  (back _).symm.trans ((congrArg (fun v => decode (assemble v))
    (congrFun eq ⟨i,Nat.lt_succ_of_le hi⟩)).trans (back _))

theorem stepInput (s : Bits) (a b : Bool) (e : step s a = step s b) : a = b := by
  have h : ((s.2 ^^ s.1) ^^ a) = ((s.2 ^^ s.1) ^^ b) := congrArg Prod.snd e
  exact Bool.xor_right_inj.mp h

theorem pathExact (n : Nat) : ¬ Residual (@transcript n) := by
  rintro ⟨s,t,same,ne⟩
  apply ne
  refine Prod.ext (recorded s t same 0 (Nat.zero_le _)) ?_
  funext i
  have lt := i.isLt
  have past := recorded s t same i.val (Nat.le_of_lt lt)
  have future := recorded s t same (i.val+1) lt
  simp only [run, dif_pos lt,past] at future
  exact stepInput (run t i.val) (s.2 i) (t.2 i) future

/-- Identical endpoint, distinct histories, even without a changed initial
state: distinct inputs can lead back to a common state after three steps. -/
theorem lastOnlyMisses :
    Residual (fun s : Paths 3 => total agent (run s 3)) := by
  let x : Paths 3 := ((false,false),fun _ => false)
  let y : Paths 3 := ((false,false),fun _ => true)
  refine ⟨x,y,rfl,?_⟩
  intro same
  exact Bool.false_ne_true (congrFun (congrArg Prod.snd same) 0)

/-- A single timestamp erases distinctions that the retained trajectory
still carries. A request for the current state is not a request for history. -/
theorem sameMachine :
    ¬ Residual (total agent) ∧
    Residual (fun s : Paths 3 => total agent (run s 3)) ∧
    (∀ n, ¬ Residual (@transcript n)) :=
  ⟨noResidual,lastOnlyMisses,pathExact⟩

end RCC.Embedding.History

#print axioms RCC.Embedding.History.recorded
#print axioms RCC.Embedding.History.stepInput
#print axioms RCC.Embedding.History.pathExact
#print axioms RCC.Embedding.History.lastOnlyMisses
#print axioms RCC.Embedding.History.sameMachine
