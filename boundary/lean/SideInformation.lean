import IncomingWave

/-!
One unchanged medium, fixed observer and fixed observation time T.
The signals are present already at tick zero. Even adding an arbitrary
advance message with k possible joint values cannot resolve k+1 independent
alternatives. The proof uses the old counting lemma, not a bit-length guess.
-/
namespace RCC.Sync.Side
open RCC.Sync RCC.Sync.Physical RCC.Sync.Line

/-- One pulse at distance T+1+i. The choices are mutually exclusive.
Statistical independence of sites or of the message is not assumed. -/
def location (T : Nat) {n : Nat} (i : Fin n) : Int := (T : Int) + 1 + i.val

def spot (T n : Nat) (i : Fin n) (x : Int) : Cell :=
  (decide (x = location T i),false)

theorem distinct (T n : Nat) (i j : Fin n) (eq : spot T n i = spot T n j) : i = j := by
  have e := congrArg Prod.fst (congrFun eq (location T i))
  have same : location T i = location T j := by
    simpa [spot] using e.symm
  unfold location at same
  apply Fin.ext
  omega

theorem unseen (T n : Nat) (i j : Fin n) :
    BallEq lattice (spot T n i) (spot T n j) 0 T := by
  intro x visible
  simp [lattice,distance] at visible
  have hi : x ≠ location T i := by unfold location; omega
  have hj : x ≠ location T j := by unfold location; omega
  simp [spot,hi,hj]

/-- The deadline and the number of positions are arbitrary.
The side label may depend on the entire world. It need not be causal. -/
theorem exactSideLimit (T n k : Nat) :
    (∃ side : Fin n → Fin k,
      Syncs (fun i => (cone lattice 0 T (spot T n i),side i))
        (fun i => atTick lattice (spot T n i) T)) ↔ n ≤ k :=
  sideThreshold lattice 0 T n k (spot T n) (distinct T n) (unseen T n) reversible

/-- Even an arbitrarily informative *finite* side alphabet cannot close
the present-world gap on the full line. The bad pair can depend on it. -/
theorem noFiniteSide (T k : Nat) (side : Field → Fin k) :
    ¬ Syncs (fun f => (cone lattice 0 T f, side f)) (fun f => atTick lattice f T) := by
  rintro ⟨d,ok⟩
  apply Nat.not_succ_le_self k
  apply (exactSideLimit T (k+1) k).mp
  exact ⟨fun i => side (spot T (k+1) i),d,fun i => ok _⟩

/-- Connect to the original unmodified R, with the heterogeneous
readings bundled into one tuple. The stronger contemporaneous witness
also follows directly, not by replacing the target with old data. -/
theorem simultaneous (T k : Nat) (side : Field → Fin k) :
    let obs := fun f => (cone lattice 0 T f,side f)
    RCC.Audit.Hidden obs (fun f => atTick lattice f T) ∧
    RCC.Observer.Compression.Residual obs ∧
    ¬ RCC.Observer.Compression.GloballyExact obs := by
  have bad := (failureIff _ _).mp (noFiniteSide T k side)
  obtain ⟨f,g,e,d⟩ := bad
  have diff : f ≠ g := fun eq => d (congrArg (fun h => atTick lattice h T) eq)
  exact ⟨⟨f,g,e,d⟩,⟨f,g,e,diff⟩,
    (RCC.Observer.Compression.oneIffImpossible _).mp ⟨f,g,e,diff⟩⟩

end RCC.Sync.Side

#print axioms RCC.Sync.Side.distinct
#print axioms RCC.Sync.Side.unseen
#print axioms RCC.Sync.Side.exactSideLimit
#print axioms RCC.Sync.Side.noFiniteSide
#print axioms RCC.Sync.Side.simultaneous
