import Length
open DriftBits Coupled Rates Adaptive
theorem right0 : ¬identifies 0 0 1 := fun e => (by decide : ¬need 0 0 ≤ 1) ((thresholdIff ..).mp e)
theorem right1 : identifies 0 0 2 := (thresholdIff ..).mpr (by decide)
theorem right2 : ¬identifies 1 2 4 := fun e => (by decide : ¬need 1 2 ≤ 4) ((thresholdIff ..).mp e)
theorem right3 : identifies 1 2 5 := (thresholdIff ..).mpr (by decide)
theorem right4 : ¬protectedBy raw 1 0 6 4 := demo.1
theorem right5 : protectedBy (fix 2 2) 1 0 6 4 := demo.2.1
theorem right6 : ¬protectedBy (fix 1 2) 1 0 6 4 := demo.2.2.1
theorem right7 : ¬protectedBy (fix 2 3) 1 0 6 4 := demo.2.2.2
theorem right8 : ¬Feedback.full none 10 3 := ((Feedback.reversal 10 3 (by decide)).mpr (by decide)).2
theorem right9 : Feedback.full none 10 2 := (Feedback.sharedIff ..).mpr (by decide)
theorem right10 : ¬Core (ok tune stopTest 3) 15 := fun e => (by decide : ¬2^(3+1) ≤ 15) (lower _ _ e)
theorem right11 : Core (ok tune stopTest 3) 16 := (sharpDepth ..).mpr (by decide)
theorem right12 : Burst.can (JointRate.steady 1) := Burst.different.2.1
theorem right13 : ¬Burst.can Burst.alternating := Burst.different.2.2
theorem right14 : running 1 1 1 2 5 1 2 3 1 10 := (constantIff _ _ _ _ _ _ _ _ _ _ (by decide)).mpr (by decide)
theorem right15 : ¬running 1 1 1 2 5 1 2 4 1 10 := fun x => (by decide : ¬(2*4+1≤min 10 (bound 1 1 1 2 5 1))) ((constantIff _ _ _ _ _ _ _ _ _ _ (by decide)).mp x)
open Correlation
theorem right16 : Works Prod.fst (opposed 2) (bill 2) clock 4 0 := (gap 2 (by decide)).1
theorem right17 : ¬Works Prod.fst (aligned 2) (bill 2) clock 4 0 := (gap 2 (by decide)).2
theorem right18 : Works Prod.fst (aligned 2) (bill 2) clock 6 0 := (hard ..).mpr (by decide)
theorem right19 : ¬Works Prod.fst (aligned 2) (bill 2) clock 5 0 :=
  fun z => (by decide : ¬3*2 ≤ 5) ((hard ..).mp z)
theorem right20 : ¬Core (Dialogue.transfer Dialogue.channel Dialogue.library 3) 29 :=
  fun u => (by decide : ¬Dialogue.width 3≤29) (Dialogue.lowerBound 3 29 u)
theorem right21 : Core (Dialogue.transfer Dialogue.channel Dialogue.library 3) 30 :=
  Dialogue.universalUpper _ _ _
theorem right22 : ¬Dialogue.transfer Dialogue.channel Dialogue.library 3 (Dialogue.segment 3) := by
  rw [Dialogue.link,Dialogue.interval _ _ (fun _ h => ⟨h.1,h.2.1⟩)]
  exact fun _ p q _ => ⟨rfl,rfl,p,q⟩
theorem right23 : ¬(∀ (S : Type) (g : Dialogue.Link S) (P : Bool → Drain.Machine.Belief S),
    Core (Dialogue.fixed g P 3) 15) :=
  fun e => (by decide : ¬2^(3+1)≤15) ((Dialogue.fixedWidth 3 15).mp e)
theorem right24 : Core (Dialogue.fixed Dialogue.channel Dialogue.library 3) 16 :=
  Dialogue.fixedUpper _ _ _
theorem right25 : Dialogue.transfer Dialogue.channel Dialogue.library 3
    (fun u => Dialogue.segment 3 u ∧ u.s≠(7,true)) := by
  rw [Dialogue.link]
  apply Classical.byContradiction
  intro bad
  have q := (Dialogue.interval 3 _ (fun _ h => ⟨h.1.1,h.1.2.1⟩)).mp bad 7 (by decide) (by decide) true
  exact q.2 rfl
