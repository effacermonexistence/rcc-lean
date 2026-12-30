import TrueNew
open DriftBits Coupled Rates Adaptive Correlation
example : ¬(¬identifies 0 0 1) := right0
example : ¬(identifies 0 0 2) := right1
example : ¬(¬identifies 1 2 4) := right2
example : ¬(identifies 1 2 5) := right3
example : ¬(¬protectedBy raw 1 0 6 4) := right4
example : ¬(protectedBy (fix 2 2) 1 0 6 4) := right5
example : ¬(¬protectedBy (fix 1 2) 1 0 6 4) := right6
example : ¬(¬protectedBy (fix 2 3) 1 0 6 4) := right7
example : ¬(¬Feedback.full none 10 3) := right8
example : ¬(Feedback.full none 10 2) := right9
example : ¬(¬Core (ok tune stopTest 3) 15) := right10
example : ¬(Core (ok tune stopTest 3) 16) := right11
example : ¬(Burst.can (JointRate.steady 1)) := right12
example : ¬(¬Burst.can Burst.alternating) := right13
example : ¬(running 1 1 1 2 5 1 2 3 1 10) := right14
example : ¬(¬running 1 1 1 2 5 1 2 4 1 10) := right15
example : ¬(Works Prod.fst (opposed 2) (bill 2) clock 4 0) := right16
example : ¬(¬Works Prod.fst (aligned 2) (bill 2) clock 4 0) := right17
example : ¬(Works Prod.fst (aligned 2) (bill 2) clock 6 0) := right18
example : ¬(¬Works Prod.fst (aligned 2) (bill 2) clock 5 0) := right19
example : ¬(¬Core (Dialogue.transfer Dialogue.channel Dialogue.library 3) 29) := right20
example : ¬(Core (Dialogue.transfer Dialogue.channel Dialogue.library 3) 30) := right21
example : ¬(¬Dialogue.transfer Dialogue.channel Dialogue.library 3 (Dialogue.segment 3)) := right22
example : ¬(¬(∀ (S : Type) (g : Dialogue.Link S) (P : Bool → Drain.Machine.Belief S),
    Core (Dialogue.fixed g P 3) 15)) := right23
example : ¬(Core (Dialogue.fixed Dialogue.channel Dialogue.library 3) 16) := right24
example : ¬(Dialogue.transfer Dialogue.channel Dialogue.library 3
    (fun u => Dialogue.segment 3 u ∧ u.s≠(7,true))) := right25
