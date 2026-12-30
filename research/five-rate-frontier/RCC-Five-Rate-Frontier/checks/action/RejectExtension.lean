import Accept
example : ¬(JointSwitch.Alone (JointSwitch.early 2 2) (fun _ => 2) 0) := pass0
example : ¬(¬JointSwitch.Shared (JointSwitch.late 2 2) (fun _ => 2) 0) := pass1
example : ¬(JointSwitch.Shared (JointSwitch.late 11 10) (fun _ => 2) 0) := pass2
example : ¬(JointCell.plan (JointCell.channel 0) (some 0) 2 1 3) := pass3
example : ¬(¬JointCell.plan (JointCell.channel 1) (some 0) 2 1 3) := pass4
example : ¬(JointOrder.Mix JointOrder.two JointOrder.mid) := pass5
example : ¬(¬JointOrder.Covers JointOrder.two JointOrder.mid) := pass6
example : ¬(JointUniversal.Order JointUniversal.oldZero JointUniversal.joined) := pass7
example : ¬(JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 2 2)) := pass8
example : ¬(¬JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 1 2)) := pass9
example : ¬(¬JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 2 3)) := pass10
example : ¬(¬JointRate.Safe 1 0 10 1 (JointRate.steady 4) JointRate.ramp (JointRate.installed 4)) := pass11
example : ¬(JointRate.Safe 1 0 10 1 (JointRate.steady 5) JointRate.ramp (JointRate.installed 5)) := pass12
example : ¬(∃ F, F 0=0 ∧ JointRate.Rising F ∧ JointSlope.Step 3 F ∧ JointSlope.Running 5 F 5 ∧ ¬JointSlope.Running 5 F 4 ∧ ¬JointSlope.Step 2 F) := pass13
