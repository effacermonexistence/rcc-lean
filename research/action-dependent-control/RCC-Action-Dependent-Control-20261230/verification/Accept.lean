import Slope
theorem pass0 : JointSwitch.Alone (JointSwitch.early 2 2) (fun _ => 2) 0 := JointSwitch.strictExample.1
theorem pass1 : ¬JointSwitch.Shared (JointSwitch.late 2 2) (fun _ => 2) 0 := JointSwitch.strictExample.2
theorem pass2 : JointSwitch.Shared (JointSwitch.late 11 10) (fun _ => 2) 0 := (JointSwitch.arbitraryGap 8).2.2
theorem pass3 : JointCell.plan (JointCell.channel 0) (some 0) 2 1 3 := JointCell.separated.1 0
theorem pass4 : ¬JointCell.plan (JointCell.channel 1) (some 0) 2 1 3 := JointCell.separated.2.1 (some 0)
theorem pass5 : JointOrder.Mix JointOrder.two JointOrder.mid := JointOrder.strict.1
theorem pass6 : ¬JointOrder.Covers JointOrder.two JointOrder.mid := JointOrder.strict.2
theorem pass7 : JointUniversal.Order JointUniversal.oldZero JointUniversal.joined := JointUniversal.zeroException.1
theorem pass8 : JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 2 2) := JointBridge.repairWindow.2.1
theorem pass9 : ¬JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 1 2) := JointBridge.repairWindow.2.2.1
theorem pass10 : ¬JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 2 3) := JointBridge.repairWindow.2.2.2
theorem pass11 : ¬JointRate.Safe 1 0 10 1 (JointRate.steady 4) JointRate.ramp (JointRate.installed 4) := JointRate.endpoint_trap.2.1
theorem pass12 : JointRate.Safe 1 0 10 1 (JointRate.steady 5) JointRate.ramp (JointRate.installed 5) := JointRate.endpoint_trap.2.2
theorem pass13 : ∃ F, F 0=0 ∧ JointRate.Rising F ∧ JointSlope.Step 3 F ∧ JointSlope.Running 5 F 5 ∧ ¬JointSlope.Running 5 F 4 ∧ ¬JointSlope.Step 2 F := JointSlope.jumpWitness
