import Grid
open Nine
example : Nine.RCC.blind (Sweep.test 3) 3 = Sweep.test 3 3 (Nine.RCC.past 3 (Nine.RCC.blind (Sweep.test 3))) := by decide +kernel
example : Nine.DLCA.orbit Nine.DLCA.abrupt (2,0) 5 = Nine.DLCA.orbit Nine.DLCA.mild (2,0) 5 := by decide +kernel
example : 0 < AtlasMotion.raw 2 2 1 0 2 := by decide +kernel
example : UCEQ.E 1 3 1 4 = UCEQ.E 1 3 1 2 := by decide +kernel
example : UCEQ.paired 2 2 0 0 5 = 0 := by decide +kernel
example : UCEQ.outer 1 2 2 3 > UCEQ.middle 1 2 2 1 3 * 9 := by decide +kernel
example : AtlasMotion.lifted 9 3 3 3 ≠ 0 := by decide +kernel
example : AtlasMotion.trend 3 < AtlasMotion.trend 4 := by decide +kernel
example : Nine.OUFT.flip (some true) = some true := by decide +kernel
example : AtlasCosmos.run (Nine.TDR.tick 5) 0 5 = 0 := by decide +kernel
example : AtlasCosmos.run (Nine.TDR.tick 5) 0 6 ≠ 0 := by decide +kernel
example : Nine.ISEI.rhythm 2 3 = Nine.ISEI.rhythm 3 3 := by decide +kernel
example : AtlasMind.ISEI.visible (AtlasMind.ISEI.replay Nine.ISEI.step (true,false) [true]) = AtlasMind.ISEI.visible (AtlasMind.ISEI.replay Nine.ISEI.step (false,false) [true]) := by decide +kernel
example : Bridge.needed 5 1 0=8 := by decide +kernel
example : Bridge.needed 5 0 0=10 := by decide +kernel
example : Sep.wrong (Sep.pulse 5) Action.record 9 ≠ 0 := by decide +kernel
example : Sep.wrong Sep.flat Action.record 9 = 0 := by decide +kernel
example : Regime.price (Regime.demo 5 1 true) (Regime.demo 5 1 false) ≤ 9 := by decide +kernel
example : TALEK.mass (fun _ => 1) 4 ≥ 2*2^4 := by decide +kernel
example : Cosmology.loss [(2,0),(1,1)]=0 := by decide +kernel
example : AtlasCosmos.events (Cosmology.density 0 [4,0])=0 := by decide +kernel
