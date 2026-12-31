import StressCases
namespace RunTable
-- All 2-state Boolean tables (2 seed + 2 alarm + 2 blocked + 4 adjacency),
-- 4 masks, 2 active settings, 8192 distinct inputs.
def flag (b i : Nat) := Nat.testBit b i
def sample (b : Nat) : Seal.Table 2 where
  seed i := flag b i.val
  alarm i := flag b (2+i.val)
  blocked i := flag b (4+i.val)
  edge i j := flag b (6+2*i.val+j.val)
def test (b : Nat) :=
  Seal.check (sample b) (fun i => flag b (10+i.val)) (flag b 12)
#eval Seal.check Seal.one (fun _ => true) true
#eval String.mk ((List.range 8192).map (fun b => if test b then '1' else '0'))
#eval [Serial.trials Sustain.limited,Serial.latency Sustain.limited,
  Serial.latency (Coupling.flatCost Sustain.limited),
  Serial.latency Sustain.fastRig,Serial.reserve Running.standard 8]
end RunTable
