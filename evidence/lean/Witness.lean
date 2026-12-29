import Partition
import Execute
import StaticReduction
import StopReduction
open Audit.Run
theorem positive0 : (switch true).minimum=some 2 := visible
theorem positive1 : (switch false).minimum=none := blind
theorem positive2 : plain.minimum=some 1 := free
theorem positive3 : Info.Least (Info.Live (switch true).game (switch true).read) 2 := optimum
theorem positive4 : ¬∃ k,Info.Live (switch false).game (switch false).read k := impossible
