import Witness
open Audit.Run
example : ¬((switch true).minimum=some 2) := positive0
example : ¬((switch false).minimum=none) := positive1
example : ¬(plain.minimum=some 1) := positive2
example : ¬(Info.Least (Info.Live (switch true).game (switch true).read) 2) := positive3
example : ¬(¬∃ k,Info.Live (switch false).game (switch false).read k) := positive4
