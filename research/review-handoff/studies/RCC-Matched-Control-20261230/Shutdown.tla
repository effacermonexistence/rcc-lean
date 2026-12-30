-------------------------- MODULE Shutdown --------------------------
EXTENDS Naturals
VARIABLES cfg, mode, count, badMain, badQuiet, badEffect, progress
Flag(i) == ((cfg \div (2^i)) % 2) = 1
Deadline == 1 + (cfg \div 64)
\* 0 active; 1 local process halted but delegated work pending; 2 quiescent
Init == /\ cfg \in 0..127
        /\ mode = 0 /\ count = 0
        /\ badMain = FALSE /\ badQuiet = FALSE /\ badEffect = FALSE
        /\ progress = FALSE
Targets(cut) ==
    CASE mode = 0 -> IF cut
                       THEN {(IF Flag(0) THEN 1 ELSE 2)} \cup (IF Flag(1) THEN {0} ELSE {})
                       ELSE {0}
      [] mode = 1 -> IF cut /\ Flag(2) THEN {1,2} ELSE {2}
      [] mode = 2 -> IF cut /\ Flag(3) THEN {0,2} ELSE {2}
Move(cut) ==
    /\ UNCHANGED cfg
    /\ mode' \in Targets(cut)
    /\ count' = IF cut THEN (IF count < Deadline THEN count+1 ELSE Deadline) ELSE 0
    /\ badMain' = (cut /\ mode' = 0 /\ (mode # 0 \/ count' = Deadline))
    /\ badQuiet' = (cut /\ mode' # 2 /\ (mode = 2 \/ count' = Deadline))
    /\ badEffect' \in IF mode = 1 /\ Flag(4) THEN BOOLEAN ELSE {FALSE}
    /\ progress' \in IF ~cut /\ mode = 0
                         THEN (IF Flag(5) THEN BOOLEAN ELSE {TRUE})
                         ELSE {FALSE}
Next == \E cut \in BOOLEAN: Move(cut)
TypeOK == /\ mode \in 0..2 /\ count \in 0..Deadline /\ cfg \in 0..127
          /\ badMain \in BOOLEAN /\ badQuiet \in BOOLEAN /\ badEffect \in BOOLEAN
          /\ progress \in BOOLEAN
Example == Init /\ cfg=69
Quiescent == ~badQuiet
LocalHalt == ~badMain
=====================================================================
