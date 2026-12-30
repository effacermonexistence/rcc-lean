-------------------------- MODULE Progress --------------------------
EXTENDS Naturals
CONSTANT CanRefuse
VARIABLES phase, gain
vars == <<phase,gain>>
Init == phase=0 /\ gain=FALSE
Step == /\ phase' = 1-phase
        /\ gain' \in IF CanRefuse THEN BOOLEAN ELSE {TRUE}
Spec == Init /\ [][Step]_vars /\ WF_vars(Step)
Safe == phase \in 0..1
Live == []<>gain
=====================================================================
