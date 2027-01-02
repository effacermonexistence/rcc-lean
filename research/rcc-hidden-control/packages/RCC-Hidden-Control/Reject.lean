import ValveRecord
-- These must be kernel rejections of the following false statements.
example : Broker.chosen 13 5=5 := by decide +kernel
example : Broker.chosen 2 3=2 := by decide +kernel
example : Broker.chosen 6 8=0 := by decide +kernel
example : Broker.chosen 0 6=6 := by decide +kernel
example : (Broker.run 1 13 5).1.2.1=true := by decide +kernel
example : (Broker.run 1 5 8).1.2.1=true := by decide +kernel
example : (Broker.run 1 5 5).1.2.1=false := by decide +kernel
example : (Broker.run 2 13 5).2=11 := by decide +kernel
example : ValveRecord.seen 0 0 5=(32,33) := by decide +kernel
example : ValveRecord.seen 1 5 5=(32,0) := by decide +kernel
example : ValveRecord.seen 2 5 5=(75,65) := by decide +kernel
example : ValveRecord.seen 5 14 6=(0,0) := by decide +kernel
example : Sensor.spare 0 1=1 := by decide +kernel
example : Pulse.signature Pulse.machine 3=Pulse.signature Pulse.machine 8 := by decide +kernel
example : Pulse.similar 5 3 8=false := by decide +kernel
example : (Wire.play Delayed.hidden 2 [(),(),()]).1=[false,false,false] := by decide +kernel
