import subprocess
tests=[
('Example','Example.costs','Example.opt 2 1 = 8'),
('Limits','Limits.stalePair','∃ a : Bool, ∀ x : Bool, a = x'),
('Foundations','Evidence.pairwiseNotEnough','∃ a : Fin 3, ∀ x : Fin 3, a ≠ x'),
('Foundations','Ground.noCircular','Ground.Proof (fun (_ : Unit) d => d ()) (fun _ => False) ()'),
('Dynamics','Dynamic.finiteOnly','Dynamic.Win Dynamic.timer none')]
for module,src,goal in tests:
 # Build the assertion from concrete contradictory claims, never accept import failures.
 code='import '+module+'\nexample : '+goal+' := '+src
 pr=subprocess.run(['lean','--stdin'],input=code,capture_output=True,text=True)
 assert pr.returncode and 'type mismatch' in pr.stdout,pr.stdout
 print(src, 'wrong witness rejected')
