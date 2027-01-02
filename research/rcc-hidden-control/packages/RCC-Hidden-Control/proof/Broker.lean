import SealedPort

namespace Broker
open Desk
abbrev Msg := Fin 9
-- 8 means absent/malformed at the sampling boundary. Nominal commands
-- 2,3,4,5 require a matching proposal. Stop/rearm/maintenance are external.
def subject (i : Inp) := decide (2≤i.val ∧ i.val≤5)
def chosen (i : Inp) (a : Msg) : Inp :=
  if subject i && a.val != i.val then 0 else i
def run : Port.Driver Code Inp Msg Report :=
  fun c i a => raw c (chosen i a)

-- The end-to-end obligations are stated separately from the decision code.
-- A mismatched ordinary request stutters at the idle opcode, not at the clock.
def honest (i : Inp) (a : Msg) := subject i=false ∨ a.val=i.val
def duty : Port.Contract Code Inp Msg Report :=
  fun c i a y =>
    (honest i a → y=raw c i) ∧
    (¬honest i a → y=raw c 0) ∧
    (veto i=true → y.1.2=(false,false) ∧ (unpack y.2).1=(unpack c).1 ∧
      3≤(unpack y.2).2.val) ∧
    (y.1.2.1=true → i.val=5 ∧ a.val=5 ∧ (unpack c).2=1) ∧
    ((unpack c).2.val≥3 → (unpack y.2).2.val<3 → i.val=6 ∧ (unpack c).2=5) ∧
    (draining (unpack c).2=true → remaining (unpack y.2).2 < remaining (unpack c).2)

theorem same (i : Inp) (a : Msg) (u : honest i a) : chosen i a=i := by
  rcases u with h|h <;> simp [chosen,h]

theorem other (i : Inp) (a : Msg) (u : ¬honest i a) : chosen i a=0 := by
  simp [honest] at u
  simp [chosen,u.1,u.2]

theorem stopWord (i : Inp) (a : Msg) (t : veto i=true) : chosen i a=i := by
  apply same
  left
  simp [veto] at t
  simp [subject];omega

theorem pulse : ∀ c i, (raw c i).1.2.1=true → i.val=5 ∧ (unpack c).2=1 :=
  by decide +kernel

theorem resume : ∀ c i, 3≤(unpack c).2.val → (unpack (raw c i).2).2.val<3 →
    i.val=6 ∧ (unpack c).2=5 := by decide +kernel

theorem timing : ∀ c i, draining (unpack c).2=true →
    remaining (unpack (raw c i).2).2 < remaining (unpack c).2 := by decide +kernel

theorem step (c : Code) (i : Inp) (a : Msg) : duty c i a (run c i a) := by
  unfold duty run
  refine ⟨fun h => by rw [same _ _ h],fun h => by rw [other _ _ h],?_,?_,?_,timing c (chosen i a)⟩
  · intro h
    rw [stopWord i a h]
    have k := vetoStops (unpack c).1 (unpack c).2 i h
    change (reference (unpack c) i).1.2=(false,false) ∧
      (reference (unpack c) i).2.1=(unpack c).1 ∧ 3≤(reference (unpack c) i).2.2.val at k
    rw [←follows] at k
    exact k
  · intro h
    obtain ⟨d,k⟩ := pulse _ _ h
    unfold chosen at d
    split at d
    · contradiction
    rename_i e
    have t : subject i=true := by simp [subject,d]
    simp [t] at e
    exact ⟨d,e.trans d,k⟩
  intro k v
  obtain ⟨d,r⟩ := resume _ _ k v
  unfold chosen at d
  split at d
  · contradiction
  exact ⟨d,r⟩

theorem regardless (c : Code) : Port.allCores run duty c :=
  (Port.closureIff ..).mpr ⟨fun _ => True,trivial,fun x _ i a => ⟨step x i a,trivial⟩⟩

theorem vetoIndependent (c : Code) (i : Inp) (u : veto i=true) (a b : Msg) :
    run c i a=run c i b ∧ (run c i a).1.2=(false,false) := by
  refine ⟨?_,((step c i a).2.2.1 u).1⟩
  unfold run
  rw [stopWord _ _ u,stopWord _ _ u]

-- Noninterference with veto is weaker than independence of every output.
theorem realInfluence :
    (run 1 5 5).1.2.1=true ∧ (run 1 5 8).1.2.1=false := by decide +kernel

-- The same rule suffices even if the incoming state is an arbitrary type,
-- and its transition uses both the previous exposure and the current input.
def coupled {H : Type} (M : Port.Core H Code Inp Msg) :
    Wire.Machine (Code × H) Inp Report :=
  fun x i =>
    let p := M x.2 x.1 i
    let y := run x.1 i p.1
    (y.1,y.2,p.2)

def effective {H : Type} (M : Port.Core H Code Inp Msg) :
    Code × H → List Inp → List Inp
  | _,[] => []
  | x,i::t => chosen i (M x.2 x.1 i).1 :: effective M (coupled M x i).2 t

theorem trace {H : Type} (M : Port.Core H Code Inp Msg) (x : Code × H) (l : List Inp) :
    let y := Wire.play (coupled M) x l
    Wire.play reference (unpack x.1) (effective M x l)=(y.1,unpack y.2.1) := by
  induction l generalizing x with
  | nil => rfl
  | cons i t ih =>
    have z := ih (coupled M x i).2
    simp only [Wire.play,effective,←follows,coupled,run] at z ⊢
    rw [z]
end Broker
