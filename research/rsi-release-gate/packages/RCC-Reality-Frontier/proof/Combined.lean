import OverlapCost
namespace Coupling
open Serial OverlapCost
variable (g : Rig)
def space (q : Nat) := room g q ∧ fixedBill g+g.infoPrice*(latency g*q)≤g.funds
theorem frontier (q h : Nat) : window g q h ↔ space g q ∧ reserve g q≤h := by
  rw [combined,price,space];exact and_assoc.trans (by
    apply and_congr_right;intro _;exact and_comm) |>.trans and_assoc.symm

-- A static scheduler chooses its entire list before any replies arrive.
-- The auxiliary rig changes only the arithmetic latency calculation.
def flatCost : Rig := {g with falseYes:=0,misses:=g.falseYes+g.misses}
def fixed (q h : Nat) :=
  ∃ (l : List (Fin g.sites)),∃ t d,
    ProbeTree.exact ProbeTree.detects g.falseYes (fun _ => g.misses) (ProbeTree.fixed l) ∧
    l.length≤t*g.probeSpeed ∧ t+d≤g.deadline ∧ cost g (t*q) ∧ service g d h q

theorem comparison (q h : Nat) : fixed g q h ↔ window (flatCost g) q h := by
  constructor
  · rintro ⟨l,t,d,i,e,s,r,p⟩
    have k := (ProbeTree.fixedPrice g.sites g.falseYes g.misses (t*g.probeSpeed)).mp ⟨l,e,i⟩
    have j : trials (flatCost g) = g.sites*(g.falseYes+g.misses+1) := rfl
    refine ⟨trials (flatCost g),t,d,(probes ..).mpr (Nat.le_refl _),?_,s,r,p⟩
    rw [j];exact k
  rintro ⟨k,t,d,i,e,s,r,p⟩
  have b := Nat.le_trans ((probes ..).mp i) e
  obtain ⟨l,a,h⟩ := (ProbeTree.fixedPrice g.sites g.falseYes g.misses (t*g.probeSpeed)).mpr b
  exact ⟨l,t,d,h,a,s,r,p⟩

def unlimitedFixed (q : Nat) := fixed g q 0
theorem phase (q : Nat) (a : 0<g.perGain) (c : 0<g.infoPrice) :
    unlimitedFixed g q ↔ fixedBill g≤g.funds ∧ latency (flatCost g)≤g.deadline ∧
      g.added≤budget (flatCost g) 0 ∧
      q≤min ((budget (flatCost g) 0-g.added)/g.perGain)
            ((g.funds-fixedBill g)/(g.infoPrice*latency (flatCost g))) := by
  rw [unlimitedFixed,comparison,ceiling (flatCost g) q 0 a c];rfl
end Coupling
