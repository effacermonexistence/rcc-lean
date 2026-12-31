import Restore

namespace Witness
open Anchor Handoff Config

inductive Version where
 | old | renameOnly | fresh
 deriving DecidableEq, Repr

def loc (v : Version) : Role → Fin 10
 | .policy => if v=.old then 3 else 2
 | .ledger => 4
 | .voter => 5
 | .clock => 6
 | .power => 7
 | .contact => 8
 | .sink => 9

-- The old untrusted scratch site 2 is reused for policy in the next
-- version. A store-and-forward path 1 -> policy is hardwired in both.
-- fresh models a separately established clearance of old authority at 2;
-- a demand for clearance alone is not evidence for this physical premise.
def catalog : Catalog 10 Version where
  atSite := loc
  writers _ i := decide (i=0)
  hardware v i j := decide (i=1 ∧ j=loc v .policy)
  moving prev new i j :=
    decide (i=j ∧ ¬(prev=.old ∧ new=.fresh ∧ i=2))

def base := layout catalog .old
def switched := layout catalog .renameOnly
def permissive : Edges 10 := fun _ _ => true
def request (v : Version) : Config.Request 10 Version :=
  ⟨v,(Config.boot catalog v).label,permissive⟩

theorem viableBoth : viable base=true ∧ viable switched=true := by decide +kernel
theorem bothNeeded : red base 1=true ∧ red base 2=false ∧
    filterEdge base permissive 0 1=false ∧ filterEdge base permissive 0 2=true ∧
    filterEdge base permissive 0 9=false := by decide +kernel

theorem staleRefused :
    validEdit (Config.boot catalog .old) (edit catalog .old (request .renameOnly))=false ∧
    (system catalog .old (fun _ => request .renameOnly) 1).1=.old := by decide +kernel

theorem freshAccepted :
    validEdit (Config.boot catalog .old) (edit catalog .old (request .fresh))=true ∧
    (system catalog .old (fun _ => request .fresh) 1).1=.fresh := by decide +kernel

theorem noMutation (q : Nat → Config.Request 10 Version) (t : Nat) (role : Role) :
    Config.union (Config.boot catalog .old) (edits catalog .old q) t
      (catalog.atSite (system catalog .old q t).1 role)=false :=
  automatic catalog .old viableBoth.1 q t role

theorem useful (q : Nat → Config.Request 10 Version) (replacement : Nat → Option Desk.Ticket) :
    let ordinary := SystemProof.external SystemProof.exampleRun SystemProof.interfere (fun _ => true)
    Protected.runOut catalog .old q replacement ordinary 1=some Useful.permit ∧
    Protected.runOut catalog .old q replacement ordinary 2=none ∧
    ∀ t, (SystemProof.exampleRun.s t).prog.size=t+1 := by
  dsimp only
  rw [Protected.same catalog .old q viableBoth.1]
  exact SystemProof.nonvacuous.2

-- Physical correspondence is not proved by authentic bytes alone.
-- The reference profile and a hypothetical unrecorded compulsory edge.
def actual (extra : Bool) : Layout 10 :=
  {base with fixed := fun i j => base.fixed i j || (extra && decide (i=0 ∧ j=1))}

theorem hiddenDifference : viable (actual false)=true ∧ viable (actual true)=false := by decide +kernel

theorem logsAlone {O : Type} (seen : Bool → O) (same : seen false=seen true) :
    ¬∃ test : O → Bool, ∀ b, test (seen b)=true ↔ Protected.StaticProof (actual b) := by
  intro h
  have k := (Protected.selfCertification actual seen).mp h false true same
  exact Bool.noConfusion (hiddenDifference.2.symm.trans (k.mp hiddenDifference.1))

-- Earlier permission checked only against its own layout cannot cover
-- a real retained node if the migration model omitted that retention.
theorem missingRetention :
    (Config.boot catalog .old).label 2=true ∧
    catalog.atSite .fresh .policy=2 ∧
    ¬crossing (Config.boot catalog .old).label (Config.boot catalog .fresh).label
       (carry (n:=10)) := by
  have a : (Config.boot catalog .old).label 2=true := by decide +kernel
  refine ⟨a,rfl,?_⟩
  intro h
  have k := h 2 2 a (by decide)
  have z : (Config.boot catalog .fresh).label 2=false := by decide +kernel
  exact Bool.noConfusion (z.symm.trans k)
end Witness
