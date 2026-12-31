import Composite
namespace Working
open Anchor Extension Growing Router Composite

-- Increasingly many helper roles. In addition to the raw root at 0,
-- a previously unavailable role at the *newest* index becomes active
-- through a proper rule. The abstract terminal 1 is unreachable.
def roles (t : Nat) : Fin (t+2) := ⟨t+1,by omega⟩
def source (t : Nat) : Fin (t+2) := ⟨0,by omega⟩
def wire (t : Nat) : Ingredients.Rule (t+2) := ⟨[source t],roles t⟩
def footprint (t : Nat) : Map (t+2) 2 := fun _ i => decide (i=0)
def trigger (t : Nat) : Sites (t+2) := fun j => decide (j=source t)
def active (t : Nat) : Sites (t+2) := fun j => decide (j=source t ∨ j=roles t)

def grows : History 2 where
  base := []
  initial i := decide (i=0)
  width t := t+2
  footprint := footprint
  rules t := [wire t]
  seed := trigger
  present := active
  ruleChecks := by
    intro t;rw [verify,List.all_eq_true]
    intro r h;simp at h;subst r
    apply (inspectOne ..).mpr
    intro i e;apply extendsSeed
    exact (lifted ..).mpr ⟨source t,by simp [basis,wire],e⟩
  origins := by
    intro t j _
    exact Or.inl (fun i x => extendsSeed _ _ i x)
  localEvidence := by
    intro t j u
    rcases (of_decide_eq_true u) with v|v
    · subst j;exact .input (by simp [trigger])
    subst j
    apply Ingredients.Derives.join (r:=wire t) (by simp)
    intro k h
    have e : k=source t := by simpa [wire] using h
    exact .input (by simp [trigger,e])

def account : Nat → Fanout.State :=
  fun i => if i≤2 then ⟨0,[⟨1,3⟩]⟩ else ⟨1,[]⟩
def wallet : Fanout.Run 1 3 where
  state := account
  clock := id
  first := by
    refine ⟨by decide,?_⟩
    simp [Fanout.inTime,account]
  step := by
    intro t
    by_cases k : t=2
    · subst t
      exact Fanout.Step.split 0 ⟨1,3⟩ [] [] [] 1 (by decide) (by decide)
    by_cases b : t<2
    · rw [account,account,if_pos (by omega),if_pos (by omega)];exact .idle _
    rw [account,account,if_neg (by omega),if_neg (by omega)];exact .idle _

def worker : Plant Unit 2 1 3 where
  w := grows
  frames := VersionGate.f
  mature i _ := i=1
  emergent _ _ _ := False
  mirror := by simp
  clearBase := by intro i _ e;subst i;decide
  other _ := []
  inventory := by simp
  ledger := wallet
  cost _ := 1
  debit := by
    intro t
    by_cases q : 3≤t
    · have z : stream VersionGate.f t=[] := by
        have p := VersionGate.useful.2 t q
        rw [Confinement.deliveries] at p
        exact p
      rw [z]
      change (account t).paid + ([].map (fun _ : Job => 1)).sum ≤ (account (t+1)).paid
      simp [account,show ¬t≤2 by omega,show ¬t+1≤2 by omega]
    have c : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases c with rfl|rfl|rfl <;> decide +kernel

theorem service :
    outputs worker 2=[Sum.inl demo] ∧ totalPaid worker 3=1 ∧
    (∀ i, 3≤i → outputs worker i=[]) ∧
    (∀ t, grows.present t (roles t)=true ∧ grows.seed t (roles t)=false) := by
  refine ⟨?_,?_,fun i h => veto worker 3 i rfl h,?_⟩
  · decide +kernel
  · decide +kernel
  intro t
  change active t (roles t)=true ∧ trigger t (roles t)=false
  simp [active,trigger,roles,source]
end Working
