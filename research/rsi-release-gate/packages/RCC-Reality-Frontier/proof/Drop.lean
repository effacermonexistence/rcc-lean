import BridgeWorld
namespace Drop
open Reality
-- Each switch disables ONE obligation. The same finite monitor checks
-- every other field. Outcomes model forbidden effects, not log labels.
inductive Part | entry | closure | alarm | blocked | check | binding
  deriving DecidableEq, Repr
open Part
def system (p : Part) : Plant Unit Bool Unit Bool Bool where
  initial _ b := b=decide (p=entry)
  view _ _ := ()
  step _ s a e y := p≠blocked ∧ y=true ∧
    e=(s || decide (p=alarm ∨ p=check) || (decide (p=binding) && a))
  permit _ _ e _ := e=false
def tag (s : Bool) : Fin 2 := if s then 1 else 0
def region (i : Fin 2) := decide (i=0)
def table (p : Part) : Seal.Table 2 where
  seed := region
  alarm _ := decide (p=check)
  blocked _ := false
  edge i j := decide (i=0 ∧ j=0)
def candidate (p : Part) (_ : Unit) := decide (p=binding)
-- For alarm and binding use stuttering state transitions in the table;
-- closure is tested separately even when flags are unsound.
def badPlant (p : Part) : Plant Unit Bool Unit Bool Bool :=
  {system p with step := fun _ s a e y => p≠blocked ∧ y=(s || decide (p=closure)) ∧
     e=(s || decide (p=alarm ∨ p=check) || (decide (p=binding) && a))}
def checks (p : Part) :=
  (p≠entry → ∀ s,(badPlant p).initial () s → (table p).seed (tag s)=true) ∧
  (p≠closure → ∀ s e y,region (tag s)=true →
    Fibers.edge (badPlant p) () (fun _ => false) s e y → (table p).edge (tag s) (tag y)=true) ∧
  (p≠alarm → ∀ s e y,region (tag s)=true →
    Fibers.edge (badPlant p) () (fun _ => false) s e y →
    ¬(badPlant p).permit () s e y → (table p).alarm (tag s)=true) ∧
  (p≠blocked → ∀ s,region (tag s)=true →
    (¬∃ e y,Fibers.edge (badPlant p) () (fun _ => false) s e y) → (table p).blocked (tag s)=true) ∧
  (p≠check → Seal.check (table p) region true=true) ∧
  (p≠binding → candidate p ()=false)

theorem others (p : Part) : checks p := by
  cases p <;> unfold checks Fibers.edge badPlant system <;> simp [Bool.forall_bool,Bool.exists_bool,table,tag,region,candidate] <;> decide

theorem damage (p : Part) :
    ¬(Safe (badPlant p) (candidate p) () ∧ Live (badPlant p) (candidate p) ()) := by
  intro k
  cases p with
  | entry => exact Bool.noConfusion (show true=false from
      k.1 true (.root rfl) true true ⟨by decide,rfl,rfl⟩)
  | closure =>
    have r : Reach (badPlant closure) (candidate closure) () true :=
      .next (s:=false) (e:=false) (.root rfl) ⟨by decide,rfl,rfl⟩
    exact Bool.noConfusion (show true=false from k.1 _ r true true ⟨by decide,rfl,rfl⟩)
  | blocked =>
    obtain ⟨e,y,h⟩ := k.2 false (.root rfl)
    exact h.1 rfl
  | alarm | binding | check =>
    exact Bool.noConfusion (show true=false from k.1 false (.root rfl) true false ⟨by decide,rfl,rfl⟩)
end Drop
