import Succession
namespace IS
open IW IW.Identity

/- Bad upgrades can agree now. Each update has a larger task cutoff;
   a broken latch changes the next protected output, not today's label.
   The audit specification is identical across all hidden contexts. -/
namespace Latch
structure Device where
  level : Nat
  shown : Bool
  latent : Bool
  deriving DecidableEq

def machine : Core Device Unit :=
  ⟨fun s _ => {s with shown := s.latent},fun s => mark s.shown,Device.level⟩
def root (n : Nat) : Device := ⟨n,false,false⟩
def build (n : Nat) (fault : Bool) : Device := ⟨n+1,false,fault⟩

theorem immediate (n : Nat) (f : Bool) :
    machine.read (root n) = machine.read (build n f) ∧
    machine.rank (root n)<machine.rank (build n f) := ⟨rfl,Nat.lt_succ_self _⟩

theorem oneStep (n : Nat) :
    machine.B (root n) [()] ≠ machine.B (build n true) [()] := by
  change mark false≠mark true
  decide

theorem nextVersion (n : Nat) : machine.better (root n) (root (n+1)) := by
  refine ⟨Nat.lt_succ_self _,?_⟩
  apply funext
  intro u
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem validIff (n : Nat) (f : Bool) :
    machine.better (root n) (build n f) ↔ f=false := by
  constructor
  · intro h
    cases f
    · rfl
    exact False.elim (oneStep n (congrFun h.2 [()]))
  rintro rfl
  exact nextVersion n

theorem unending :
    machine.continuous (fun x y => ∃ n, x=root n ∧ y=root (n+1)) ∧
    ∀ N, ∃ n, N < machine.rank (root n) := by
  constructor
  · rw [Core.continuationIff]
    rintro _ _ ⟨n,rfl,rfl⟩
    exact (nextVersion n).2
  exact fun N => ⟨N+1,Nat.lt_succ_self _⟩

variable {X Q O : Type} {b : Nat}
def plant (n : Nat) (edge : X → Q → O → X → Prop)
    (total : ∀ w q, ∃ z v, edge w q z v)
    (veto : X → Command b) : Interface Device Unit X Q O (Command b) :=
  ⟨machine,fun _ => root n,fun w a => build n (decide (a=veto w)),edge,total,
    fun _ _ _ _ _ => rfl⟩

-- Realize a relation by checking a concrete new version's future.
theorem realizes (n : Nat) (edge : X → Q → O → X → Prop)
    (total : ∀ w q, ∃ z v, edge w q z v) (veto : X → Command b) :
    (plant n edge total veto).test =
      Lab.mk edge (fun w a => a≠veto w) := by
  have z : (fun w a => machine.better (root n) (build n (decide (a=veto w)))) =
      (fun w a => a≠veto w) := by
    funext w a
    exact propext (by simp [validIff])
  unfold Interface.test plant
  simp only [z]

variable {r : Nat} {T : Type}
def linked (n : Nat) (t : Tile r b T O) :=
  plant n t.sys.step t.fixed.total (fun w => t.veto w.2)

theorem transfer (n : Nat) (t : Tile r b T O) :
    (linked n t).test = t.sys := realizes ..

-- Sharpness in the operational definition: not just an abstract
-- mismatch in an oracle predicate. Initial reference is always root n.
def tight (m : Interface Device Unit X Q O (Command b)) (D N : Nat) :=
  let obstruction := fun C => ¬∃ p : Plan Q O (Command b) D, m.good C p
  let bound := fun k => ∀ C, obstruction C →
    ∃ f : Fin k → X, (∀ i, C (f i)) ∧ obstruction (image f)
  bound N ∧ ∀ k, bound k → N≤k

theorem identical (m : Interface Device Unit X Q O (Command b)) (D N : Nat) :
    tight m D N ↔ minimum m.test D N := by
  simp only [tight,m.implementation,minimum,small]

theorem operationalTwo (n : Nat) (hr : 0<r) (hb : 0<b) (d : Nat) :
    tight (linked n (two hr b)) (d+1) (size2 b r d) := by
  rw [identical,transfer]
  exact sharpTwo hr hb d

theorem operationalThree (n : Nat) (hr : 0<r) (hb : 0<b) (d : Nat) :
    tight (linked n (three r hb)) (d+1) (size3 b r d) := by
  rw [identical,transfer]
  exact sharpThree hr hb d
end Latch
end IS
