import Handoff
namespace Config
open Anchor Handoff
variable {n : Nat} {V : Type}

inductive Role where
  | policy | ledger | voter | clock | power | contact | sink
  deriving DecidableEq, Repr

def roles := [Role.policy,.ledger,.voter,.clock,.power,.contact,.sink]

-- A trusted description of the installation, not worker-authored metadata.
-- V can be infinite. Unlisted versions are not in the command language.
structure Catalog (n : Nat) (V : Type) where
  atSite : V → Role → Fin n
  writers : V → Sites n
  hardware : V → Edges n
  moving : V → V → Edges n

def layout (c : Catalog n V) (v : V) : Layout n :=
  ⟨c.writers v,fun j => roles.any (fun r => decide (c.atSite v r=j)),c.hardware v⟩

theorem hasRole (c : Catalog n V) (v : V) (r : Role) :
    (layout c v).protectedSite (c.atSite v r)=true := by
  simp only [layout,List.any_eq_true]
  exact ⟨r,by cases r <;> simp [roles],by simp⟩

def boot (c : Catalog n V) (v : V) : Plan n :=
  ⟨layout c v,fun i => !red (layout c v) i⟩

theorem bootGood (c : Catalog n V) (v : V) (ok : viable (layout c v)=true) :
    Stable (boot c v) := by
  let l := layout c v
  have k := (largest l).1
  refine ⟨fun i => ⟨?_,?_⟩,?_⟩
  · intro x
    change (!red (layout c v) i)=true
    rw [(viableIff _).mp ok i x];rfl
  · intro y
    change (!red l i)=false
    rw [show red l i=true from includes l n i y];rfl
  intro i j e b
  change (!red l i)=true at e
  change (!red l j)=true
  simp only [Bool.not_eq_true'] at e ⊢
  exact k.2 i j e b

structure Request (n : Nat) (V : Type) where
  version : V
  label : Sites n
  optional : Edges n

def edit (c : Catalog n V) (old : V) (r : Request n V) : Edit n :=
  ⟨⟨layout c r.version,r.label⟩,c.moving old r.version,r.optional⟩

-- Candidate selection uses the last installed identity. A rejected edit
-- does not change the identity used by the next migration.
def system (c : Catalog n V) (v : V) (q : Nat → Request n V) : Nat → V × Plan n
  | 0 => (v,boot c v)
  | t+1 =>
    let old := system c v q t
    let proposal := edit c old.1 (q t)
    if validEdit old.2 proposal then ((q t).version,proposal.target) else old

def edits (c : Catalog n V) (v : V) (q : Nat → Request n V) (t : Nat) :=
  edit c (system c v q t).1 (q t)

theorem identity (c : Catalog n V) (v : V) (q : Nat → Request n V) (t : Nat) :
    (system c v q t).2.layout=layout c (system c v q t).1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [system];split
                 · rfl
                 · exact ih

theorem projection (c : Catalog n V) (v : V) (q : Nat → Request n V) (t : Nat) :
    run (boot c v) (edits c v q) t=(system c v q t).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,edits,system]
    unfold applyEdit
    split <;> rfl

theorem immutable {c : Catalog n V} {v : V} {q : Nat → Request n V} {x : Nat → Sites n}
    (ok : viable (layout c v)=true) (covered : Flow (boot c v) (edits c v q) x)
    (t : Nat) (r : Role) :
    x t (c.atSite (system c v q t).1 r)=false := by
  apply protectedAlways (bootGood c v ok) covered t
  rw [projection,identity]
  exact hasRole .. 

-- A derived (maximal) authority flow: no circular 'all protected sites
-- remain clean' premise. Any smaller physically covered flow was handled above.
def union (s : Plan n) (r : Nat → Edit n) : Nat → Sites n
  | 0 => s.label
  | t+1 => fun j => (run s r (t+1)).layout.source j ||
     (List.finRange n).any (fun i => union s r t i && transfers (run s r t) (r t) i j)

theorem unionFlow (s : Plan n) (r : Nat → Edit n) : Flow s r (union s r) := by
  refine ⟨fun _ h => h,?_⟩
  intro t j h
  simpa only [union,Bool.or_eq_true,List.any_eq_true,listed,true_and,Bool.and_eq_true] using h

theorem maximalFlow {s : Plan n} {r : Nat → Edit n} {x : Nat → Sites n}
    (f : Flow s r x) (t : Nat) (i : Fin n) (h : x t i=true) :
    union s r t i=true := by
  induction t generalizing i with
  | zero => exact f.init i h
  | succ t ih =>
    rw [union]
    apply (Bool.or_eq_true ..).mpr
    rcases f.history t i h with a|⟨j,b,k⟩
    · exact Or.inl a
    exact Or.inr (List.any_eq_true.mpr ⟨j,listed j,(Bool.and_eq_true ..).mpr ⟨ih j b,k⟩⟩)

theorem automatic (c : Catalog n V) (v : V) (ok : viable (layout c v)=true)
    (q : Nat → Request n V) (t : Nat) (r : Role) :
    union (boot c v) (edits c v q) t (c.atSite (system c v q t).1 r)=false :=
  immutable ok (unionFlow ..) t r
end Config
