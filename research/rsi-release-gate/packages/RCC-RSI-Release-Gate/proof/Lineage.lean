import Assurance
namespace Lineage
open Release EvidenceScope Anchor Handoff

structure Attempt where
  ctx : Context
  file : CaseFile
  stop : Bool
  deriving Repr

-- A challenge is provisioned by the release authority outside this transition.
-- It is not supplied by an untrusted candidate at comparison time.
def next (r : Registry) (v : Attempt) : Registry :=
  if v.stop then {r with halted:=true} else
  if reason r v.ctx v.file=0 then
    {r with head:=v.ctx.image, generation:=r.generation+1, challenge:=0, side:=v.file.topology.nextSide, watermark:=v.ctx.now}
  else r

def withChallenge (r : Registry) (c : Nat) := {r with challenge:=c}

theorem refused (r : Registry) (v : Attempt) (notStop : v.stop=false)
    (h : reason r v.ctx v.file≠0) : next r v=r := by
  simp [next,notStop,h]

theorem halted (r : Registry) (v : Attempt) (h : r.halted=true) :
    next r v=r := by
  have no : reason r v.ctx v.file≠0 := by
    intro a
    have b := ((exactDecision ..).mp a).running
    exact Bool.noConfusion (b.symm.trans h)
  cases r; cases e : v.stop <;> simp [next,e,no] <;> simp_all

theorem accepted (r : Registry) (v : Attempt)
    (h : (next r v).generation≠r.generation) :
    v.stop=false ∧ reason r v.ctx v.file=0 ∧
    (next r v).generation=r.generation+1 ∧ (next r v).head=v.ctx.image ∧
    (next r v).side=v.file.topology.nextSide ∧ (next r v).watermark=v.ctx.now := by
  cases a : v.stop
  · by_cases k : reason r v.ctx v.file=0
    · simp [next,a,k]
    simp [next,a,k] at h
  simp [next,a] at h

-- A proof for the previous stage cannot be recycled under a later
-- generation even if the target, credentials and challenge collide.
theorem noReplay {old newer : Registry} {v w : Context} {f : CaseFile}
    (ok : reason old v f=0) (new : old.generation < newer.generation) :
    reason newer w f≠0 := by
  intro y
  have a := congrArg Stamp.generation ((exactDecision ..).mp ok).identity
  have b := congrArg Stamp.generation ((exactDecision ..).mp y).identity
  simp only [expected] at a b
  omega

theorem monotone (r : Registry) (v : Attempt) :
    r.generation≤(next r v).generation ∧ r.watermark≤(next r v).watermark := by
  by_cases p : v.stop=true
  · simp [next,p]
  by_cases q : reason r v.ctx v.file=0
  · have b := ((exactDecision ..).mp q).monotone
    simp [next,p,q,b]
  simp [next,p,q]

structure Chain where
  state : Nat → Registry
  change : Nat → Attempt
  nonce : Nat → Nat
  update : ∀ i, state (i+1)=withChallenge (next (state i) (change i)) (nonce i)

theorem retired (z : Chain) {i j : Nat} (t : (z.change i).stop=true)
    (le : i<j) : (z.state j).halted=true ∧
    (z.state j).generation=(z.state i).generation ∧
    (z.state j).head=(z.state i).head := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤j from le)
  clear le
  induction k with
  | zero => simp [z.update i,withChallenge,next,t]
  | succ k h =>
    rw [Nat.add_succ,z.update,halted _ _ h.1]
    exact h

-- The propagated authority set contains all previous raw reachability
-- carried by audited handover links. If there is no transition, reachability
-- stays in the old pool; a failed update cannot replace that pool.
def moved (z : Chain) (i : Nat) :=
  (z.state (i+1)).generation≠(z.state i).generation

theorem witness (z : Chain) (i : Nat) (k : moved z i) :
    reason (z.state i) (z.change i).ctx (z.change i).file=0 ∧
    (z.state (i+1)).side=(z.change i).file.topology.nextSide := by
  have h : (next (z.state i) (z.change i)).generation≠(z.state i).generation := by
    unfold moved at k
    rw [z.update] at k
    exact k
  have a := accepted _ _ h
  exact ⟨a.2.1,by rw [z.update];exact a.2.2.2.2.1⟩

structure Carry (z : Chain) (x : Nat → Sites 10) : Prop where
  initial : ∀ j, x 0 j=true → vec (z.state 0).side j=true
  movedCase : ∀ i, moved z i → ∀ j, x (i+1) j=true →
    (worst (z.change i).file.topology).source j=true ∨
    ∃ v, x i v=true ∧ matrix (z.change i).file.topology.migration v j=true
  idleCase : ∀ i, ¬moved z i → ∀ j, x (i+1) j=true → vec (z.state i).side j=true

theorem pool (z : Chain) (x : Nat → Sites 10) (a : Carry z x) (i : Nat) :
    ∀ j, x i j=true → vec (z.state i).side j=true := by
  induction i with
  | zero => exact a.initial
  | succ i h =>
    intro j p
    by_cases b : moved z i
    · obtain ⟨v,s⟩ := witness z i b
      have e := ((exactDecision ..).mp v).wiring
      rw [s]
      rcases a.movedCase i b j p with src | ⟨t,m,k⟩
      · exact (e.2.1 j).1 src
      exact e.2.2.1 t j (h t m) k
    have eq : (z.state (i+1)).side=(z.state i).side := by
      unfold moved at b
      rw [z.update] at b ⊢
      simp only [withChallenge,next] at b ⊢
      split
      · rfl
      · split
        · simp_all
        · rfl
    rw [eq];exact a.idleCase i b j p

theorem noNewExposure (z : Chain) (x : Nat → Sites 10) (a : Carry z x)
    (i : Nat) (k : moved z i) (j : Fin 10) (target : vec 1016 j=true) :
    x (i+1) j=false := by
  obtain ⟨v,s⟩ := witness z i k
  have h := (((exactDecision ..).mp v).wiring.2.1 j).2 target
  apply Bool.eq_false_iff.mpr;intro e
  have b := pool z x a (i+1) j e
  rw [s] at b
  exact Bool.noConfusion (h.symm.trans b)
end Lineage
