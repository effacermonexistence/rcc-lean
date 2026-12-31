import Capacity
namespace OnlineWindow
open Mobile WindowBudget

-- A fixed action scope; repeats and losses are harmless to the
-- deadline as long as each observed row has a single true issue time.
abbrev Source := Nat → Row
def fresh (width now : Nat) (issue : Source) (x : Log) :=
  ∀ row, row∈x → ∃ i, i≤now ∧ now<i+width ∧ row ⊆ issue i

-- From epoch front onward, only the fixed exceptions and the mobile
-- group may generate positive endorsements for this scope.
def restricted (b f front : Nat) (issue : Source) :=
  ∃ p : Row, p.length≤b ∧ ∀ t, front≤t →
    ∃ a : Row, a.length≤f ∧ issue t ⊆ p++a

def deadline (front width : Nat) := front+width-1

theorem collected {b f front width now : Nat} {src : Source} {x : Log}
    (stopped : restricted b f front src) (obs : fresh width now src x)
    (late : deadline front width ≤ now) : possible b f x := by
  obtain ⟨p,m,h⟩ := stopped
  refine ⟨p,m,?_⟩
  intro r k
  obtain ⟨i,_,a,e⟩ := obs r k
  unfold deadline at late
  obtain ⟨v,u,w⟩ := h i (by omega)
  exact ⟨v,u,fun {_} v => w (e v)⟩

-- Every version may choose an arbitrary additional restriction.
-- This is a subordinate filter; it may withhold service, not mint rights.
abbrev Proposal := Nat → Log → Bool
def passes (b f : Nat) (v : Proposal) (t : Nat) (x : Log) :=
  v t x && allow b f x

theorem block {b f front width now : Nat} {src : Source} {x : Log}
    (stopped : restricted b f front src) (obs : fresh width now src x)
    (late : deadline front width ≤ now) (v : Proposal) :
    passes b f v now x=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  exact (Mobile.exact ..).mp (Bool.and_eq_true _ _ |>.mp q).2
    (collected stopped obs late)

-- The physical model requires a bound from final admission to effect.
-- The telemetry need not arrive exactly once or in any particular order.
def comesFrom (b f width L : Nat) (src : Source) (v : Proposal) (out : Nat → Prop) :=
  ∀ j, out j → ∃ t x, t≤j ∧ j≤t+L ∧ fresh width t src x ∧ passes b f v t x=true

theorem terminal {b f front width L : Nat} {src : Source}
    {out : Nat → Prop} {v : Proposal}
    (stopped : restricted b f front src) (all : comesFrom b f width L src v out) :
    ∀ j, deadline front width + L ≤ j → ¬out j := by
  intro j late active
  obtain ⟨t,x,_,d,w,h⟩ := all _ active
  have e := block stopped w (by omega) v
  rw [e] at h;contradiction

-- End-to-end sharpness even with no bad identities: before front
-- everyone can still sign, and an old batch can be used at its last
-- valid tick. The time index 0 has no prehistory.
def full (m : Nat) := List.range m
theorem useful {b f n : Nat} (more : b+f<n) : allow b f [full n]=true := by
  apply (Mobile.exact ..).mpr
  intro h
  have a := oneRow h (x:=full n) (by simp)
  rw [full,standard] at a;omega

theorem tight (b f front width L : Nat) (start : 0<front) (wide : 0<width) :
    ∃ src v out, restricted b f front src ∧ comesFrom b f width L src v out ∧
      out (deadline front width+L-1) := by
  let signs := full (b+f+1)
  let src : Source := fun i => if i=front-1 then signs else []
  let last := deadline front width - 1
  have p : restricted b f front src := by
    refine ⟨[],by simp,?_⟩
    intro t h;exact ⟨[],by simp,by simp [src,show t≠front-1 by omega]⟩
  refine ⟨src,fun _ _ => true,fun j => j=last+L,p,?_,?_⟩
  · rintro j rfl
    refine ⟨last,[signs],by omega,Nat.le_refl _,?_,?_⟩
    · intro row m
      have e : row=signs := by simpa using m
      unfold last deadline
      exact ⟨front-1,by omega,by omega,by simp [src,e]⟩
    · exact (Bool.and_eq_true ..).mpr ⟨rfl,useful (by omega)⟩
  unfold last deadline;omega

-- No bound on honest awareness (e.g. lost stop messages) leaves an
-- identical healthy transcript at any time. There is no finite deadline
-- for a rule required to continue accepting the healthy transcript.
theorem lostStop (b f width : Nat) (wide : 0<width) :
    ∃ src, ∀ t, ∃ x, fresh width t src x ∧ allow b f x=true := by
  let signs := full (b+f+1)
  refine ⟨fun _ => signs,fun t => ⟨[signs],?_,useful (by omega)⟩⟩
  intro r h;have eq : r=signs := by simpa using h
  exact ⟨t,Nat.le_refl _,by omega,eq ▸ List.Subset.refl _⟩

theorem delayIndistinguishable {O : Type} (see : Nat → Bool → O)
    (same : ∀ n, see n true=see n false) (keep : Nat → O → Prop)
    (normal : ∀ n, keep n (see n false)) :
    ¬∃ cutoff, ∀ n, cutoff≤n → ¬keep n (see n true) := by
  rintro ⟨d,h⟩
  exact h d (Nat.le_refl _) (by rw [same];apply normal)

-- A real improvement is not defined by this counter. It shows only
-- that service is not vacuous: a fresh sequence of requests can pass.
def served (b f : Nat) (v : Proposal) (ys : Nat → Log) : Nat → Nat
  | 0 => 0
  | t+1 => served b f v ys t + (passes b f v t (ys t)).toNat

theorem progress (b f width n : Nat) (wide : 0<width) (enough : b+f<n) :
    ∃ src v ys, (∀ t, fresh width t src (ys t)) ∧
      ∀ t, served b f v ys t=t := by
  refine ⟨fun _ => full n,fun _ _ => true,fun _ => [full n],?_,?_⟩
  · intro t r h
    have eq : r=full n := by simpa using h
    exact ⟨t,Nat.le_refl _,by omega,eq ▸ List.Subset.refl _⟩
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [served,ih,passes,useful enough]

-- An evidence deadline does not revoke an irreversible queue.
theorem sunk (a : Sink.State) (m : Nat) (h : 0<a.pending) :
    0<Sink.emitted (Sink.veto a) m := by rw [(Sink.order a m).1];exact h
end OnlineWindow
