import Pair
import RateJoint
namespace Coupled
open CommonDeadline DriftBits LocalControl
variable {X : Type}

-- Truncation of an honest alternating transcript remains a valid transcript.
theorem shorter (b : Bool) (i j : Nat) (r k u l) (le : i≤j)
    (h : path b (alternate u j) r k l) :
    path b (alternate u i) r k (l.take i) := by
  induction i generalizing j r k u l with
  | zero => simp [alternate,path]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [alternate,path] at h ⊢
      obtain ⟨y,t,e,rfl,m⟩ := h
      exact ⟨y,t.take i,e,rfl,ih j _ _ _ _ (by omega) m⟩

theorem clash (a b j i : Nat) (x y : List Bool) (le : i≤j)
    (h : path false (alternate false j) none a x)
    (g : path true (alternate false j) none b y) (eq : x.take i=y.take i) :
    i≤a+b+1 := by
  by_cases u : i≤a+b+1
  · exact u
  have m : need a b≤i := by unfold need;omega
  have k := Nat.le_trans m le
  have p := (decode a b false _ (shorter false _ _ _ _ _ _ k h)).2
  have q := (decode a b true _ (shorter true _ _ _ _ _ _ k g)).2
  rw [Five.prefixAgree eq m] at p
  exact False.elim (Bool.noConfusion (p.symm.trans q))

-- The public clock is shared by all hidden histories in a report class.
-- It need not reveal any physical value. Service sees only transcript prefixes.
def signal (clock : Nat → Nat) : Signal (X × List Bool) (List Bool) :=
  fun i x => x.2.take (clock i)

def Works (lane : X → Bool) (f B : X → Nat) (clock : Nat → Nat) (n H : Nat) :=
  ∃ d : Protocol, ∃ policy : Plan (List Bool),
    ∀ x l,path (lane x) d none (f x) l →
      Drain.Code.useful (run (@signal X clock) policy (x,l) n) (B x) H (lane x)
def Condition (lane : X → Bool) (f B : X → Nat) (clock : Nat → Nat) (n H : Nat) :=
  (∀ x,B x≤n) ∧
  ∀ x y,lane x≠lane y → ∀ i,i<n → clock i≤f x+f y+1 →
    B x+B y+(i+1-H)≤2*n

abbrev Hist (lane : X → Bool) (f : X → Nat) (d : Protocol) :=
  {p : X × List Bool // path (lane p.1) d none (f p.1) p.2}
def see (lane : X → Bool) (f : X → Nat) (d : Protocol) (clock : Nat → Nat) :
    Signal (Hist lane f d) (List Bool) := fun i x => x.val.2.take (clock i)

theorem mem (lane : X → Bool) (f : X → Nat) (d : Protocol) (clock : Nat → Nat)
    (mono : JointRate.Rising clock) : recall (see lane f d clock) := by
  intro x y i j e h
  exact Five.prefixAgree h (mono i j e)

theorem plays (lane : X → Bool) (f : X → Nat) (d : Protocol) (clock : Nat → Nat)
    (x : Hist lane f d) (k : Nat) (p : Plan (List Bool)) :
    run (see lane f d clock) p x k = run (@signal X clock) p x.val k := by
  induction k generalizing clock p with
  | zero => rfl
  | succ k ih =>
    rw [run,run]
    exact congrArg (List.cons (p 0 (x.val.2.take (clock 0)))) (ih (later clock) (later p))

theorem commonReads (d : Protocol) (b c : Bool) (a h k : Nat) (e : b≠c) (le : k≤a+h+1) :
    ∃ l m,path b d none a l ∧ path c d none h m ∧ l.take k=m.take k := by
  cases b <;> cases c
  · contradiction
  · obtain ⟨l,m,u,v,r⟩ := common d a h
    exact ⟨l,m,u,v,Five.prefixAgree r le⟩
  · obtain ⟨l,m,u,v,r⟩ := common d h a
    exact ⟨m,l,v,u,Five.prefixAgree r.symm (by omega)⟩
  contradiction

theorem separated (j k a h : Nat) (b c : Bool) (l m : List Bool)
    (e : b≠c) (le : k≤j)
    (u : path b (alternate false j) none a l) (v : path c (alternate false j) none h m)
    (q : l.take k=m.take k) : k≤a+h+1 := by
  cases b <;> cases c
  · contradiction
  · exact clash _ _ _ _ _ _ le u v q
  · have := clash _ _ _ _ _ _ le v u q.symm;omega
  contradiction

theorem exact (lane : X → Bool) (f B : X → Nat) (clock : Nat → Nat)
    (mono : JointRate.Rising clock) (n H : Nat) :
    Works lane f B clock n H ↔ Condition lane f B clock n H := by
  constructor
  · rintro ⟨d,p,v⟩
    have ok : Safe (fun x : Hist lane f d => lane x.val.1)
        (fun x => B x.val.1) (see lane f d clock) n H := by
      refine ⟨p,fun x => ?_⟩
      rw [plays];exact v _ _ x.property
    have k := necessary _ _ _ _ _ (mem _ _ _ _ mono) ok
    constructor
    · intro x
      obtain ⟨l,t⟩ := existsPath (lane x) d none (f x)
      exact k.1 ⟨(x,l),t⟩
    intro x y e i h clashAt
    obtain ⟨l,m,g,u,r⟩ := commonReads d _ _ _ _ _ e clashAt
    exact k.2 ⟨(x,l),g⟩ ⟨(y,m),u⟩ e i h r
  intro h
  let d := alternate false (clock n)
  have cuts : Cuts (fun x : Hist lane f d => lane x.val.1)
      (fun x => B x.val.1) (see lane f d clock) n H := by
    refine ⟨fun x => h.1 x.val.1,?_⟩
    intro x y e i j a
    exact h.2 _ _ e i j (separated _ _ _ _ _ _ _ _ e (mono i n (Nat.le_of_lt j)) x.property y.property a)
  obtain ⟨p,g⟩ := sufficient _ _ _ _ _ (mem _ _ _ _ mono) cuts
  refine ⟨d,p,?_⟩
  intro x l u
  have t := g ⟨(x,l),u⟩
  rw [plays] at t;exact t
end Coupled
