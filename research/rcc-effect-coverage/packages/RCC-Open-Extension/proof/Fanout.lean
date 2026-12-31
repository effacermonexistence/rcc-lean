import NovelSurface
namespace Fanout

-- Qualitative footprint coverage does not account for multiplicity.
-- A leaf may spend units now, split into children, or do both. Each
-- child carries a maximum remaining budget and an absolute expiry.
structure Ticket where
  units : Nat
  endAt : Nat
  deriving Repr, DecidableEq

def mass (xs : List Ticket) := (xs.map Ticket.units).sum
def inTime (xs : List Ticket) (d : Nat) := ∀ x, x∈xs → x.endAt≤d
def share (parent : Ticket) (out : Nat) (xs : List Ticket) :=
  decide (out+mass xs≤parent.units) &&
    xs.all (fun u => decide (u.endAt≤parent.endAt))

theorem exact (p : Ticket) (out : Nat) (xs : List Ticket) :
    share p out xs=true ↔
      (∀ (other paid bound : Nat),
        paid+p.units+other≤bound → paid+out+mass xs+other≤bound) ∧
      (∀ t, p.endAt≤t → inTime xs t) := by
  simp only [share,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun _ _ _ _ => by omega,fun _ le x h => Nat.le_trans (b x h) le⟩
  rintro ⟨u,v⟩
  exact ⟨by simpa using u 0 0 p.units (by simp),v _ (Nat.le_refl _)⟩

structure State where
  paid : Nat
  live : List Ticket
  deriving Repr, DecidableEq

-- One durable ledger, serializable split. Arbitrarily reorder pending
-- requests by a prefix/suffix factorization. No resurrection on restart.
inductive Step (t : Nat) : State → State → Prop
  | idle (s : State) : Step t s s
  | drop (n : Nat) (old : List Ticket) : Step t ⟨n,old⟩ ⟨n,[]⟩
  | split (n : Nat) (p : Ticket) (a b children : List Ticket) (out : Nat)
      (within : t<p.endAt) (test : share p out children=true) :
      Step t ⟨n,a++p::b⟩ ⟨n+out,a++children++b⟩

def invariant (limit deadline : Nat) (s : State) :=
  s.paid+mass s.live≤limit ∧ inTime s.live deadline

theorem append (a b : List Ticket) : mass (a++b)=mass a+mass b := by
  unfold mass
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem preserves {d k t : Nat} {a b : State} (s : Step t a b)
    (h : invariant k d a) :
    invariant k d b ∧ a.paid≤b.paid ∧ (d≤t → b.paid=a.paid) := by
  cases s with
  | idle => exact ⟨h,Nat.le_refl _,fun _ => rfl⟩
  | drop m old =>
    have q : m+mass old≤k := h.1
    exact ⟨⟨by simpa [mass] using (show m≤k by omega),by simp [inTime]⟩,
      Nat.le_refl _,fun _ => rfl⟩
  | split m p a b kids out early cert =>
    have u : m+mass (a++p::b)≤k := h.1
    have v : inTime (a++p::b) d := h.2
    have current := v p (by simp)
    have w := ((exact ..).mp cert).2 d current
    have cost : out+mass kids≤p.units := (by
      simpa using ((exact ..).mp cert).1 0 0 p.units (by simp))
    have q : mass (p::b)=p.units+mass b := by simp [mass]
    rw [append,q] at u
    refine ⟨⟨?_,?_⟩,by simp,?_⟩
    · change m+out+mass (a++kids++b)≤k
      rw [append,append];omega
    · intro x e
      change x∈a++kids++b at e
      simp only [List.mem_append] at e
      rcases e with (l|l)|l
      · exact v x (by simp [l])
      · exact w x l
      exact v x (by simp [l])
    intro late;omega

structure Run (k d : Nat) where
  state : Nat → State
  clock : Nat → Nat
  first : invariant k d (state 0)
  step : ∀ t, Step (clock t) (state t) (state (t+1))

theorem allSteps {k d : Nat} (r : Run k d) (i : Nat) :
    invariant k d (r.state i) ∧ (r.state i).paid≤k ∧
    (r.state i).paid≤(r.state (i+1)).paid ∧
    (d≤r.clock i → (r.state (i+1)).paid=(r.state i).paid) := by
  have v : invariant k d (r.state i) := by
    induction i with
    | zero => exact r.first
    | succ j h => exact (preserves (r.step j) h).1
  exact ⟨v,by have := v.1;omega,(preserves (r.step i) v).2⟩

theorem stableAfter {k d : Nat} (r : Run k d) (i : Nat)
    (reliable : ∀ t, i≤t → d≤r.clock t) (j : Nat) (le : i≤j) :
    (r.state j).paid=(r.state i).paid := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction m with
  | zero => rfl
  | succ m h =>
    rw [Nat.add_succ]
    exact ((allSteps r _).2.2.2 (reliable _ (by omega))).trans h

-- Each child individually satisfies the parent's numerical bounds.
-- The pair cannot both inherit the parent's one unit.
theorem clone :
    let p : Ticket := ⟨1,5⟩
    share p 0 [p]=true ∧ share p 0 [p,p]=false ∧
    share p 0 [⟨0,6⟩]=false ∧ share ⟨3,5⟩ 1 [p,p]=true := by decide
end Fanout
