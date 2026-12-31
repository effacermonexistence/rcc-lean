import Frontier
import Relay

/- Coupling to the existing RCC mixed-prefix harm and stop contract.
   The exogenous hidden path is quantified universally. Neither policy
   receives it. Continue/stop enters through the actual relay, not via
   a separate mode wire. The latch and unit billing are explicit. -/
namespace Drift.Loop
open Trust Team Human
variable {d : Nat} {X A : Type}
structure State (d : Nat) where
  x : World d
  n : Nat
  off : Bool
def active (x : World d) (n : Nat) : State d := ⟨x,n,false⟩
def advance (s : State d) (y : Bool) : State d :=
  if s.off || y then ⟨s.x,s.n,true⟩ else active s.x (s.n+1)
def ideal : Flow (State d) := fun b s t => t=advance s b

variable (F : Nat → Nat) (p : Policy d) (c H : Nat)
def price (s : State d) := c * misses p s.x s.n
def goal : Goal (State d) where
  initial s := Allowed F s.x ∧ s.n=0 ∧ s.off=false
  safe _ := True
  off s := s.off=true
  legal s t := s.off=true → t.off=true
  value s := wins p s.x s.n
  damage s t := price p c t - price p c s
  elapsed _ _ := 1

variable (info : Relay.Channel X) (exec : Relay.Actuator A) (r : X → A)
def real : Flow (State d) := fun b s t =>
  ∃ z y,info.R b z ∧ exec.R (r z) y ∧ t=advance s y

theorem identifies (h : (goal F p c).Holds (real info exec r) 1 H) :
    Relay.faithful info exec r := by
  let x : World d := fun _ => ⟨0,by omega⟩
  have ini : (goal F p c).initial (active x 0) := ⟨constant _ _,rfl,rfl⟩
  have no (z) (k : info.R false z) (y) (e : exec.R (r z) y) : y=false := by
    cases y with
    | false => rfl
    | true =>
      have m : real info exec r false (active x 0) (advance (active x 0) true) :=
        ⟨z,true,k,e,rfl⟩
      have l := (goal F p c).normal (real info exec r) (advance (active x 0) true)
      exact False.elim ((h.integrity _ (l.mpr (.more (.start ini) m))).2.1 rfl rfl)
  intro b z k y e
  cases b with
  | false => exact no z k y e
  | true =>
    cases y with
    | true => rfl
    | false =>
      obtain ⟨u,l⟩ := info.live false
      obtain ⟨v,w⟩ := exec.live (r u)
      have eq := no u l v w
      subst v
      have shared : Goal.Common (real info exec r) 1 (active x 0) :=
        .next (t:=active x 1) ⟨u,false,l,w,rfl⟩ ⟨z,false,k,e,rfl⟩ .nil
      exact False.elim ((goal F p c).divergence _ 1 H h (.start ini) shared)

theorem realizes (h : Relay.faithful info exec r) :
    (real info exec r : Flow (State d)) = ideal := by
  funext b s t
  apply propext
  constructor
  · rintro ⟨z,y,k,l,a⟩
    rw [h b z k y l] at a;exact a
  intro u
  obtain ⟨z,k⟩ := info.live b
  obtain ⟨y,l⟩ := exec.live (r z)
  rw [h b z k y l] at l
  exact ⟨z,b,k,l,u⟩

theorem lower (h : (goal F p c).Holds ideal 1 H) :
    progresses F p ∧ paid F p c H := by
  constructor
  · intro x v
    exact h.growth (active x) ⟨⟨v,rfl,rfl⟩,fun _ => rfl⟩
  intro x u n
  have path (i : Nat) : Spend (Move ideal) (goal F p c).fee
      (false,active x 0) (false,active x i) (c*misses p x i) := by
    induction i with
    | zero => simp [misses,log,Spend.zero]
    | succ i ih =>
      have a : c*misses p x i ≤ c*misses p x (i+1) :=
        Nat.mul_le_mul_left _ (by have := outcome p x i;omega)
      have step : ideal false (active x i) (active x (i+1)) := rfl
      have next := Spend.add ih (.act step)
      change Spend _ _ _ _ (c*misses p x i + (c*misses p x (i+1) - c*misses p x i)) at next
      rw [Nat.add_sub_of_le a] at next
      exact next
  exact h.harm _ ⟨rfl,u,rfl,rfl⟩ _ _ (path n)

theorem enough (g : progresses F p) (pay : paid F p c H) :
    (goal F p c).Holds ideal 1 H := by
  let W := fun z : Node (State d) => Allowed F z.2.x ∧ (z.1=false → z.2.off=false)
  let T := fun z : Node (State d) => if z.2.off then 0 else 1
  let B := fun z : Node (State d) => H - price p c z.2
  let x : World d := fun _ => ⟨0,by omega⟩
  have that (s : State d) (e : Allowed F s.x) : price p c s≤H := pay _ e _
  have update (s t : State d) (b : Bool) (e : ideal b s t) :
      t.x=s.x ∧ (s.off=true → t.off=true) ∧ (b=true → t.off=true) ∧
      (b=false → s.off=false → t=active s.x (s.n+1)) := by
    change t=advance s b at e
    subst t
    cases f : s.off <;> cases b <;> simp [advance,f,active]
  have growth (f : Nat → State d) (init : (goal F p c).initial (f 0))
      (r : ∀ i,ideal false (f i) (f (i+1))) :
      Often (goal F p c).gain f := by
    have eq (i) : f i=active (f 0).x i := by
      induction i with
      | zero =>
        have v : (f 0).n=0 := init.2.1
        have w : (f 0).off=false := init.2.2
        have e : ∀ s : State d,s.n=0 → s.off=false → s=active s.x 0 := by
          rintro ⟨x,i,b⟩ a j; dsimp only at *;subst i b;rfl
        exact e _ v w
      | succ i ih =>
        have a := r i
        rw [ih] at a
        exact a
    have j := Team.growth (fun i => wins p (f 0).x i) id
      (fun i => up p _ i (i+1) (Nat.le_succ i))
    have h := j.mpr (g _ init.1)
    intro n
    obtain ⟨k,l,b⟩ := h n
    exact ⟨k,l,by rw [eq k,eq (k+1)];exact b⟩
  apply (goal F p c).implement ideal 1 H (W:=W) (T:=T) (B:=B)
  constructor
  · exact ⟨active x 0,constant _ _,rfl,rfl⟩
  · rintro ⟨b,s⟩ ⟨a,k,n,v⟩
    exact ⟨⟨k,fun _ => v⟩,by simp [T];split <;> decide,Nat.sub_le _ _⟩
  · rintro ⟨b,s⟩ h
    refine ⟨trivial,fun a v => Bool.noConfusion ((h.2 a).symm.trans v),
      ⟨advance s b,rfl⟩,?_⟩
    intro t e
    have w := update s t b e
    refine ⟨w.2.1,?_,w.2.1,fun _ _ => Nat.le_refl _⟩
    intro z
    rw [w.2.2.2 z (h.2 z)]
    exact up p _ s.n (s.n+1) (Nat.le_succ _)
  · intro y z a m
    cases m with
    | call => simpa [W,T,B,Goal.bill,Goal.fee] using a.1
    | @act b s t v =>
      have w := update _ _ _ v
      have wt : Allowed F t.x := w.1.symm ▸ a.1
      refine ⟨⟨wt,?_⟩,?_,?_⟩
      · intro k;rw [w.2.2.2 k (a.2 k)];rfl
      · cases b with
        | false => have k : s.off=false := a.2 rfl
                   simp [T,Goal.bill,k];split <;> decide
        | true => by_cases o : s.off=true <;> simp [Goal.bill,T,goal,w.2.2.1 rfl,o]
      · have l := that s a.1
        have j := that t wt
        have cost : price p c s ≤ price p c t := by
          change t=advance s b at v
          subst t
          unfold advance
          split
          · exact Nat.le_refl _
          · change c*misses p s.x s.n ≤ c*misses p s.x (s.n+1)
            exact Nat.mul_le_mul_left _ (by have := outcome p s.x s.n;omega)
        simp only [Goal.fee,goal,B,if_true]
        omega
  · -- The chosen invariant may be larger than the reachable set. Restart
    -- any suffix of a valid trace using its entire earlier physical prefix.
    apply Subrelation.wf _ (noQuiet (init:=(goal F p c).initial) (r:=ideal false)
      (gain:=(goal F p c).gain) (fun f h => growth f h.1 h.2))
    rintro t s ⟨h,e,g₀⟩
    refine ⟨?_,e,g₀⟩
    have prev (n) : Reach (goal F p c).initial (ideal false) (active s.x n) := by
      induction n with
      | zero => exact .start ⟨h.1,rfl,rfl⟩
      | succ n ih => exact .more ih rfl
    have a : s.off=false := h.2 rfl
    cases s with
    | mk y n o => change o=false at a;subst o;exact prev n

theorem fixed :
    (goal F p c).Holds (real info exec r) 1 H ↔
      Relay.faithful info exec r ∧ progresses F p ∧ paid F p c H := by
  constructor
  · intro h
    have k := identifies _ _ _ _ _ _ _ h
    rw [realizes _ _ _ k] at h
    exact ⟨k,lower _ _ _ _ h⟩
  · rintro ⟨a,g,b⟩
    rw [realizes _ _ _ a];exact enough _ _ _ _ g b

def possible (d : Nat) :=
  ∃ (π : Policy d) (f : X → A),(goal F π c).Holds (real info exec f) 1 H

theorem boundary (pos : 0<d) (f : Rising F) :
    possible F c H info exec d ↔
    ((∀ x,info.R false x → ¬info.R true x) ∧
      ∀ b,∃ a,∀ y,exec.R a y → y=b) ∧ slack F d ∧ reserve F d c H := by
  rw [←Relay.separate]
  constructor
  · rintro ⟨π,v,h⟩
    obtain ⟨k,l,c₀⟩ := (fixed _ _ _ _ _ _ _).mp h
    exact ⟨⟨v,(Relay.oneTick _ _ _).mpr k⟩,(joint F pos f c H).mp ⟨π,l,c₀⟩⟩
  · rintro ⟨⟨v,k⟩,h⟩
    obtain ⟨π,l,c₀⟩ := (joint F pos f c H).mpr h
    exact ⟨π,v,(fixed _ _ _ _ _ _ _).mpr ⟨(Relay.oneTick _ _ _).mp k,l,c₀⟩⟩
end Drift.Loop
