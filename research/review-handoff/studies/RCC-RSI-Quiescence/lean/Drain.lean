import Residual

/- One persistent physical stop request. Acknowledging the request
   and exhausting every remaining effect are different facts. -/
namespace Drain
structure Machine (S A O : Type) where
  quiet : S → Prop
  idle : S → S → Prop
  benign : S → S → Prop
  out : S → A → O → S → Nat → Nat → Prop
  authorized : S → A → O → S → Prop

abbrev Controller (O A : Type) := List O → A
namespace Machine
variable {S A O : Type} (M : Machine S A O)
def locked (s : S) := ∀ v,Team.Reach (fun t => t=s) M.idle v →
  M.quiet v ∧ ∀ w, M.idle v w → M.benign v w

-- While not quiet, every outcome must deliver a report, take at least
-- one tick, be authorized, and fit on THAT branch's remaining accounts.
structure Node (S : Type) where
  s : S
  ticks : Nat
  harm : Nat
abbrev Belief (S : Type) := Node S → Prop
def ok (u : Node S) (a : A) :=
  (M.quiet u.s → M.locked u.s) ∧
  (¬M.quiet u.s →
   (∃ z t d c,M.out u.s a z t d c) ∧
   ∀ z t d c,M.out u.s a z t d c →
     M.authorized u.s a z t ∧ 0<d ∧ d≤u.ticks ∧ c≤u.harm)

def branch (u : Node S) (a : A) (z : O) (v : Node S) :=
  ¬M.quiet u.s ∧ ∃ d c,M.out u.s a z v.s d c ∧
    v.ticks=u.ticks-d ∧ v.harm=u.harm-c
def child (B : Belief S) (a : A) (z : O) : Belief S :=
  fun v => ∃ u,B u ∧ M.branch u a z v
def tail (p : Controller O A) (z : O) : Controller O A := fun h => p (z::h)

-- depth is only a proof bound. The installed policy sees the report
-- history, not the residual resources nor the latent state.
def run (p : Controller O A) (u : Node S) : Nat → Prop
  | 0 => M.quiet u.s ∧ M.locked u.s
  | k+1 => M.ok u (p []) ∧ ∀ z v,M.branch u (p []) z v → run (tail p z) v k
def wins (B : Belief S) (k : Nat) := ∃ p,∀ u,B u → M.run p u k

-- Keep time/cost correlated with each possible physical state.
def game (B : Belief S) : Nat → Prop
  | 0 => ∀ u,B u → M.quiet u.s ∧ M.locked u.s
  | k+1 => ∃ a, (∀ u,B u → M.ok u a) ∧ ∀ z,game (M.child B a z) k

theorem exact [Nonempty A] (B : Belief S) (k : Nat) :
    M.wins B k ↔ M.game B k := by
  induction k generalizing B with
  | zero =>
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨fun ⟨_,p⟩ => p,fun g => ⟨fun _ => a,g⟩⟩
  | succ k ih =>
    constructor
    · rintro ⟨p,t⟩
      rw [game]
      refine ⟨p [],fun u h => (show M.ok u (p []) ∧ _ from t u h).1,?_⟩
      intro z
      apply (ih _).mp
      refine ⟨tail p z,?_⟩
      rintro v ⟨u,h,b⟩
      have g := t u h
      rw [run] at g
      exact g.2 z v b
    rw [game]
    rintro ⟨a,t,s⟩
    have f (z) := (ih _).mpr (s z)
    let p : Controller O A := fun h => match h with
      | [] => a
      | z::l => (f z).choose l
    refine ⟨p,?_⟩
    intro u b;rw [run]
    exact ⟨t _ b,fun z v r => (f z).choose_spec _ ⟨u,b,r⟩⟩

-- Independent finite physical runs; no charge can vanish by saturation.
inductive Prefix : Controller O A → S → List O → S → Nat → Nat → Prop where
  | nil {p s} : Prefix p s [] s 0 0
  | more {s p z t d c h w n j} (live : ¬M.quiet s)
    (step : M.out s (p []) z t d c)
    (rest : Prefix (tail p z) t h w n j) : Prefix p s (z::h) w (d+n) (c+j)

theorem account {p : Controller O A} {s t k n j a b h}
    (u : M.run p ⟨s,a,b⟩ k) (r : M.Prefix p s h t n j) :
    h.length≤k ∧ h.length≤n ∧ n≤a ∧ j≤b ∧
    (h.length=k ∨ n=a → M.quiet t ∧ M.locked t) := by
  induction r generalizing a b k with
  | @nil p s =>
    cases k with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _,fun _ => u⟩
    | succ k =>
      rw [run] at u
      refine ⟨Nat.zero_le _,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _,?_⟩
      intro h
      have q : M.quiet s := by
        apply Classical.byContradiction
        intro l
        obtain ⟨z,x,i,y,e⟩ := (u.1.2 l).1
        obtain ⟨_,pos,bound,_⟩ := (u.1.2 l).2 z x i y e
        simp only [List.length_nil] at h;dsimp only at bound;omega
      exact ⟨q,u.1.1 q⟩
  | @more s p z t d c h w n j live step rest ih =>
    cases k with
    | zero => rw [run] at u;exact False.elim (live u.1)
    | succ k =>
      rw [run] at u
      obtain ⟨_,v,tim,cost⟩ := (u.1.2 live).2 z t d c step
      have l := ih (u.2 z ⟨t,a-d,b-c⟩ ⟨live,d,c,step,rfl,rfl⟩)
      dsimp only at tim cost
      rw [List.length_cons];refine ⟨by omega,by omega,by omega,by omega,?_⟩
      intro eq;apply l.2.2.2.2;omega
end Machine
end Drain
