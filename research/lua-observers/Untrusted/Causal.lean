import Std
namespace RCCGeneral
-- States are public information states. Outcomes are observable responses.
structure Game (S A O : Type) where
  safe : S → A → Prop
  possible : S → A → O → Prop
  next : S → A → O → S
  gain : S → A → O → Prop

variable {S A O : Type} (G : Game S A O)

structure Policy (M : Type) where
  view : M → S
  act : M → A
  legal : ∀ m, G.safe (view m) (act m)
  live : ∀ m, ∃ o, G.possible (view m) (act m) o
  move : ∀ m o, G.possible (view m) (act m) o → M
  correct : ∀ m o h, view (move m o h) = G.next (view m) (act m) o

variable {G} {M : Type}
def Quiet (p : Policy G M) (y x : M) : Prop :=
  ∃ o h, y = p.move x o h ∧ ¬G.gain (p.view x) (p.act x) o

def Wins (G : Game S A O) (s : S) : Prop :=
  ∃ (M : Type) (p : Policy G M) (x : M), p.view x = s ∧ WellFounded (Quiet p)

-- A plan branches after the action, with no recursive obligation past first gain.
inductive Plan (G : Game S A O) (W : S → Prop) : S → Type where
| step {s} (a : A) (ok : G.safe s a) (live : ∃ o, G.possible s a o)
    (hit : ∀ o, G.possible s a o → G.gain s a o → W (G.next s a o))
    (rest : ∀ o, G.possible s a o → ¬G.gain s a o → Plan G W (G.next s a o)) :
    Plan G W s

def Region (G : Game S A O) (s : S) : Prop :=
  ∃ W : S → Prop, W s ∧ ∀ z, W z → Nonempty (Plan G W z)

theorem extract (s : S) : Wins G s → Region G s := by
  rintro ⟨M,p,x,hx,wf⟩
  let W := fun s => ∃ x, p.view x = s
  refine ⟨W, ⟨x,hx⟩, ?_⟩
  rintro z ⟨m,rfl⟩
  induction m using wf.induction with
  | h m ih =>
    refine ⟨.step (p.act m) (p.legal m) (p.live m) (fun o h _ => ⟨_,p.correct m o h⟩) ?_⟩
    intro o h n
    exact Classical.choice (p.correct m o h ▸ ih (p.move m o h) ⟨o,h,rfl,n⟩ :
      Nonempty (Plan G W (G.next (p.view m) (p.act m) o)))

variable {W : S → Prop}
abbrev Mem (G : Game S A O) (W : S → Prop) := Σ s, Plan G W s

def action : Mem G W → A
  | ⟨_,.step a _ _ _ _⟩ => a

open Classical in
noncomputable def advance (pick : ∀ z, W z → Plan G W z) :
    ∀ x : Mem G W, ∀ o, G.possible x.1 (action x) o → Mem G W
  | ⟨s,.step a _ _ hit rest⟩, o, h =>
    ⟨G.next s a o, if hg : G.gain s a o then pick _ (hit o h hg) else rest o h hg⟩

noncomputable def build (pick : ∀ z, W z → Plan G W z) : Policy G (Mem G W) where
  view := Sigma.fst
  act := action
  legal := by rintro ⟨s,⟨a,l,_,_,_⟩⟩; exact l
  live := by rintro ⟨s,⟨a,_,l,_,_⟩⟩; exact l
  move := advance pick
  correct := by rintro ⟨s,⟨a,_,_,_,_⟩⟩ o h; rfl

theorem realize (s : S) : Region G s → Wins G s := by
  rintro ⟨W,hs,all⟩
  let pick := fun z hz => Classical.choice (all z hz)
  refine ⟨Mem G W, build pick, ⟨s,pick s hs⟩,rfl,⟨?_⟩⟩
  rintro ⟨z,t⟩
  induction t with
  | @step s a ok live hit rest ih =>
    constructor
    rintro y ⟨o,h,rfl,n⟩
    change ¬G.gain s a o at n
    simp only [build,advance,dif_neg n]
    exact ih o h n

theorem causalIff (G : Game S A O) (s : S) : Wins G s ↔ Region G s :=
  ⟨extract s,realize s⟩

-- No infinite quiet run from any controller state, and conversely.
def Silent (p : Policy G M) (f : Nat → M) := ∀ i, Quiet p (f (i+1)) (f i)
theorem noStall (p : Policy G M) :
    WellFounded (Quiet p) ↔ ¬∃ f, Silent p f := by
  constructor
  · rintro wf ⟨f,hf⟩
    have stop : ∀ x, ∀ i, f i = x → False := by
      intro x
      induction x using wf.induction with
      | h x ih =>
        intro i e
        subst x
        exact ih _ (hf i) (i+1) rfl
    exact stop _ 0 rfl
  · intro h
    constructor
    intro x
    apply Classical.byContradiction
    intro hx
    let Bad := {x : M // ¬Acc (Quiet p) x}
    have down : ∀ b : Bad, ∃ c : Bad, Quiet p c.val b.val := by
      intro b
      apply Classical.byContradiction
      intro hn
      apply b.property
      constructor
      intro y edge
      exact Classical.byContradiction fun bad => hn ⟨⟨y,bad⟩,edge⟩
    let f : Nat → Bad := Nat.rec ⟨x,hx⟩ (fun _ b => Classical.choose (down b))
    exact h ⟨fun i => (f i).val,fun i => Classical.choose_spec (down (f i))⟩

theorem perpetual (G : Game S A O) (s : S) :
    (∃ (M : Type) (p : Policy G M) (x : M), p.view x = s ∧ ¬∃ f, Silent p f)
    ↔ Region G s := by
  simp only [← noStall]
  exact causalIff G s

-- At a public history h, all compatible worlds require the same choice.
theorem commonAction {H X : Type} (possible : H → X → Prop)
    (good : H → X → A → Prop) :
    (∃ act : H → A, ∀ h x, possible h x → good h x (act h)) ↔
    (∀ h, ∃ a, ∀ x, possible h x → good h x a) := by
  constructor
  · rintro ⟨f,t⟩ h
    exact ⟨f h,t h⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

-- Two worlds with identical current observations. Revealing the bit after
-- commitment cannot repair the decision. Revealing before makes it feasible.
theorem orderMatters :
    (∀ x : Bool, ∃ a : Bool, a = x) ∧
    (¬∃ a : Bool, ∀ x : Bool, a = x) ∧
    (∃ f : Bool → Bool, ∀ x, f x = x) := by
  refine ⟨fun x => ⟨x,rfl⟩,?_,⟨id,fun _ => rfl⟩⟩
  rintro ⟨a,h⟩
  have : false = true := (h false).symm.trans (h true)
  contradiction

def waitGame : Game Unit Unit Unit where
  safe := fun _ _ => True
  possible := fun _ _ _ => True
  next := fun _ _ _ => ()
  gain := fun _ _ _ => False

theorem safeStall : (∀ s, ∃ a, waitGame.safe s a) ∧ ¬Wins waitGame () := by
  refine ⟨fun _ => ⟨(),trivial⟩, ?_⟩
  rintro ⟨M,p,x,_,wf⟩
  let f : Nat → M := Nat.rec x (fun _ y => p.move y () trivial)
  exact (noStall p).mp wf ⟨f,fun _ => ⟨(),trivial,rfl,fun h => h⟩⟩

-- An adversary may choose an arbitrary finite countdown after each gain.
def clock : Game Nat Unit Nat where
  safe := fun _ _ => True
  possible := fun _ _ _ => True
  next := fun s _ o => if s=0 then o else s-1
  gain := fun s _ _ => s=0

def countdown : Policy clock Nat where
  view := id
  act := fun _ => ()
  legal := fun _ => trivial
  live := fun _ => ⟨0,trivial⟩
  move := fun s o _ => clock.next s () o
  correct := fun _ _ _ => rfl

theorem clockWins : Wins clock 0 := by
  refine ⟨Nat,countdown,0,rfl,⟨?_⟩⟩
  intro n
  induction n with
  | zero =>
    constructor
    rintro y ⟨o,h,_,neg⟩
    exact False.elim (neg rfl)
  | succ k ih =>
    constructor
    rintro y ⟨o,h,rfl,_⟩
    exact ih

theorem arbitraryDelay (n : Nat) :
    countdown.move 0 n trivial = n ∧
    ∀ i, i < n → Quiet countdown (n-(i+1)) (n-i) := by
  refine ⟨rfl,?_⟩
  intro i hi
  refine ⟨0,trivial,?_,?_⟩
  · change n-(i+1) = if n-i=0 then 0 else n-i-1
    split <;> omega
  · change ¬ (n-i=0)
    omega

#print axioms perpetual
#print axioms commonAction
#print axioms orderMatters
#print axioms safeStall
#print axioms clockWins
#print axioms arbitraryDelay
end RCCGeneral

namespace RCCGeneral
-- A hidden finite fuel is chosen once. A visible wait prefix of any
-- finite length is possible, yet the infinite all-wait trace is spurious.
theorem noUniformLift :
    (∀ h : Nat, ∃ fuel : Nat, ∀ i : Nat, i < h → i < fuel) ∧
    ¬(∃ fuel : Nat, ∀ i : Nat, i < fuel) := by
  refine ⟨fun h => ⟨h,fun _ h' => h'⟩,?_⟩
  rintro ⟨f,h⟩
  exact Nat.lt_irrefl _ (h f)
#print axioms noUniformLift
end RCCGeneral
