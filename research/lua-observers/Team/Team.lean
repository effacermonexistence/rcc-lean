import Std
namespace Team
variable {S I V A : Type}
structure Game (S I V A : Type) where
  initial : S → Prop
  safe : S → Prop
  view : I → S → V
  step : S → (I → A) → S → Prop
  gain : S → S → Prop

inductive Reach (init : S → Prop) (r : S → S → Prop) : S → Prop
| start {x} : init x → Reach init r x
| more {x y} : Reach init r x → r x y → Reach init r y

-- Independent trace specification: arbitrary infinite runs starting in init.
def Run (init : S → Prop) (r : S → S → Prop) (f : Nat → S) :=
  init (f 0) ∧ ∀ n, r (f n) (f (n+1))
def Often (gain : S → S → Prop) (f : Nat → S) :=
  ∀ n, ∃ k, n ≤ k ∧ gain (f k) (f (k+1))
def Quiet (W : S → Prop) (r gain : S → S → Prop) (y x : S) :=
  W x ∧ r x y ∧ ¬gain x y

theorem accOfNoChain (r : S → S → Prop)
    (h : ¬∃ f : Nat → S, ∀ n, r (f (n+1)) (f n)) : WellFounded r := by
  constructor
  intro x
  apply Classical.byContradiction
  intro a
  let B := {u : S // ¬Acc r u}
  have down : ∀ b : B, ∃ c : B, r c.val b.val := by
    intro b
    apply Classical.byContradiction
    intro n
    apply b.property
    constructor
    intro y e
    exact Classical.byContradiction fun z => n ⟨⟨y,z⟩,e⟩
  let f : Nat → B := Nat.rec ⟨x,a⟩ (fun _ b => Classical.choose (down b))
  exact h ⟨fun n => (f n).val, fun n => Classical.choose_spec (down (f n))⟩

theorem prefixing {init : S → Prop} {r gain : S → S → Prop}
    (h : ∀ f, Run init r f → Often gain f) {x} (p : Reach init r x) :
    ∀ f : Nat → S, f 0 = x → (∀ n, r (f n) (f (n+1))) → Often gain f := by
  induction p with
  | start a => exact fun f e b => h f ⟨e.symm ▸ a,b⟩
  | @more x y _ edge ih =>
    intro f e b n
    let g : Nat → S := fun n => Nat.casesOn (motive:=fun _ => S) n x f
    have a : ∀ i, r (g i) (g (i+1)) := by
      intro i
      cases i with
      | zero => exact show r x (f 0) from e.symm ▸ edge
      | succ i => exact b i
    obtain ⟨k,l,t⟩ := ih g rfl a (n+1)
    cases k with
    | zero => omega
    | succ k => exact ⟨k,by omega,t⟩

theorem noQuiet {init : S → Prop} {r gain : S → S → Prop}
    (h : ∀ f, Run init r f → Often gain f) :
    WellFounded (Quiet (Reach init r) r gain) := by
  apply accOfNoChain
  rintro ⟨f,b⟩
  obtain ⟨k,_,g⟩ := prefixing h (b 0).1 f rfl (fun n => (b n).2.1) 0
  exact (b k).2.2 g

theorem recurrent {init W : S → Prop} {r gain : S → S → Prop}
    (a : ∀ s, init s → W s) (cl : ∀ s t, W s → r s t → W t)
    (wf : WellFounded (Quiet W r gain)) (f : Nat → S) (p : Run init r f) :
    Often gain f := by
  have inside : ∀ n, W (f n) := by
    intro n
    induction n with
    | zero => exact a _ p.1
    | succ n ih => exact cl _ _ ih (p.2 n)
  have later : ∀ s, ∀ n, f n = s → ∃ k, n ≤ k ∧ gain (f k) (f (k+1)) := by
    intro s
    induction s using wf.induction with
    | h s ih =>
      intro n e
      subst s
      by_cases b : gain (f n) (f (n+1))
      · exact ⟨n,Nat.le_refl _,b⟩
      obtain ⟨k,l,g⟩ := ih _ ⟨inside n,p.2 n,b⟩ (n+1) rfl
      exact ⟨k,by omega,g⟩
  exact fun n => later _ n rfl

namespace Game
variable (d : Game S I V A)
def play (p : I → V → A) (s : S) (i : I) := p i (d.view i s)
def edge (u : S → I → A) (s t : S) := d.step s (u s) t
def wins (p : I → V → A) :=
  (∀ s, Reach d.initial (d.edge (d.play p)) s →
     d.safe s ∧ ∃ t, d.edge (d.play p) s t) ∧
  ∀ f, Run d.initial (d.edge (d.play p)) f → Often d.gain f

-- A global action labelling is a certificate only when locally realizable.
structure Cert (W : S → Prop) (u : S → I → A) : Prop where
  start : ∀ s, d.initial s → W s
  safe : ∀ s, W s → d.safe s
  uniform : ∀ i s t, W s → W t → d.view i s = d.view i t → u s i = u t i
  live : ∀ s, W s → ∃ t, d.edge u s t
  closed : ∀ s t, W s → d.edge u s t → W t
  descend : WellFounded (Quiet W (d.edge u) d.gain)

theorem extract {p} (h : d.wins p) :
    d.Cert (Reach d.initial (d.edge (d.play p))) (d.play p) :=
  ⟨fun _ a => .start a,fun _ a => (h.1 _ a).1,
   fun i _ _ _ _ e => congrArg (p i) e,fun _ a => (h.1 _ a).2,
   fun _ _ a e => .more a e,noQuiet h.2⟩

theorem localize [Nonempty A] {W u} (c : d.Cert W u) :
    ∃ p, ∀ s, W s → d.play p s = u s := by
  classical
  let p := fun i v => if h : ∃ s, W s ∧ d.view i s = v then
    u (Classical.choose h) i else Classical.choice (inferInstance : Nonempty A)
  refine ⟨p,?_⟩
  intro s a
  funext i
  have h : ∃ t, W t ∧ d.view i t = d.view i s := ⟨s,a,rfl⟩
  simp only [play,p,dif_pos h]
  exact c.uniform i _ s (Classical.choose_spec h).1 a (Classical.choose_spec h).2

theorem implement [Nonempty A] {W u} (c : d.Cert W u) : ∃ p, d.wins p := by
  obtain ⟨p,h⟩ := d.localize c
  have eq : ∀ s, W s → d.edge (d.play p) s = d.edge u s :=
    fun s a => congrArg (d.step s) (h s a)
  have cl : ∀ s t, W s → d.edge (d.play p) s t → W t := by
    intro s t a e
    rw [eq s a] at e
    exact c.closed s t a e
  have incl : ∀ s, Reach d.initial (d.edge (d.play p)) s → W s := by
    intro s r
    induction r with
    | start b => exact c.start _ b
    | more _ b ih => exact cl _ _ ih b
  refine ⟨p,?_,recurrent c.start cl ?_⟩
  · intro s r
    have a := incl s r
    rw [eq s a]
    exact ⟨c.safe s a,c.live s a⟩
  · apply Subrelation.wf _ c.descend
    rintro t s ⟨a,b,n⟩
    rw [eq s a] at b
    exact ⟨a,b,n⟩

theorem exactLaw [Nonempty A] : (∃ p, d.wins p) ↔ ∃ W u, d.Cert W u :=
  ⟨fun ⟨_,h⟩ => ⟨_,_,d.extract h⟩,fun ⟨_,_,c⟩ => d.implement c⟩
end Game
end Team
