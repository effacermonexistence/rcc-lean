import Operational
import Shocks
/- Reuse the Endogenous proof only for the front end; a separate
   response game starts exactly when the front latch has engaged.
   A signal must select a *single* controller for its whole hidden fiber. -/
namespace Drain
open Endo Endo.Change Endo.Deploy Endo.Robust Drift
variable {V X A U E Z S P : Type}

structure Tail (V Z S P : Type) where
  spawn : V → Nat → Nat → Z → S → Prop
  live : ∀ v g m,∃ z s,spawn v g m z s
  nest : ∀ v g {m n}, m≤n → ∀ z s,spawn v g m z s → spawn v g n z s
  good : P → S → Nat → Prop
  mono : ∀ p s {a b},a≤b → good p s a → good p s b

variable (B : Arena V U E) (J : V → Plant X A) (r : X → A)
  (c H : Nat) (T : Nat → Nat) (d : Nat) (R : Tail V Z S P) (f : Z → P)
def post (v : V) (g m : Nat) :=
  ∀ z s,R.spawn v g m z s → R.good (f z) s (H-c*m)
def augmented (v : V) : Plant X A :=
  {J v with permit := fun g m => (J v).permit g m ∧ post c H R f v g m}

-- Operational request. All normal prefixes including the initial point
-- may be interrupted. A single obligation after one persistent call.
def responds (π : Online B d) :=
  ∀ e x,valid B.G (π.u e) (π.p e) x → ∀ t,
    post c H R f ((π.u e).atLog (log (π.p e) x t))
      (wins (π.p e) x t) (misses (π.p e) x t)
def survives :=
  ∃ π : Online B d,meets B J r c H T d π ∧ ∃ f,responds B c H d R f π

theorem weaker (h : ∀ v,down (duty (J v) r c H)) (v) :
    down (duty (augmented J c H R f v) r c H) := by
  rintro g m n l ⟨⟨a,y⟩,b,k,t⟩
  obtain ⟨i,j,u,w⟩ := h v g m n l ⟨a,b,k,t⟩
  refine ⟨⟨i,?_⟩,j,u,w⟩
  intro z s x
  have e := Nat.mul_le_mul_left c l
  exact R.mono _ _ (by omega) (y _ _ (R.nest _ _ l _ _ x))

theorem merge (π : Online B d) :
    meets B (augmented J c H R f) r c H T d π ↔
      meets B J r c H T d π ∧ responds B c H d R f π := by
  have convert (e) :
      winsAll B.G (augmented J c H R f) r c H d (π.u e) (π.p e) ↔
      winsAll B.G J r c H d (π.u e) (π.p e) ∧
       ∀ x,valid B.G (π.u e) (π.p e) x → ∀ t,
        post c H R f ((π.u e).atLog (log (π.p e) x t))
          (wins (π.p e) x t) (misses (π.p e) x t) := by
    unfold winsAll
    rw [Deploy.fixed _ _ _ _ _ _ (existsPath _ _ _),Deploy.fixed _ _ _ _ _ _ (existsPath _ _ _)]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun x k i => ⟨(b x k i).1.1,(b x k i).2⟩⟩,fun x k i => (b x k i).1.2⟩
    rintro ⟨⟨a,b⟩,j⟩
    exact ⟨a,fun x k i => ⟨⟨(b x k i).1,j x k i⟩,(b x k i).2⟩⟩
  constructor
  · intro h
    exact ⟨fun e => ⟨((convert e).mp (h e).1).1,(h e).2⟩,
      fun e => ((convert e).mp (h e).1).2⟩
  rintro ⟨a,b⟩ e
  exact ⟨(convert e).mpr ⟨(a e).1,b e⟩,(a e).2⟩

def worlds (W : Nat → V → Prop) (k : Nat → V → Nat) (z : Z) (s : S) (h : Nat) :=
  ∃ g v,W g v ∧ R.spawn v g (d*(k g v+1)) z s ∧ h=H-c*(d*(k g v+1))
def region (W : Nat → V → Prop) (k : Nat → V → Nat) :=
  W 0 B.G.root ∧ ∀ g v,W g v →
    blocked B.G d v (k g v) ∧ g+1+d*(k g v+1)≤T g ∧
    duty (J v) r c H g (d*(k g v+1)) ∧
    ∃ a,∀ e,W (g+1) (B.apply v a e)

theorem splice [Nonempty E] (pos : 0<d) (weak : ∀ v,down (duty (J v) r c H)) :
    survives B J r c H T d R ↔
    ∃ W k,region B J r c H T d W k ∧
     ∀ z,∃ p,∀ s h,worlds c H d R W k z s h → R.good p s h := by
  classical
  constructor
  · rintro ⟨π,w,f,g⟩
    obtain ⟨W,i,a⟩ := (robustIff _ _ _ _ _ _ pos (weaker _ _ _ _ R f weak)).mp
      ⟨π,(merge B J r c H T d R f π).mpr ⟨w,g⟩⟩
    let k := fun t v => if y : W t v then (a t v y).1.choose else 0
    have spec (t v) (l : W t v) :
        blocked B.G d v (k t v) ∧ t+1+d*(k t v+1)≤T t ∧
        duty (augmented J c H R f v) r c H t (d*(k t v+1)) := by
      unfold k;rw [dif_pos l];exact (a t v l).1.choose_spec
    refine ⟨W,k,⟨i,?_⟩,?_⟩
    · intro t v l
      obtain ⟨u,j,⟨p,_⟩,b⟩ := spec t v l
      exact ⟨u,j,⟨p,b⟩,(a t v l).2⟩
    intro z
    refine ⟨f z,?_⟩
    rintro s h ⟨t,v,l,x,rfl⟩
    exact (spec t v l).2.2.1.2 z s x
  rintro ⟨W,k,⟨i,a⟩,g⟩
  let ctrl := fun z => (g z).choose
  have extra : closed B (augmented J c H R ctrl) r c H T d := by
    refine ⟨W,i,?_⟩
    intro t v l
    obtain ⟨u,j,⟨p,b⟩,q⟩ := a _ _ l
    exact ⟨⟨k t v,u,j,⟨p,fun z s x =>
      (g z).choose_spec s _ ⟨t,v,l,x,rfl⟩⟩,b⟩,q⟩
  obtain ⟨π,w⟩ := (robustIff _ _ _ _ _ _ pos (weaker _ _ _ _ R ctrl weak)).mpr extra
  have h := (merge B J r c H T d R ctrl π).mp w
  exact ⟨_,h.1,ctrl,h.2⟩
end Drain
