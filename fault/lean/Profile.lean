import Load
namespace DriftGuard
variable {I S O U E : Type} {is : List I}

-- Extremum of a nonempty, bounded set of naturals. No finite-state assumption.
theorem maximum (P : Nat → Prop) (h : ∃ k,P k) (m : Nat) (b : ∀ k,P k → k≤m) :
    ∃ k,P k ∧ ∀ j,P j → j≤k := by
  induction m with
  | zero => obtain ⟨k,t⟩ := h;exact ⟨k,t,fun j r => Nat.le_trans (b _ r) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases a : P (n+1)
    · exact ⟨_,a,b⟩
    apply ih
    intro k p
    have := b _ p
    by_cases l : k=n+1
    · exact False.elim (a (l ▸ p))
    omega

structure Game (is : List I) (S O U E : Type) where
  start : S
  initial : Vec I
  view : S → O
  step : S → U → E → S
  shock : S → U → E → Pulse is
  floor : S → Mask I → Nat → Prop
  during : S → U → E → Mask I → Nat → Prop
  cap : S → Nat
  bounded : ∀ s n,floor s all n → n≤cap s
  lower : ∀ s A m n,m≤n → floor s A n → floor s A m
  lowerPeak : ∀ s u e A m n,m≤n → during s u e A n → during s u e A m

namespace Game
variable (G : Game is S O U E) (p : O → U)
inductive Path : S → Vec I → Prop where
  | init : Path G.start G.initial
  | add {s x} (h : Path s x) (e : E) :
      Path (G.step s (p (G.view s)) e) ((G.shock s (p (G.view s)) e).after x)

def Safe :=
  ∀ s x,G.Path p s x →
    (∀ A,G.floor s A (mass A x is)) ∧
    ∀ e A, G.during s (p (G.view s)) e A
      (mass A ((G.shock s (p (G.view s)) e).peak x) is)
abbrev Profile (S I : Type) := S → Mask I → Nat
def Good (W : S → Prop) (H : Profile S I) (s : S) (u : U) :=
  ∀ e,let b := G.shock s u e
      let t := G.step s u e
      W t ∧ (∀ A,G.during s u e A (H s (b.route.back A)+mass A b.fresh is)) ∧
      ∀ A B, sub B A → H s (b.route.back B)+mass B b.fresh is ≤ H t A+mass B b.repair is
structure Cert (W : S → Prop) (H : Profile S I) : Prop where
  init : W G.start
  seed : ∀ A,mass A G.initial is≤H G.start A
  guard : ∀ s,W s → ∀ A,G.floor s A (H s A)
  step : ∀ s,W s → G.Good W H s (p (G.view s))

def Tight (W : S → Prop) (H : Profile S I) :=
  (∀ s,W s ↔ ∃ x,G.Path p s x) ∧
  ∀ s,W s → ∀ A,∃ x,G.Path p s x ∧ H s A=mass A x is

theorem dominates {W H} (k : G.Cert p W H) {s x} (a : G.Path p s x) :
    W s ∧ ∀ A,mass A x is≤H s A := by
  induction a with
  | init => exact ⟨k.init,k.seed⟩
  | @add s x _ e ih =>
    have z := k.step s ih.1 e
    refine ⟨z.1,?_⟩
    intro A
    apply (Pulse.exactTest _ _ _ _).mpr
    intro B b
    exact Nat.le_trans (Nat.add_le_add_right (ih.2 _) _) (z.2.2 A B b)

theorem sound {W H} (k : G.Cert p W H) : G.Safe p := by
  intro s x a
  obtain ⟨h,t⟩ := G.dominates p k a
  refine ⟨fun A => G.lower _ _ _ _ (t A) (k.guard _ h A),?_⟩
  intro e A
  rw [Pulse.peakEq]
  exact G.lowerPeak _ _ _ _ _ _ (Nat.add_le_add_right (t _) _) ((k.step _ h e).2.1 A)

-- Every entry has a real maximizing prefix, but different masks may
-- require different prefixes. A joint vector of coordinate maxima is NOT used.
theorem extract (ok : G.Safe p) : ∃ W H,G.Cert p W H ∧ G.Tight p W H := by
  classical
  let W := fun s => ∃ x,G.Path p s x
  have best (s) (h : W s) (A) :
      ∃ n,(∃ x,G.Path p s x ∧ n=mass A x is) ∧ ∀ x,G.Path p s x → mass A x is≤n := by
    obtain ⟨x,v⟩ := h
    let P := fun n => ∃ y,G.Path p s y ∧ n=mass A y is
    have b : ∀ n,P n → n≤G.cap s := by
      rintro _ ⟨y,u,rfl⟩
      exact Nat.le_trans (total _ _ _) (G.bounded _ _ ((ok s y u).1 all))
    obtain ⟨n,r,t⟩ := maximum P ⟨_,x,v,rfl⟩ _ b
    exact ⟨n,r,fun y l => t _ ⟨y,l,rfl⟩⟩
  let H := fun s A => if h : W s then (best s h A).choose else 0
  have via (s) (h : W s) (A) : ∃ x,G.Path p s x ∧ H s A=mass A x is := by
    dsimp only [H];rw [dif_pos h];exact (best s h A).choose_spec.1
  have up {s x} (a : G.Path p s x) (A) : mass A x is≤H s A := by
    have h : W s := ⟨_,a⟩
    dsimp only [H];rw [dif_pos h];exact (best s h A).choose_spec.2 x a
  refine ⟨W,H,⟨⟨_,.init⟩,up .init,?_,?_⟩,fun _ => Iff.rfl,via⟩
  · intro s h A
    obtain ⟨x,l,b⟩ := via s h A
    rw [b];exact (ok _ _ l).1 _
  intro s h e
  let b := G.shock s (p (G.view s)) e
  obtain ⟨x,l⟩ := h
  have w : W s := ⟨x,l⟩
  refine ⟨⟨_,.add l e⟩,?_,?_⟩
  · intro A
    obtain ⟨y,r,z⟩ := via s w (b.route.back A)
    have v := (ok _ _ r).2 e A
    rw [Pulse.peakEq] at v
    rw [show H s ((G.shock s (p (G.view s)) e).route.back A)=_ from z]
    exact v
  intro A B m
  obtain ⟨y,r,z⟩ := via s w (b.route.back B)
  change H s (b.route.back B)+_≤_
  rw [z]
  exact Nat.le_trans (b.lower A y m) (Nat.add_le_add_right (up (.add r e) A) _)

theorem least {W H W' H'} (m : G.Tight p W H) (k : G.Cert p W' H') {s} (v : W s) :
    W' s ∧ ∀ A,H s A≤H' s A := by
  obtain ⟨_,r⟩ := (m.1 _).mp v
  refine ⟨(G.dominates _ k r).1,?_⟩
  intro A
  obtain ⟨_,u,z⟩ := m.2 s v A
  rw [z];exact (G.dominates _ k u).2 A

theorem fixed : G.Safe p ↔ ∃ W H,G.Cert p W H :=
  ⟨fun a => let ⟨W,H,k,_⟩ := G.extract _ a;⟨W,H,k⟩,
   fun ⟨_,_,k⟩ => G.sound _ k⟩

def Uniform :=
  ∃ (W : S → Prop) (H : Profile S I),W G.start ∧
    (∀ A,mass A G.initial is≤H G.start A) ∧ (∀ s,W s → ∀ A,G.floor s A (H s A)) ∧
    ∀ o,∃ a,∀ s,W s → G.view s=o → G.Good W H s a

theorem design : (∃ p,G.Safe p) ↔ G.Uniform := by
  constructor
  · rintro ⟨p,z⟩
    obtain ⟨W,H,k,_⟩ := G.extract _ z
    refine ⟨W,H,k.init,k.seed,k.guard,?_⟩
    intro o;refine ⟨p o,?_⟩;rintro s l rfl;exact k.step _ l
  rintro ⟨W,H,r,u,l,c⟩
  exact ⟨fun o => (c o).choose,G.sound _ (W:=W) (H:=H)
    ⟨r,u,l,fun s w => (c _).choose_spec s w rfl⟩⟩
end Game
end DriftGuard
