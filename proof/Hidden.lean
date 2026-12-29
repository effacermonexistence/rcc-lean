import Observable
namespace Cross.Hidden
open Mutable Mutable.Rotation Endo Endo.Example Endo.Robust Endo.Sensors
-- Second component: last shock, not supplied to the restricted planner.
-- The candidate target, reports and switch cap do not disclose this bit.
abbrev S := V × Bool
def arena : Arena S Bool Bool where
  G := {
    root := (intact 0,false)
    edge := fun v w => w.1.age=v.1.age+1
    cap := fun v => Endo.Example.law.rule.cap v.1.age
    aging := fun _ {_ _} h => Endo.Example.law.rule.mono (Nat.le_refl _) h
    carries := by intro v w h m;rw [h];exact Endo.Example.law.rule.mono (Nat.le_succ _) (Nat.le_refl _) }
  apply v a e := (⟨v.1.age+1,decide (a≠v.2)⟩,e)
  allowed := fun _ _ _ => rfl
def ports : Interface S Bool (Bool × Bool) Bool :=
  ⟨fun z => J.plant z.1,fun z => J.data z.1,fun z => J.judge z.1,fun z => J.send z.1⟩
theorem nesting : Nested ports.plant ports.data :=
  ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
   fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩

theorem seen (T : Nat → Nat) :
    blind arena ports (D T) (fun _ v => v.2) ↔ ∀ g,4*(g+1)≤T g := by
  rw [observationIff _ _ _ _ nesting]
  constructor
  · rintro ⟨W,h,r,f⟩
    have a (i) : ∃ v,W i v ∧ v.1.age=i := by
      induction i with
      | zero => exact ⟨_,h,rfl⟩
      | succ i ih =>
        obtain ⟨v,b,k⟩ := ih
        exact ⟨_,(f v.2).choose_spec i v b rfl false,congrArg Nat.succ k⟩
    intro i
    obtain ⟨⟨⟨g,t⟩,w⟩,j,l⟩ := a i
    change g=i at l
    have u := (active T i g t).mp (r _ _ j)
    omega
  intro t
  refine ⟨fun g v => v.1=intact g,rfl,?_,?_⟩
  · rintro g ⟨a,_⟩ h
    change a=intact g at h
    subst a
    exact (active T g g false).mpr ⟨rfl,by have := t g;omega⟩
  intro b
  refine ⟨b,?_⟩
  rintro g ⟨w,b'⟩ a k e
  change w=intact g at a;change b'=b at k
  subst w b'
  simp [arena,intact]

theorem full : possible arena ports (D dates) := by
  obtain ⟨p,h⟩ := (seen dates).mpr (fun _ => Nat.le_refl _)
  exact (criterion _ _ _ nesting).mpr (inside _ _ _ _ nesting h .root)

theorem incompatible (T : Nat → Nat) {O : Type} (s : Nat → S → O)
    (eq : s 1 (intact 1,false)=s 1 (intact 1,true)) :
    ¬blind arena ports (D T) s := by
  rw [observationIff _ _ _ _ nesting]
  rintro ⟨W,h,r,c⟩
  obtain ⟨a,z⟩ := c (s 0 arena.G.root)
  have q (e) := z 0 _ h rfl e
  have ok : a=false := by
    have u := (active T 1 1 (decide (a≠false))).mp (r _ _ (q false))
    cases a <;> simp at u ⊢
  subst a
  obtain ⟨j,w⟩ := c (s 1 (intact 1,true))
  have first := w 1 (intact 1,false) (q false) eq true
  have second := w 1 (intact 1,true) (q true) rfl true
  have l := (active T 2 2 (decide (j≠false))).mp (r _ _ first)
  have m := (active T 2 2 (decide (j≠true))).mp (r _ _ second)
  cases j <;> simp at l m

theorem strict : possible arena ports (D dates) ∧
    ¬blind arena ports (D dates) (fun g _ => g) :=
  ⟨full,incompatible _ _ rfl⟩
end Cross.Hidden
