import Bounds7
import Info

namespace Observed7
open Unified Dynamic
variable {S R W O A V : Type} (m : Spec S R W O A) (sensor : S → W → V)
-- S is public. W may include faults, hidden observations and their corruptions.
-- The sender knows only its own observation. The decoder gets its own O.
structure Scheme (V O A : Type) (k : Nat) where
  send : V → Fin k
  receive : O → Fin k → A

def chosen (s : S) {k} (d : Scheme V O A k) (w : W) :=
  d.receive (m.obs s w) (d.send (sensor s w))

def restricted (k) : Game S (Scheme V O A k) where
  ok s d := ∀ w,m.possible s w → ready m s w (chosen m sensor s d w)
  step s d t := ∃ w,m.possible s w ∧ m.step s w (chosen m sensor s d w) t

def valid (X : S → Prop) (s : S) (w : W) (a : A) :=
  m.possible s w → m.legal s w a ∧ (∃ t,m.step s w a t) ∧
    (∀ r,m.needs s w a r → ∀ U,Ground.Cut (m.rule s) r U →
      ∃ j,m.seed s j ∧ U j) ∧ ∀ t,m.step s w a t → X t

theorem stepIff (s : S) (live : ∃ w,m.possible s w) (k : Nat) (X : S → Prop) :
    Can (restricted m sensor k) X s ↔
    Info.Cover (sensor s) (m.obs s) (valid m X s) k := by
  rw [← Info.coverIff]
  constructor
  · rintro ⟨p,a,_,q⟩
    refine ⟨p.send,p.receive,?_⟩
    intro w e
    obtain ⟨l,f,r⟩ := a w e
    exact ⟨l,f,fun i x => (Ground.hitIff _ _ _).mp (r i x),fun t h => q t ⟨w,e,h⟩⟩
  rintro ⟨e,d,u⟩
  obtain ⟨w,h⟩ := live
  obtain ⟨t,p⟩ := (u w h).2.1
  refine ⟨⟨e,d⟩,?_,⟨t,w,h,p⟩,?_⟩
  · intro v g
    obtain ⟨r,l,f,_⟩ := u v g
    exact ⟨r,l,fun i x => (Ground.hitIff _ _ _).mpr (f i x)⟩
  rintro y ⟨v,g,j⟩
  exact (u v g).2.2.2 y j

theorem integrated [Nonempty A] (k : Nat) (pos : 0<k)
    (live : ∀ s,∃ w,m.possible s w) (s : S) :
    (∃ p, Renewal.Valid (restricted m sensor k).ok (restricted m sensor k).step p s) ↔
     ∃ X : S → Prop, X s ∧ ∀ t,X t →
       Info.Cover (sensor t) (m.obs t) (valid m X t) k := by
  obtain ⟨a⟩ := ‹Nonempty A›
  letI : Nonempty (Scheme V O A k) := ⟨⟨fun _ => ⟨0,pos⟩,fun _ _ => a⟩⟩
  rw [Renewal.renewableIff]
  change Win (restricted m sensor k) s ↔ _
  unfold Win
  simp only [stepIff m sensor _ (live _) k]

theorem recoversInformed (s : S) (k : Nat) (live : ∃ w,m.possible s w)
    (X : S → Prop) :
    Can (restricted m (fun _ w => w) k) X s ↔ Can (game m (Fin k)) X s := by
  rw [stepIff _ _ _ live,← Info.coverIff]
  constructor
  · rintro ⟨e,d,u⟩
    obtain ⟨w,h⟩ := live
    obtain ⟨t,p⟩ := (u w h).2.1
    refine ⟨⟨e,d⟩,?_,⟨t,w,h,p⟩,?_⟩
    · intro v g
      obtain ⟨r,l,f,_⟩ := u v g
      exact ⟨r,l,fun i x => (Ground.hitIff _ _ _).mpr (f i x)⟩
    rintro y ⟨v,g,j⟩
    exact (u v g).2.2.2 y j
  rintro ⟨p,a,_,q⟩
  refine ⟨p.encode,p.menu,?_⟩
  intro w e
  obtain ⟨l,f,r⟩ := a w e
  exact ⟨l,f,fun i x => (Ground.hitIff _ _ _).mp (r i x),fun t h => q t ⟨w,e,h⟩⟩

-- For any allowed family of partial report blocks, one message/color per
-- sender observation. No monochromatic subset may lack a common response.
def blocked (s : W → V) (o : W → O) (ok : W → A → Prop) (U : V → Prop) :=
  ∃ z,¬∃ a,∀ w,U (s w) → o w=z → ok w a

theorem coloring (s : W → V) (o : W → O) (ok : W → A → Prop) (k : Nat) :
    Info.Code s o ok k ↔ ∃ c : V → Fin k,∀ U,blocked s o ok U →
      ¬∃ j,∀ v,U v → c v=j := by
  constructor
  · rintro ⟨c,d,f⟩
    refine ⟨c,?_⟩
    rintro U ⟨z,no⟩ ⟨j,l⟩
    apply no
    refine ⟨d z j,?_⟩
    intro w b e
    rw [←e,←l _ b];exact f w
  rintro ⟨c,g⟩
  have safe (z : O) (j : Fin k) : ∃ a,∀ w,c (s w)=j → o w=z → ok w a := by
    apply Classical.byContradiction
    intro h
    exact g (fun v => c v=j) ⟨z,h⟩ ⟨j,fun _ i => i⟩
  exact ⟨c,fun z j => (safe z j).choose,fun w => (safe _ _).choose_spec w rfl rfl⟩

-- A family with two actions and decoder-only side information.
abbrev Pair (V : Type) := (V × V) × Bool
def view (w : Pair V) := if w.2 then w.1.1 else w.1.2
def good (w : Pair V) (a : Bool) := w.1.1=w.1.2 ∨ a=w.2

theorem gap (k : Nat) :
    Info.Code (@view V) Prod.fst good k ↔
    ∃ c : V → Fin k,∀ x y,c x=c y → x=y := by
  constructor
  · rintro ⟨c,d,f⟩
    refine ⟨c,?_⟩
    intro x y h
    have a : x=y ∨ d (x,y) (c x)=true := f ((x,y),true)
    have b : x=y ∨ d (x,y) (c y)=false := f ((x,y),false)
    rw [h] at a
    exact a.elim id (fun i => b.elim id (fun j => Bool.noConfusion (i.symm.trans j)))
  rintro ⟨c,h⟩
  refine ⟨c,fun z i => decide (c z.1=i),?_⟩
  rintro ⟨⟨x,y⟩,b⟩
  cases b with
  | true => exact .inr (by simp [view])
  | false =>
    by_cases e : c x = c y
    · exact .inl (h x y e)
    exact .inr (by simp [view,e])

theorem informedTwo : Info.Code (fun w : Pair V => w) Prod.fst good 2 := by
  refine ⟨fun w => if w.2 then 1 else 0,fun _ i => decide (i.val=1),?_⟩
  rintro ⟨p,b⟩;cases b <;> exact .inr rfl

theorem blindNone (k) : ¬Info.Code (fun _ : Bool => ()) (fun _ => ())
    (fun w a : Bool => a=w) k :=
  fun ⟨_,_,p⟩ => Bool.noConfusion ((p true).symm.trans (p false))
end Observed7
