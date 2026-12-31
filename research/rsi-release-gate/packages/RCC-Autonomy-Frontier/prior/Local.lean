import Universal
import Unified
namespace LocalControl
inductive Talk (I V : Type) where
 | halt
 | ask (i : I) (send : V → Bool) (next : Bool → Talk I V)
variable {I V W S A R O : Type}
def depth : Talk I V → Nat
 | .halt => 0
 | .ask _ _ k => max (depth (k false)) (depth (k true)) + 1
def trace (view : I → W → V) : Talk I V → W → List Bool
 | .halt, _ => []
 | .ask i f k, w => let b := f (view i w); b :: trace view (k b) w

theorem blind (v : I → W → V) (x y : W) (h : ∀ i, v i x = v i y)
    (t : Talk I V) : trace v t x = trace v t y := by
 induction t with
 | halt => rfl
 | ask i f k ih => simp only [trace, h i, ih]

open Dynamic
structure Plan (I V O A : Type) where
 tree : Talk I V
 act : O → List Bool → A
section
variable (m : Unified.Spec S R W O A) (v : S → I → W → V) (b : S → Nat)
def play (s : S) (p : Plan I V O A) (w : W) :=
 p.act (m.obs s w) (trace (v s) p.tree w)
def game : Game S (Plan I V O A) where
 ok s p := depth p.tree ≤ b s ∧ ∀ w, m.possible s w → Unified.ready m s w (play m v s p w)
 step s p t := ∃ w, m.possible s w ∧ m.step s w (play m v s p w) t
def cells (X : S → Prop) (s : S) :=
 ∃ d : Talk I V, depth d ≤ b s ∧ ∀ o l, ∃ a, ∀ w, m.possible s w →
   m.obs s w = o → trace (v s) d w = l →
   (m.legal s w a ∧ (∃ t, m.step s w a t) ∧
    (∀ r, m.needs s w a r → ∀ U, Ground.Cut (m.rule s) r U →
      ∃ j, m.seed s j ∧ U j) ∧ ∀ t, m.step s w a t → X t)
theorem stepIff (all : ∀ s, ∃ w, m.possible s w) (X : S → Prop) (s : S) :
 Can (game m v b) X s ↔ cells m v b X s := by
 constructor
 · rintro ⟨p,⟨hd,h⟩,_,z⟩
   refine ⟨p.tree,hd,fun o l => ⟨p.act o l,?_⟩⟩
   rintro w hw rfl rfl
   obtain ⟨a,e,r⟩ := h w hw
   exact ⟨a,e,fun j hj => (Ground.hitIff _ _ _).mp (r j hj),fun t ht => z t ⟨w,hw,ht⟩⟩
 · rintro ⟨d,hd,h⟩
   let p : Plan I V O A := ⟨d,fun o l => Classical.choose (h o l)⟩
   have aux (w : W) (hw : m.possible s w) :
      Unified.ready m s w (play m v s p w) ∧
      ∀ t, m.step s w (play m v s p w) t → X t := by
     obtain ⟨a,e,r,z⟩ := Classical.choose_spec (h _ _) w hw rfl rfl
     exact ⟨⟨a,e,fun j hj => (Ground.hitIff _ _ _).mpr (r j hj)⟩,z⟩
   obtain ⟨w,hw⟩ := all s
   obtain ⟨t,ht⟩ := (aux w hw).1.2.1
   refine ⟨p,⟨hd,fun u hu => (aux u hu).1⟩,⟨t,w,hw,ht⟩,?_⟩
   rintro u ⟨j,hj,e⟩
   exact (aux j hj).2 u e

theorem controlIff [Nonempty A] (all : ∀ s, ∃ w, m.possible s w) (s : S) :
 (∃ p, Renewal.Valid (game m v b).ok (game m v b).step p s) ↔
 ∃ X : S → Prop, X s ∧ ∀ t, X t → cells m v b X t := by
 letI : Nonempty (Plan I V O A) := ⟨⟨.halt,fun _ _ => Classical.choice inferInstance⟩⟩
 rw [Renewal.renewableIff]
 change Win (game m v b) s ↔ _
 unfold Win
 simp only [stepIff m v b all]
end

open JointUniversal Drain Drain.Machine
section
variable {Y : Type} [Nonempty Y] (P : Y → Belief S) (Q : Belief S)
  (v : I → S → V) (b : Nat)
def leaf (d : Talk I V) (l : List Bool) : Belief S :=
 fun u => Q u ∧ trace v d u.s = l
def certificate (d : Talk I V) :=
 ∀ l, ∃ y, ∀ u, leaf Q v d l u → Enough P y u
def handles (d : Talk I V) (M : Machine W A O) (e : S → W) :=
 ∀ l, pass M e (leaf Q v d l)
theorem distributedTransfer :
 (∀ (T B C : Type) (M : Machine T B C) (e : S → T),
   (∀ y, pass M e (P y)) → ∃ d, depth d ≤ b ∧ handles Q v d M e) ↔
 (∃ d, depth d ≤ b ∧ certificate P Q v d) := by
 let y0 := Classical.choice (inferInstance : Nonempty Y)
 constructor
 · intro h
   obtain ⟨d,hd,k⟩ := h _ _ _ (test P) some (baseline P)
   exact ⟨d,hd,fun l => ((oneTest P (fun _ => leaf Q v d l)).mp (fun _ => k l)) y0⟩
 · rintro ⟨d,hd,k⟩ T B C M e h
   exact ⟨d,hd,fun l => sufficient P (fun _ => leaf Q v d l) (fun _ => k l) M e h y0⟩
end

abbrev Pair := Bool × Bool
def bits (i : Bool) (w : Pair) := if i then w.2 else w.1
def parity (w : Pair) := xor w.1 w.2
def solves (d : Talk Bool Bool) :=
 ∀ x y, trace bits d x = trace bits d y → parity x = parity y
theorem incomplete (i : Bool) : ∃ x y, bits i x = bits i y ∧ parity x ≠ parity y := by
 cases i
 · exact ⟨(false,false),(false,true),rfl,by decide⟩
 · exact ⟨(false,false),(true,false),rfl,by decide⟩
theorem zero {d : Talk Bool Bool} (h : depth d = 0) : d = .halt := by
 cases d <;> simp_all [depth]
theorem xorCost (b : Nat) : (∃ d, depth d ≤ b ∧ solves d) ↔ 2 ≤ b := by
 constructor
 · rintro ⟨d,h,k⟩
   cases d with
   | halt => exact False.elim (Bool.false_ne_true (k (false,false) (false,true) rfl))
   | ask i f n =>
     apply Classical.byContradiction
     intro he
     simp only [depth] at h
     have a : ∀ j, n j = .halt := by intro j; apply zero; cases j <;> omega
     obtain ⟨x,y,e,g⟩ := incomplete i
     exact g (k x y (by simp only [trace,e,a]))
 · intro h
   refine ⟨.ask false id (fun _ => .ask true id (fun _ => .halt)),h,?_⟩
   rintro ⟨a,c⟩ ⟨d,e⟩
   simp [trace,bits,parity]
   intro h1 h2
   simp_all
#print axioms stepIff
#print axioms incomplete
#print axioms zero
#print axioms controlIff
#print axioms distributedTransfer
#print axioms blind
#print axioms xorCost
end LocalControl

namespace LocalControl
open JointUniversal Drain Drain.Machine
variable {Y I S V : Type} (P : Y → Belief S) (v : I → S → V)
def cover (Q : Belief S) := ∃ y, ∀ u, Q u → Enough P y u
def sub (Q : Belief S) (i : I) (f : V → Bool) (j : Bool) : Belief S :=
 fun u => Q u ∧ f (v i u.s) = j
def win (Q : Belief S) (b : Nat) :=
 ∃ d, depth d ≤ b ∧ certificate P Q v d
theorem base (Q : Belief S) : win P v Q 0 ↔ cover P Q := by
 constructor
 · rintro ⟨d,h,c⟩
   cases d with
   | halt =>
     obtain ⟨y,hy⟩ := c []
     exact ⟨y,fun u hu => hy u ⟨hu,rfl⟩⟩
   | ask => simp [depth] at h
 · rintro ⟨y,h⟩
   exact ⟨.halt,Nat.le_refl _,fun _ => ⟨y,fun u hu => h u hu.1⟩⟩
theorem splitCost (Q : Belief S) (b : Nat) :
 win P v Q (b+1) ↔ cover P Q ∨ ∃ i f, ∀ j, win P v (sub v Q i f j) b := by
 constructor
 · rintro ⟨d,h,c⟩
   cases d with
   | halt =>
     obtain ⟨y,hy⟩ := c []
     exact .inl ⟨y,fun u hu => hy u ⟨hu,rfl⟩⟩
   | ask i f k =>
     simp only [depth] at h
     refine .inr ⟨i,f,fun j => ⟨k j,by cases j <;> omega,?_⟩⟩
     intro l
     obtain ⟨y,hy⟩ := c (j::l)
     refine ⟨y,?_⟩
     rintro u ⟨⟨h1,h2⟩,h3⟩
     exact hy u ⟨h1,by simp only [trace,h2,h3]⟩
 · rintro (⟨y,h⟩|⟨i,f,h⟩)
   · exact ⟨.halt,Nat.zero_le _,fun _ => ⟨y,fun u hu => h u hu.1⟩⟩
   · let k := fun j => Classical.choose (h j)
     have a (j) : depth (k j) ≤ b ∧ certificate P (sub v Q i f j) v (k j) :=
       Classical.choose_spec (h j)
     refine ⟨.ask i f k, Nat.succ_le_succ (by have e := (a false).1; have g := (a true).1; omega),?_⟩
     intro l
     cases l with
     | nil =>
       obtain ⟨y,_⟩ := (a false).2 []
       exact ⟨y,fun u hu => by have e := hu.2; simp [trace] at e⟩
     | cons j l =>
       obtain ⟨y,hy⟩ := (a j).2 l
       refine ⟨y,?_⟩
       rintro u ⟨h1,h2⟩
       simp only [trace,List.cons.injEq] at h2
       exact hy u ⟨⟨h1,h2.1⟩,by rw [← h2.1];exact h2.2⟩
#print axioms base
#print axioms splitCost
end LocalControl

namespace LocalControl
-- Hidden command, three reports, and an irrelevant permanently hidden field.
structure World where
 stop : Bool
 a : Bool
 b : Bool
 c : Bool
 hidden : Bool
def readBit (i : Fin 3) (w : World) : Bool :=
 if i=0 then w.a else if i=1 then w.b else w.c
def errors (w : World) :=
 (w.a != w.stop).toNat + (w.b != w.stop).toNat + (w.c != w.stop).toNat
def poll : Talk (Fin 3) Bool :=
 .ask 0 id fun _ => .ask 1 id fun _ => .ask 2 id fun _ => .halt
def decoder : List Bool → Bool
 | [a,b,c] => (a && b) || (b && c) || (a && c)
 | _ => true
def authority (k : Nat) :=
 ∃ d : Talk (Fin 3) Bool, depth d ≤ 3 ∧ ∃ cmd : List Bool → Bool,
   ∀ w, errors w ≤ k → cmd (trace readBit d w) = w.stop
theorem threshold (k : Nat) : authority k ↔ k ≤ 1 := by
 constructor
 · rintro ⟨d,_,cmd,h⟩
   by_cases a : k ≤ 1
   · exact a
   let x : World := ⟨false,false,false,true,false⟩
   let y : World := ⟨true,false,false,true,true⟩
   have e := blind readBit x y (by intro i; rfl) d
   have hx := h x (show 1 ≤ k by omega)
   have hy := h y (show 2 ≤ k by omega)
   rw [e,hy] at hx
   contradiction
 · intro h
   refine ⟨poll,by decide,decoder,?_⟩
   rintro ⟨s,a,b,c,u⟩ he
   have j := Nat.le_trans he h
   revert j
   change errors ⟨s,a,b,c,u⟩ ≤ 1 → decoder [a,b,c] = s
   cases s <;> cases a <;> cases b <;> cases c <;> simp [errors,decoder]
theorem alwaysHidden :
 ∃ x y, x ≠ y ∧ errors x = 0 ∧ errors y = 0 ∧
 ∀ d, trace readBit d x = trace readBit d y := by
 refine ⟨⟨false,false,false,false,false⟩,⟨false,false,false,false,true⟩,?_,rfl,rfl,?_⟩
 · simp
 · exact blind _ _ _ (by intro i; rfl)
#print axioms threshold
#print axioms alwaysHidden
end LocalControl

namespace LocalControl
open JointUniversal Drain Drain.Machine
variable {S Y V I : Type} (R : S → Y → Prop) (v : I → S → V)
def one (y : Y) : Belief S := fun u => R u.s y ∧ u.ticks = 1 ∧ u.harm = 0
def unitCell : Belief S := fun u => u.ticks = 1 ∧ u.harm = 0
theorem exactRelation (d : Talk I V) :
 certificate (one R) unitCell v d ↔
 ∀ l, ∃ y, ∀ s, trace v d s = l → R s y := by
 constructor
 · intro h l
   obtain ⟨y,hy⟩ := h l
   refine ⟨y,fun s e => ?_⟩
   rcases hy ⟨s,1,0⟩ ⟨⟨rfl,rfl⟩,e⟩ with ⟨_,_,_,bad,_⟩ | ⟨⟨_,_,a,_⟩,_⟩
   · contradiction
   · exact a.1
 · intro h l
   obtain ⟨y,hy⟩ := h l
   refine ⟨y,?_⟩
   rintro u ⟨⟨h1,h2⟩,e⟩
   have a : one R y u := ⟨hy _ e,h1,h2⟩
   exact .inr ⟨⟨u.ticks,u.harm,a,Nat.le_refl _⟩,⟨u.ticks,u.harm,a,Nat.le_refl _⟩⟩
#print axioms exactRelation
end LocalControl
