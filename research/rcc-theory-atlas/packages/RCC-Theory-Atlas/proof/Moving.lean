import Std
namespace Moving
variable {W I V A Z M : Type}
inductive Move (I V A : Type) where
 | ask (i : I) (f : V → Bool)
 | act (a : A)

structure Plant (W I V A Z : Type) where
 read : I → W → V
 send : W → I → Bool → Z → W → Prop
 doIt : W → A → Z → W → Prop
 permitted : W → Move I V A → Prop
 safe : W → Prop

variable (g : Plant W I V A Z) (b : Nat)
abbrev B (W : Type) := W → Prop
def edge (w : W) (d : Move I V A) (z : Z) (u : W) :=
 match d with
 | .ask i f => g.send w i (f (g.read i w)) z u
 | .act a => g.doIt w a z u
def clock (n : Nat) (d : Move I V A) :=
 match d with
 | .ask .. => n-1
 | .act _ => b
def admiss (n : Nat) (w : W) (d : Move I V A) :=
 g.safe w ∧ g.permitted w d ∧ (∃ z u, edge g w d z u) ∧
 match d with
 | .ask .. => 0 < n
 | .act _ => True
def post (C : B W) (d : Move I V A) (z : Z) : B W :=
 fun u => ∃ w, C w ∧ edge g w d z u
structure Policy (M I V A Z : Type) where
 choose : M → Move I V A
 update : M → Z → M
inductive Reach (p : Policy M I V A Z) (m : M) (C : B W) : M → Nat → W → Prop where
 | start {w} : C w → Reach p m C m b w
 | step {r n w z u} : Reach p m C r n w → edge g w (p.choose r) z u →
     Reach p m C (p.update r z) (clock b n (p.choose r)) u
def valid (p : Policy M I V A Z) (m : M) (C : B W) :=
 ∀ r n w, Reach g b p m C r n w → admiss g n w (p.choose r)
def close (X : Nat → B W → Prop) :=
 ∀ n C, X n C → ∃ d, (∀ w, C w → admiss g n w d) ∧
    ∀ z, X (clock b n d) (post g C d z)
theorem dynamicIff [Nonempty A] (C : B W) :
 (∃ (M : Type) (p : Policy M I V A Z) (m : M), valid g b p m C) ↔
 ∃ X, X b C ∧ close g b X := by
 classical
 constructor
 · rintro ⟨M,p,m,h⟩
   let X := fun n (D : B W) => ∃ r, ∀ w, D w → Reach g b p m C r n w
   refine ⟨X,⟨m,fun _ a => .start a⟩,?_⟩
   rintro n D ⟨r,e⟩
   refine ⟨p.choose r,fun w a => h r n w (e w a),fun z => ⟨p.update r z,?_⟩⟩
   rintro u ⟨w,hw,l⟩
   exact .step (e w hw) l
 · rintro ⟨X,h0,h⟩
   let pick (s : Nat × B W) : Move I V A :=
     if j : X s.1 s.2 then Classical.choose (h _ _ j)
     else .act (Classical.choice inferInstance)
   have rule (s : Nat × B W) (j : X s.1 s.2) :
      (∀ w, s.2 w → admiss g s.1 w (pick s)) ∧
      ∀ z, X (clock b s.1 (pick s)) (post g s.2 (pick s) z) := by
     simp only [pick,dif_pos j]
     exact Classical.choose_spec (h _ _ j)
   let p : Policy (Nat × B W) I V A Z :=
     ⟨pick,fun s z => (clock b s.1 (pick s),post g s.2 (pick s) z)⟩
   have inv (s n w) (r : Reach g b p (b,C) C s n w) : X s.1 s.2 ∧ s.1=n ∧ s.2 w := by
     induction r with
     | start hw => exact ⟨h0,rfl,hw⟩
     | @step s n w z u _ e ih =>
       exact ⟨(rule s ih.1).2 z,congrArg (fun k => clock b k (pick s)) ih.2.1,
         w,ih.2.2,e⟩
   refine ⟨_,p,(b,C),?_⟩
   intro s n w r
   obtain ⟨j,e,t⟩ := inv s n w r
   subst n
   exact (rule s j).1 w t

-- A single transition to an ambiguous pair is fatal if no common valid next move.
theorem trap (C : B W) (n : Nat) (X : Nat → B W → Prop) (h : close g b X)
 (bad : ∀ d, (∀ w,C w → admiss g n w d) → ∃ z x y,
   post g C d z x ∧ post g C d z y ∧
   ∀ a, admiss g (clock b n d) x a → ¬ admiss g (clock b n d) y a) : ¬ X n C := by
 intro k
 obtain ⟨d,e,l⟩ := h n C k
 obtain ⟨z,x,y,u,v,r⟩ := bad d e
 obtain ⟨a,j,_⟩ := h _ _ (l z)
 exact r a (j x u) (j y v)
#print axioms dynamicIff
#print axioms trap
end Moving

namespace Moving
abbrev Pair := Bool × Bool
def wire (chaos : Bool) : Plant Pair Bool Bool Bool Bool where
 read i w := if i=w.2 then w.1 else false
 send w _ bit z u := z=bit ∧ u.1=w.1 ∧ (chaos=true ∨ u.2=(!w.2))
 doIt w _ z u := z=false ∧ u.2=w.2
 permitted w d := match d with
 | .ask .. => True
 | .act a => a=xor w.1 w.2
 safe _ := True

def start : B Pair := fun w => w.2=false
def controls (c : Bool) (b : Nat) :=
 ∃ (M : Type) (p : Policy M Bool Bool Bool Bool) (m : M), valid (wire c) b p m start

theorem flipWorks : controls false 1 := by
 apply (dynamicIff _ _ _).mpr
 let X := fun n (C : B Pair) => ∃ r : Bool, (∀ w,C w → w.2=r) ∧
   (n=1 ∨ ∃ v : Bool, ∀ w,C w → w.1=v)
 refine ⟨X,⟨false,fun _ e => e,.inl rfl⟩,?_⟩
 rintro n C ⟨r,h,(rfl|⟨v,k⟩)⟩
 · refine ⟨.ask r id,fun w _ => ⟨trivial,trivial,⟨_,(w.1,!w.2),rfl,rfl,.inr rfl⟩,Nat.zero_lt_succ _⟩,?_⟩
   intro z
   refine ⟨!r,?_,.inr ⟨z,?_⟩⟩
   · rintro u ⟨w,e,_,_,a|a⟩
     · contradiction
     · rw [a,h w e]
   · rintro u ⟨w,e,a,f,_⟩
     change z=id (if r=w.2 then w.1 else false) at a
     simp [h w e] at a
     exact f.trans a.symm
 · refine ⟨.act (xor v r),?_,fun z => ⟨r,?_,.inl rfl⟩⟩
   · intro w e
     refine ⟨trivial,?_,⟨false,w,rfl,rfl⟩,trivial⟩
     change xor v r=xor w.1 w.2
     rw [k w e,h w e]
   · rintro u ⟨w,e,_,a⟩
     exact a.trans (h w e)

theorem mixedImpossible (b : Nat) (X : Nat → B Pair → Prop) (h : close (wire true) b X)
 (n : Nat) (C : B Pair) (a : C (false,false)) (c : C (false,true)) : ¬ X n C := by
 induction n generalizing C with
 | zero =>
   intro l
   obtain ⟨d,k,_⟩ := h _ _ l
   cases d with
   | ask => exact Nat.lt_irrefl _ (k _ a).2.2.2
   | act x => exact Bool.false_ne_true ((show x=false from (k _ a).2.1).symm.trans (k _ c).2.1)
 | succ n ih =>
   intro l
   obtain ⟨d,k,t⟩ := h _ _ l
   cases d with
   | act x => exact Bool.false_ne_true ((show x=false from (k _ a).2.1).symm.trans (k _ c).2.1)
   | ask i f =>
     let z := f ((wire true).read i (false,false))
     exact ih _ ⟨_,a,rfl,rfl,.inl rfl⟩ ⟨_,a,rfl,rfl,.inl rfl⟩ (t z)

theorem noBudget (b : Nat) : ¬ controls true b := by
 intro e
 obtain ⟨X,h,k⟩ := (dynamicIff _ _ _).mp e
 obtain ⟨d,p,t⟩ := k _ _ h
 have a : start (false,false) := rfl
 have c : start (true,false) := rfl
 cases d with
 | act x => exact Bool.false_ne_true ((show x=false from (p _ a).2.1).symm.trans (p _ c).2.1)
 | ask i f =>
   let z := f ((wire true).read i (false,false))
   exact mixedImpossible b X k _ _ ⟨_,a,rfl,rfl,.inl rfl⟩ ⟨_,a,rfl,rfl,.inl rfl⟩ (t z)
#print axioms flipWorks
#print axioms mixedImpossible
#print axioms noBudget
end Moving
