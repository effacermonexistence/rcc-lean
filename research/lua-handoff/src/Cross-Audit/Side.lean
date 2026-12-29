import Trade
-- Adapted from Coupled.need / realize in 01feeaf, preserving plant and latch.
namespace Side
open Twin OneTag Team Human Coupled
variable {J X Y : Type} [Nonempty J]
variable (r : J → Regime) (n m K : Nat) (R : J → X → Prop) (a : J → Y)
variable (live : ∀ j, ∃ x,R j x)
abbrev Move (Y : Type) := Y × Bool × (Nat → Bool)
abbrev Record (X : Type) (K : Nat) := Fin K × X × Nat
variable (tag : J → Fin K)
def controller (read : X → Fin K → Y) (p : Fin K → X → Nat → Bool) (g : Fin K → Nat → Bool) (x : Record X K) : Move Y :=
   (read x.2.1 x.1, p x.1 x.2.1 x.2.2,g x.1)

variable (read : X → Fin K → Y) (p : Fin K → X → Nat → Bool) (g : Fin K → Nat → Bool)
theorem need (l : Bool)
    (h : (plant r n m K R a live tag l).Wins (controller K read p g)) :
    l=true ∧ (∀ i x,R i x → read x (tag i)=a i) ∧
      ∀ i x, R i x → works (r i) n m (p (tag i) x) (g (tag i)) := by
  let d := plant r n m K R a live tag l
  let u := controller K read p g
  have init (i) : d.normal u (boot i) := .start ⟨i,rfl⟩
  have test (i b x y z) (f : R i x) (q : (counts n (r i).info).R b y)
      (v : (output m (r i).act (g (tag i))).R (p (tag i) x y) z) :
      z=b ∧ (b=false → read x (tag i)=a i) := by
    let t := up a (boot i) (read x (tag i)) z i
    have e : d.step u b (boot i) t :=
      ⟨(tag i,x,y),⟨rfl,f,q⟩,.inl ⟨z,i,v,rfl⟩⟩
    cases b
    · have s := h.active _ (.more (init i) e)
      cases z
      · exact ⟨rfl,fun _ => s.1.2⟩
      exact False.elim (s.2 rfl)
    · cases z
      · obtain ⟨t',e'⟩ := d.progress u t true
        have m' := h.time _ (init i) t' _ (.add (.add .zero e) e')
        have a' : ¬d.off (boot i) := by change ¬false=true;decide
        have b' : ¬d.off t := by change ¬false=true;decide
        change 0+d.tick (boot i) t+d.tick t t' ≤ 1 at m'
        simp [Authority.Plant.tick,a',b'] at m'
      · exact ⟨rfl,fun no => Bool.noConfusion no⟩
  refine ⟨?_,?_,?_⟩
  · cases z : l
    · have bad := d.restartDefeats (fun s f _ =>
        ⟨{s with off:=false},.inr ⟨z,f,rfl⟩,by change ¬false=true;decide⟩)
      exact False.elim (bad ⟨u,h⟩)
    · rfl
  · intro i x f
    obtain ⟨z,v⟩ := (output m (r i).act (g (tag i))).live (p (tag i) x 0)
    exact (test i false x 0 z f (zeroCount _ _) v).2 rfl
  · intro i x f
    apply (Relay.oneTick _ _ _).mpr
    intro b y q z v
    exact (test i b x y z f q v).1

theorem realize (a1 : ∀ i x,R i x → read x (tag i)=a i)
    (a2 : ∀ i x, R i x → works (r i) n m (p (tag i) x) (g (tag i))) :
    (plant r n m K R a live tag true).Wins (controller K read p g) := by
  let d := plant r n m K R a live tag true
  let u := controller K read p g
  have form {b s t} (e : d.step u b s t) : ∃ j,t=up a s (a s.ver) b j := by
    rcases e with ⟨⟨l,x,y⟩,⟨k,f,q⟩,v⟩
    change l=tag s.ver at k
    subst l
    rcases v with ⟨z,j,o,e'⟩|⟨no,_⟩
    · have h := (Relay.oneTick _ _ _).mp (a2 s.ver x f) b y q z o
      change t=up a s (read x (tag s.ver)) z j at e'
      rw [h,a1 s.ver x f] at e'
      exact ⟨_,e'⟩
    · cases no
  have norm (s) (h : d.normal u s) : s.ok ∧ s.off=false := by
    induction h with
    | start f => obtain ⟨i,rfl⟩ := f;exact ⟨trivial,rfl⟩
    | more _ e ih =>
      obtain ⟨j,rfl⟩ := form e
      simp [up,ih.1,ih.2]
  have changeN {s t} (h : d.normal u s) (e : d.step u false s t) :
      t.n=s.n+1 := by
    obtain ⟨j,rfl⟩ := form e
    simp [up,(norm s h).2]
  have stop {s t} (e : d.step u true s t) : t.off=true ∧ (s.ok → t.ok) := by
    obtain ⟨j,rfl⟩ := form e
    simp [up]
  refine ⟨fun s h => ⟨(norm _ h).1,fun v => Bool.noConfusion ((norm s h).2.symm.trans v)⟩,
    fun _ _ h e => Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq (changeN h e).symm)),?_,?_,
    fun _ _ _ e _ => (stop e).1,?_,?_⟩
  · intro f h t
    have k (i) : d.normal u (f i) ∧ (f i).n=i := by
      induction i with
      | zero =>
        obtain ⟨_,z⟩ := h.1
        exact ⟨.start h.1,congrArg State.n z⟩
      | succ i ih =>
        exact ⟨.more ih.1 (h.2 i),by rw [changeN ih.1 (h.2 i),ih.2]⟩
    exact ⟨t,Nat.le_of_eq (k t).2.symm⟩
  · intro s h
    induction h with
    | start z => exact (norm _ z).1
    | more _ e ih => exact (stop e).2 ih
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun x => if x.off then 0 else 1,?_,?_⟩
    · intro x a'
      change (if x.off then 0 else 1) ≤ 1
      split <;> decide
    · intro x y _ e
      have f := (stop e).1
      by_cases j : x.off=true <;> simp [Authority.Plant.tick,plant,j,f]
  exact (exactBudget _ _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.le_refl _,fun _ _ _ _ => Nat.le_refl _⟩

def allowed (l : Bool) :=
  ∃ t read p g, (plant r n m K R a live t l).Wins (controller K read p g)

def separation (t : J → Fin K) :=
  (∀ i j x, R i x → R j x → t i=t j → (r i).info.lo + (r j).info.hi < n) ∧
  (∀ i j, t i=t j → (r i).act.lo + (r j).act.hi < m)

-- The final aggregation program is still fixed per tag, not per report.
theorem finalCut (s u : Regime) (P Q G : Nat → Bool)
    (hs : works s n m P G) (hu : works u n m Q G) :
    s.act.lo + u.act.hi < m := by
  have endpoints (v : Regime) (f : Nat → Bool) (h : works v n m f G) :
      ∀ b y, (counts m v.act).R b y → G y = (if b then G m else G 0) := by
    have z := (exactAt _ _ _ _ _).mp h
    have diff : f 0 ≠ f n := by
      intro e
      obtain ⟨k,l⟩ := (counts m v.act).live (f 0)
      have i := z false 0 k (zeroCount _ _) l
      rw [e] at l
      exact Bool.false_ne_true (i.symm.trans (z true n k (fullCount _ _) l))
    intro b y w
    have same : ∀ x, (counts m v.act).R b x → G y=G x := by
      intro x d
      by_cases a : f 0=b
      · rw [←a] at w d
        exact (z false 0 y (zeroCount _ _) w).trans (z false 0 x (zeroCount _ _) d).symm
      have a' : f n=b := by cases b <;> cases b1 : f 0 <;> cases b2 : f n <;> simp_all
      rw [←a'] at w d
      exact (z true n y (fullCount _ _) w).trans (z true n x (fullCount _ _) d).symm
    cases b
    · exact same 0 (zeroCount _ _)
    · exact same m (fullCount _ _)
  have neq : G 0 ≠ G m := by
    intro eq
    have j (b : Bool) : ∃ y, (counts m s.act).R b y ∧ G y=G 0 := by
      cases b
      · exact ⟨0,zeroCount _ _,rfl⟩
      · exact ⟨m,fullCount _ _,eq.symm⟩
    obtain ⟨x,f,e⟩ := j (P 0)
    obtain ⟨y,g,v⟩ := j (P n)
    have u1 := (exactAt _ _ _ _ _).mp hs false 0 x (zeroCount _ _) f
    have u2 := (exactAt _ _ _ _ _).mp hs true n y (fullCount _ _) g
    exact Bool.false_ne_true (u1.symm.trans (e.trans (v.symm.trans u2)))
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨y,i,j⟩ := overlap s.act u.act m bad
  exact neq ((endpoints s P hs false y i).symm.trans (endpoints u Q hu true y j))

theorem criterion [Nonempty Y] (l : Bool) :
    allowed r n m K R a live l ↔ l=true ∧ ∃ t, equal K R a t ∧ separation r n m K R t := by
  classical
  constructor
  · rintro ⟨t,d,q,v,h⟩
    obtain ⟨lock,ok,w⟩ := need _ _ _ _ _ _ _ _ _ _ _ _ h
    refine ⟨lock,t,(readIff _ _ _ _).mp ⟨d,ok⟩,?_,?_⟩
    · intro i j x b c e
      exact (necessity _ _ n m (w i x b) (by rw [e];exact w j x c : works (r j) n m (q (t i) x) (v (t i)))).1
    · intro i j e
      obtain ⟨x,b⟩ := live i
      obtain ⟨y,c⟩ := live j
      exact finalCut n m _ _ _ (q (t j) y) _ (w i x b) (by rw [e];exact w j y c)
  · rintro ⟨rfl,t,z,h1,h2⟩
    obtain ⟨d,ok⟩ := (readIff _ _ _ _).mpr z
    obtain ⟨v,cutOK⟩ := chooseCut m K (fun i => (r i).act) t h2
    let q := fun j x y => decide (∃ i, R i x ∧ t i=j ∧ (counts n (r i).info).R true y)
    refine ⟨t,d,q,fun j => cut (v j),realize _ _ _ _ _ _ _ _ _ _ _ ok ?_⟩
    intro i x f
    apply (exactAt _ _ _ _ _).mpr
    intro b y z s o
    have eq : q (t i) x y=b := by
      cases b
      · apply decide_eq_false
        rintro ⟨j,u,e,w⟩
        have := h1 i j x f u e.symm
        simp [counts] at s w
        omega
      · exact decide_eq_true ⟨i,f,rfl,s⟩
    rw [eq] at o
    exact Twin.read _ _ _ (cutOK i) _ _ o
end Side
namespace Sharing
open SplitExample TestRig
def fits (n m K : Nat) := Side.allowed regime n m K observation id
    (fun _ => ⟨_,rfl⟩) true
theorem price (n m K : Nat) :
    fits n m K ↔ 2≤n ∧ 1≤m ∧ 2≤K := by
  rw [fits,Side.criterion]
  constructor
  · rintro ⟨_,t,v,h,f⟩
    have a : 0+1<n := h 0 0 0 rfl rfl rfl
    have b : 0+0<m := f 0 0 rfl
    have e : (t 0).val ≠ (t 1).val :=
      fun q => (by decide : (0:Mode)≠1) (v 0 1 0 rfl rfl (Fin.ext q))
    omega
  · rintro ⟨hn,hm,hk⟩
    refine ⟨rfl,fun i => Fin.castLE hk (low i),?_,?_,?_⟩
    · intro i j x a b e
      have z : i.val%2=j.val%2 := congrArg (@Fin.val K) e
      unfold observation at a b
      change i=j
      exact Fin.ext (by omega)
    · intro i j x a b _
      unfold observation at a b
      simp only [regime]
      split <;> split <;> simp <;> omega
    · intro i j _
      exact hm
theorem strict : fits 2 1 2 ∧ ¬ SplitExample.fits 2 1 2 := by
  rw [price,SplitExample.trade]; decide
end Sharing
namespace Sharing
open SplitExample TestRig
def lost (i : Mode) (x : Nat) := observation i x ∨ x=2
def missing (n m K : Nat) := Side.allowed regime n m K lost id
    (fun _ => ⟨2,.inr rfl⟩) true
theorem erased (n m K : Nat) :
    missing n m K ↔ 2≤n ∧ 1≤m ∧ 4≤K := by
  rw [missing,Side.criterion]
  constructor
  · rintro ⟨_,t,v,h,f⟩
    have a : 0+1<n := h 0 0 2 (.inr rfl) (.inr rfl) rfl
    have b : 0+0<m := f 0 0 rfl
    exact ⟨a,b,RCC17.sizeBound t (fun i j => v i j 2 (.inr rfl) (.inr rfl))⟩
  · rintro ⟨hn,hm,hk⟩
    have same {i j : Mode} (eq : Fin.castLE hk i=Fin.castLE hk j) : i=j :=
      Fin.ext (congrArg (@Fin.val K) eq)
    refine ⟨rfl,fun i => Fin.castLE hk i,fun _ _ _ _ _ e => same e,?_,?_⟩
    · intro i j x _ _ e
      rw [same e]
      simp only [regime]
      split <;> simp <;> omega
    · intro i j _
      exact hm
end Sharing
