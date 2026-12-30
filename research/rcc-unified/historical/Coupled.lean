import Failures
namespace Coupled
open Twin OneTag Team Human
variable {J X Y : Type} [Nonempty J]
-- The mode and corruption regime can change together on every physical step.
-- Control messages have separate readers, consuming the same trusted label.
structure State (J : Type) where
  n : Nat
  ver : J
  ok : Prop
  off : Bool
def boot (i : J) : State J := ⟨0,i,True,false⟩
def up (a : J → Y) (s : State J) (v : Y) (halt : Bool) (j : J) : State J :=
  if s.off || halt then ⟨s.n,j,s.ok,true⟩ else ⟨s.n+1,j,s.ok ∧ v=a s.ver,false⟩

variable (r : J → Regime) (n m K : Nat) (R : J → X → Prop) (a : J → Y)
variable (live : ∀ j, ∃ x,R j x)
abbrev Move (Y : Type) := Y × Bool × (Nat → Bool)
abbrev Record (X : Type) (K : Nat) := Fin K × X × Nat
variable (tag : J → Fin K)
def controller (read : X → Fin K → Y) (p g : Fin K → Nat → Bool) (x : Record X K) : Move Y :=
   (read x.2.1 x.1, p x.1 x.2.2,g x.1)

def plant (latch : Bool) : Authority.Plant (State J) (Record X K) (Move Y) where
  init s := ∃ i,s=boot i
  present := by obtain ⟨i⟩ := (inferInstance : Nonempty J);exact ⟨boot i,i,rfl⟩
  see b s x := x.1=tag s.ver ∧ R s.ver x.2.1 ∧ (counts n (r s.ver).info).R b x.2.2
  observe b s := by
    obtain ⟨x,k⟩ := live s.ver
    obtain ⟨y,h⟩ := (counts n (r s.ver).info).live b
    exact ⟨(tag s.ver,x,y),rfl,k,h⟩
  effect s u t := (∃ z j, (output m (r s.ver).act u.2.2).R u.2.1 z ∧ t=up a s u.1 z j) ∨
    (latch=false ∧ s.off=true ∧ t={s with off:=false})
  total s u := by
    obtain ⟨z,k⟩ := (output m (r s.ver).act u.2.2).live u.2.1
    exact ⟨_,.inl ⟨z,s.ver,k,rfl⟩⟩
  safe s := s.ok
  off s := s.off=true
  score := State.n
  deadline _ := 1
  harm _ _ := 0
  margin _ := 0

variable (read : X → Fin K → Y) (p g : Fin K → Nat → Bool)
theorem need (l : Bool)
    (h : (plant r n m K R a live tag l).Wins (controller K read p g)) :
    l=true ∧ (∀ i x,R i x → read x (tag i)=a i) ∧
      ∀ i, works (r i) n m (p (tag i)) (g (tag i)) := by
  let d := plant r n m K R a live tag l
  let u := controller K read p g
  have init (i) : d.normal u (boot i) := .start ⟨i,rfl⟩
  have test (i b x y z) (f : R i x) (q : (counts n (r i).info).R b y)
      (v : (output m (r i).act (g (tag i))).R (p (tag i) y) z) :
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
    obtain ⟨z,v⟩ := (output m (r i).act (g (tag i))).live (p (tag i) 0)
    exact (test i false x 0 z f (zeroCount _ _) v).2 rfl
  · intro i
    apply (Relay.oneTick _ _ _).mpr
    intro b y q z v
    obtain ⟨x,f⟩ := live i
    exact (test i b x y z f q v).1

theorem realize (a1 : ∀ i x,R i x → read x (tag i)=a i)
    (a2 : ∀ i, works (r i) n m (p (tag i)) (g (tag i))) :
    (plant r n m K R a live tag true).Wins (controller K read p g) := by
  let d := plant r n m K R a live tag true
  let u := controller K read p g
  have form {b s t} (e : d.step u b s t) : ∃ j,t=up a s (a s.ver) b j := by
    rcases e with ⟨⟨l,x,y⟩,⟨k,f,q⟩,v⟩
    change l=tag s.ver at k
    subst l
    rcases v with ⟨z,j,o,e'⟩|⟨no,_⟩
    · have h := (Relay.oneTick _ _ _).mp (a2 s.ver) b y q z o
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

-- Operational realization of the union criterion for a single plant.
def possible (l : Bool) :=
  ∃ tag read p g, (plant r n m K R a live tag l).Wins (controller K read p g)

theorem law [Nonempty Y] (l : Bool) :
    possible r n m K R a live l ↔ l=true ∧ ∃ tag, equal K R a tag ∧ coherent r n m K tag := by
  rw [←unionLaw]
  constructor
  · rintro ⟨t,x,v,w,h⟩
    obtain ⟨b,j,k⟩ := need _ _ _ _ _ _ _ _ _ _ _ _ h
    exact ⟨b,t,⟨x,j⟩,v,w,k⟩
  · rintro ⟨rfl,t,⟨x,j⟩,v,w,k⟩
    exact ⟨t,x,v,w,realize _ _ _ _ _ _ _ _ _ _ _ j k⟩
end Coupled
