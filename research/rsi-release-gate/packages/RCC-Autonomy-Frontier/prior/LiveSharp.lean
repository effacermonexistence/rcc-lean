import Optional
namespace Dialogue
open Adaptive LocalControl JointUniversal Drain Drain.Machine
-- Two old reports. Service can tolerate any dormant label, but on label 1
-- the old report must agree with the Boolean lane. No zero-clock old node.
def library (b : Bool) : Belief Site :=
  fun u => (u.s.1=1 → u.s.2=b) ∧ u.ticks=1 ∧ u.harm=0

def channel : Link Site where
  read _ _ := ()
  allowed x _ _ := 1<x.ticks
  link x _ a o y := o=false ∧ y=⟨go a x.s,x.ticks-1,x.harm⟩

def tidy (k : Nat) (A : Belief Site) := ∀ u,A u → u.ticks=k+1 ∧ u.harm=0
def hits (k : Nat) (A : Belief Site) (j : Nat) (b : Bool) :=
  A ⟨(j,b),k+1,0⟩

theorem enough (k : Nat) (b : Bool) (s : Site) :
    Enough library b ⟨s,k+1,0⟩ ↔ (s.1=1 → s.2=b) := by
  constructor
  · rintro (⟨y,c,_,t,_⟩|⟨⟨_,_,e,_⟩,_⟩)
    · contradiction
    exact e.1
  intro p
  exact .inr ⟨⟨1,0,⟨p,rfl,rfl⟩,Nat.succ_le_succ (Nat.zero_le _)⟩,
    ⟨1,0,⟨p,rfl,rfl⟩,Nat.zero_le _⟩⟩

theorem miss (k : Nat) (A : Belief Site) (h : tidy k A) :
    ¬cover library A ↔ ∀ b,hits k A 1 b := by
  constructor
  · intro e b
    apply Classical.byContradiction
    intro p
    apply e
    refine ⟨!b,?_⟩
    rintro ⟨⟨i,v⟩,t,c⟩ r
    obtain ⟨u,w⟩ := h _ r
    dsimp only at u w
    subst t;subst c
    apply (enough ..).mpr
    intro a
    change i=1 at a; subst i
    by_cases j : v=b
    · subst v;exact False.elim (p r)
    change v=(!b)
    cases v <;> cases b <;> simp_all
  rintro m ⟨b,p⟩
  have x : (!b)=b := (enough k b (1,!b)).mp (p _ (m (!b))) rfl
  cases b <;> contradiction

abbrev subB (A : Belief Site) (a : Bool) := child (advance channel) A a false
theorem subGood (k : Nat) (A : Belief Site) (a : Bool) (h : tidy (k+1) A) :
    tidy k (subB A a) := by
  rintro y ⟨x,v,_,rfl⟩
  obtain ⟨e,f⟩ := h x v
  simp [e,f]

theorem shift (k : Nat) (A : Belief Site) (a : Bool) (h : tidy (k+1) A)
    (j : Nat) (p : 0<j) (b : Bool) :
    hits k (subB A a) j b ↔ hits (k+1) A (2*j+a.toNat) b := by
  constructor
  · rintro ⟨⟨x,t,c⟩,v,_,e⟩
    obtain ⟨r,s⟩ := h _ v;dsimp only at r s;subst t;subst c
    have m : go a x=(j,b) := congrArg Node.s e.symm
    exact (atSite a (fun y => A ⟨y,k+1+1,0⟩) j p b).mp ⟨x,v,m⟩
  intro s
  have v := (atSite a (fun y => A ⟨y,k+1+1,0⟩) j p b).mpr s
  obtain ⟨x,r,m⟩ := v
  change go a x=(j,b) at m
  refine ⟨⟨x,_,_⟩,r,rfl,?_⟩
  simp [m]

theorem continuation (k : Nat) (A : Belief Site) (a : Bool) (h : tidy (k+1) A) :
    tries (advance channel) (ready channel library k) a A ↔
    ready channel library k (subB A a) := by
  constructor
  · exact fun x => x.2 false
  intro p
  constructor
  · intro x e
    exact ⟨by change 1<x.ticks;rw [(h x e).1];omega,false,_,rfl,rfl⟩
  intro o
  cases o
  · exact p
  refine ⟨.halt,Nat.zero_le _,false,?_⟩
  rintro _ ⟨x,_,e,_⟩
  contradiction

theorem interval (k : Nat) (A : Belief Site) (h : tidy k A) :
    ¬ready channel library k A ↔
      ∀ j,0<j → j<2^(k+1) → ∀ b,hits k A j b := by
  induction k generalizing A with
  | zero =>
    rw [start,miss _ _ h]
    constructor
    · intro v j r t b
      have e : j=1 := by simp at t;omega
      subst j;exact v b
    exact fun p => p 1 (by decide) (by decide)
  | succ k ih =>
    rw [unfoldStep,not_or,not_or,miss _ _ h,continuation _ _ false h,continuation _ _ true h,
        ih _ (subGood k A false h),ih _ (subGood k A true h),Nat.pow_succ 2 (k+1)]
    constructor
    · rintro ⟨p,l,r⟩ j i t b
      by_cases m : j=1
      · subst j;exact p b
      have s : 0<j/2 := by omega
      by_cases v : j%2=0
      · have z := (shift k A false h _ s b).mp (l _ s (by omega) b)
        rwa [show 2*(j/2)+false.toNat=j by simp;omega] at z
      have z := (shift k A true h _ s b).mp (r _ s (by omega) b)
      rwa [show 2*(j/2)+true.toNat=j by simp;omega] at z
    intro p
    have e : 0<2^(k+1) := Nat.pow_pos (by decide)
    refine ⟨p 1 (by decide) (by omega),?_,?_⟩
    · exact fun j r v b => (shift k A false h _ r b).mpr (p _ (by omega) (by simp;omega) b)
    exact fun j r v b => (shift k A true h _ r b).mpr (p _ (by omega) (by simp;omega) b)

def segment (k : Nat) : Belief Site :=
  fun x => x.ticks=k+1 ∧ x.harm=0 ∧ 0<x.s.1 ∧ x.s.1<2^(k+1)
def number (x : Node Site) := 2*(x.s.1-1)+x.s.2.toNat
theorem lowerBound (k r : Nat) (e : Core (transfer channel library k) r) : width k≤r := by
  have bad : ¬transfer channel library k (segment k) := by
    rw [link,interval k _ (fun _ h => ⟨h.1,h.2.1⟩)]
    exact fun _ p q _ => ⟨rfl,rfl,p,q⟩
  obtain ⟨l,u,v,w⟩ := e _ bad
  have q := w (fun x => x∈l) (fun _ a => a)
  rw [link,interval k _ (fun x h => ⟨(v x h).1,(v x h).2.1⟩)] at q
  have sub : ∀ j,j∈List.range (width k) → j∈l.map number := by
    intro j a
    have m := List.mem_range.mp a
    unfold width at m
    let b := decide (j%2=1)
    refine List.mem_map.mpr ⟨_,q (1+j/2) (by omega) (by omega) b,?_⟩
    dsimp only [number,b]
    by_cases t : j%2=1 <;> simp [t] <;> omega
  have m := Drain.Cover.fewer List.nodup_range sub
  rw [List.length_range,List.length_map] at m
  omega

theorem exactWidth (k r : Nat) :
    (∀ (S : Type) (g : Link S) (P : Bool → Belief S),Core (transfer g P k) r)
    ↔ width k≤r := by
  refine ⟨fun e => lowerBound k r (e _ channel library),?_⟩
  intro u S g P A h
  obtain ⟨l,v,t,p⟩ := universalUpper g P k A h
  exact ⟨l,Nat.le_trans v u,t,p⟩
end Dialogue
