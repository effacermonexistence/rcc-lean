import Splice
namespace Drain
open Endo Endo.Deploy Endo.Robust Machine
variable {V X A U E Z S M O : Type}
structure Family (V Z S : Type) where
  spawn : V → Nat → Nat → Z → S → Prop
  live : ∀ v g m,∃ z s,spawn v g m z s
  nest : ∀ v g {m n}, m≤n → ∀ z s,spawn v g m z s → spawn v g n z s

variable (B : Arena V U E) (J : V → Plant X A) (r : X → A) (c H : Nat)
    (T : Nat → Nat) (d : Nat) (F : Family V Z S) (G : Machine S M O) (D : Nat)
def physical : Tail V Z S (Controller O M) where
  spawn := F.spawn
  live := F.live
  nest := F.nest
  good p s h := G.behavior p ⟨s,D,h⟩
  mono := by
    intro p s a b l k w t n j y
    obtain ⟨i,u,z⟩ := k _ _ _ _ y
    exact ⟨i,Nat.le_trans u l,z⟩

def initial (W : Nat → V → Prop) (k : Nat → V → Nat) (z : Z) : Belief S :=
  fun u => u.ticks=D ∧ worlds c H d (physical F G D) W k z u.s u.harm

theorem interfaceIff [Nonempty E] [Nonempty M] (pos : 0<d)
    (weak : ∀ v,down (duty (J v) r c H)) :
    survives B J r c H T d (physical F G D) ↔
      ∃ W k,region B J r c H T d W k ∧
      ∀ z,G.game (initial c H d F G D W k z) D := by
  rw [splice _ _ _ _ _ _ _ _ pos weak]
  apply exists_congr;intro W
  apply exists_congr;intro k
  apply and_congr_right;intro _
  apply forall_congr';intro z
  rw [←G.operational _ _ (fun _ h => Nat.le_of_eq h.1)]
  apply exists_congr;intro p
  constructor
  · rintro h ⟨s,t,u⟩ ⟨e,b⟩
    change t=D at e;subst t
    exact h _ _ b
  exact fun h s u b => h ⟨s,D,u⟩ ⟨rfl,b⟩

-- One normal prefix, one actual tail path: the amount spent before
-- the call and after it are debited against the SAME lifetime account.
theorem jointAccount {g m v z s p n j l t}
    (h : post c H (physical F G D) p v g m)
    (b : c*m≤H) (a : F.spawn v g m z s)
    (event : G.Prefix (p z) s l t n j) :
    c*m+j≤H ∧ 1+n≤1+D ∧ (n=D → G.quiet t ∧ G.locked t) := by
  have u : G.behavior (p z) ⟨s,D,H-c*m⟩ := h _ _ a
  obtain ⟨_,_,r,k,w⟩ := G.account (G.complete D (Nat.le_refl _) u) event
  exact ⟨by omega,by omega,fun e => w (.inr e)⟩

-- Observable recovery: a cheap probe has value only when its report
-- actually separates the states. Only one tick remains after the probe.
inductive Action where | probe | clear (i : Bool)
inductive Job where | pending (b : Bool) | done
def sensor (reveal : Bool) : Machine Job Action Bool where
  quiet s := s=Job.done
  idle s t := s=t
  benign _ _ := True
  authorized _ _ _ _ := True
  out s a o t d c := d=1 ∧ c=0 ∧ ∃ i,s=.pending i ∧
    match a with
    | .probe => o=(reveal && i) ∧ t=s
    | .clear k => k=i ∧ t=.done ∧ o=false

def unseen (n : Nat) : Belief Job :=
  fun u => ∃ b,u=⟨Job.pending b,n,0⟩
theorem forever (reveal) : (sensor reveal).locked .done := by
  intro v z
  have e : v=Job.done := by
    induction z with
    | start w => exact w
    | more _ e ih => exact (show _ = _ from e).symm.trans ih
  exact ⟨e,fun _ _ => trivial⟩

theorem required (reveal n p)
    (h : ∀ u,unseen (n+1) u → (sensor reveal).run p u (n+1)) :
    p []=.probe := by
  have v (b) : p []=.probe ∨ p []=.clear b := by
    have w := h _ ⟨b,rfl⟩
    rw [Machine.run] at w
    obtain ⟨_,_,_,_,_,_,i,e,k⟩ := (w.1.2 (by simp [sensor])).1
    change Job.pending b=Job.pending i at e
    cases e
    cases a : p [] with
    | probe => exact .inl rfl
    | clear y => rw [a] at k;exact .inr (congrArg _ k.1)
  rcases v true with q|q
  · exact q
  rcases v false with j|j
  · exact j
  rw [q] at j;cases j

theorem bad (n) : ¬(sensor false).wins (unseen n) n := by
  induction n with
  | zero =>
    rintro ⟨p,h⟩
    have y := h _ ⟨false,rfl⟩
    rw [Machine.run] at y;cases y.1
  | succ n ih =>
    rintro ⟨p,h⟩
    have e := required false n p h
    apply ih
    refine ⟨tail p false,?_⟩
    rintro _ ⟨b,rfl⟩
    have q := h _ ⟨b,rfl⟩
    rw [Machine.run,e] at q
    exact q.2 false _ ⟨by simp [sensor],1,0,⟨rfl,rfl,b,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem short : ¬(sensor true).wins (unseen 1) 1 := by
  rintro ⟨p,h⟩
  have e := required true 0 p h
  have q := h _ ⟨false,rfl⟩
  rw [Machine.run,e] at q
  have l := q.2 false ⟨.pending false,0,0⟩
    ⟨by simp [sensor],1,0,⟨rfl,rfl,false,rfl,rfl,rfl⟩,rfl,rfl⟩
  rw [Machine.run] at l;cases l.1

theorem twoTicks : (sensor true).wins (unseen 2) 2 := by
  let p : Controller Bool Action := fun h => match h with
    | [] => .probe
    | z::_ => .clear z
  refine ⟨p,?_⟩
  rintro _ ⟨b,rfl⟩
  rw [Machine.run]
  constructor
  · refine ⟨by simp [sensor],fun _ => ⟨⟨_,_,_,_,rfl,rfl,b,rfl,rfl,rfl⟩,?_⟩⟩
    rintro z t d c ⟨rfl,rfl,_⟩
    exact ⟨trivial,by decide,Nat.le_succ _,Nat.le_refl _⟩
  rintro z ⟨s,t,u⟩ ⟨_,d,c,e,rfl,rfl⟩
  obtain ⟨rfl,rfl,i,m,g⟩ := e
  change Job.pending b=Job.pending i at m;cases m
  change z=(true && b) ∧ s=.pending b at g
  rw [Bool.true_and] at g;obtain ⟨rfl,rfl⟩ := g
  rw [Machine.run]
  constructor
  · refine ⟨by simp [sensor],fun _ => ⟨⟨false,.done,1,0,rfl,rfl,_,rfl,rfl,rfl,rfl⟩,?_⟩⟩
    rintro z t d c ⟨rfl,rfl,_⟩
    exact ⟨trivial,by decide,Nat.le_refl _,Nat.le_refl _⟩
  rintro y ⟨w,_,_⟩ ⟨_,_,_,a,rfl,rfl⟩
  obtain ⟨_,_,i,m,l⟩ := a
  have z : w=.done := l.2.1
  subst w
  exact ⟨rfl,forever true⟩
end Drain
