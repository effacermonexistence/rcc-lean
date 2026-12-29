import ReserveBridge

namespace Twin
open Relay
-- Corruption radius indexed by the truth at the corresponding bank.
structure Radius where
  lo : Nat
  hi : Nat
structure Regime where
  info : Radius
  act : Radius

def counts (n : Nat) (f : Radius) : Channel Nat where
  R b x := x≤n ∧ if b then n-x≤f.hi else x≤f.lo
  live b := by
    cases b
    · exact ⟨0,by simp⟩
    · exact ⟨n,by simp⟩
def output (m : Nat) (e : Radius) (g : Nat → Bool) : Actuator Bool where
  R b y := ∃ z, (counts m e).R b z ∧ g z=y
  live b := by
    obtain ⟨z,h⟩ := (counts m e).live b
    exact ⟨_,z,h,rfl⟩
def inRange (f : Radius) (n x : Nat) := f.lo≤x ∧ x+f.hi<n
def inside (s : Regime) (n m : Nat) (x : Nat × Nat) :=
   inRange s.info n x.1 ∧ inRange s.act m x.2
def compatible (s t : Regime) (n m : Nat) :=
   s.info.lo+t.info.hi<n ∧ s.act.lo+t.act.hi<m
def works (s : Regime) (n m : Nat) (p g : Nat → Bool) :=
   (plant (counts n s.info) (output m s.act g)).Wins p

theorem exactAt (s : Regime) (n m : Nat) (p g : Nat → Bool) :
    works s n m p g ↔ ∀ b x y,(counts n s.info).R b x →
      (counts m s.act).R (p x) y → g y=b := by
  rw [works,oneTick]
  exact ⟨fun h b x y a e => h b x a (g y) ⟨y,e,rfl⟩,
    fun h b x a z t => by obtain ⟨y,q,w⟩ := t; exact w.symm.trans (h b x y a q)⟩

theorem zeroCount (f : Radius) (n : Nat) : (counts n f).R false 0 := by simp [counts]
theorem fullCount (f : Radius) (n : Nat) : (counts n f).R true n := by simp [counts]
theorem overlap (a d : Radius) (n : Nat) (b : n≤a.lo+d.hi) :
    ∃ x, (counts n a).R false x ∧ (counts n d).R true x := by
  refine ⟨n-d.hi,?_⟩;simp [counts];omega

-- A shared pair of arbitrary Boolean maps may invert its intermediate bit.
-- We derive compatibility without assuming the maps are thresholds.
theorem necessity (s t : Regime) (n m : Nat) {p g}
    (u : works s n m p g) (v : works t n m p g) : compatible s t n m := by
  have a := (exactAt _ _ _ _ _).mp u
  have b := (exactAt _ _ _ _ _).mp v
  have distinct {x y} (z : (counts n s.info).R false x) (q : (counts n t.info).R true y) :
      p x ≠ p y := by
    intro eq
    cases h : p x
    · have l := a false x 0 z (h.symm ▸ zeroCount _ _)
      have j := b true y 0 q ((eq.symm.trans h).symm ▸ zeroCount _ _)
      exact Bool.noConfusion (l.symm.trans j)
    · have l := a false x m z (h.symm ▸ fullCount _ _)
      have j := b true y m q ((eq.symm.trans h).symm ▸ fullCount _ _)
      exact Bool.noConfusion (l.symm.trans j)
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨x,r,j⟩ := overlap _ _ _ bad
    exact distinct r j rfl
  · apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨x,r,j⟩ := overlap _ _ _ bad
    have diff := distinct (zeroCount _ _) (fullCount _ _)
    cases h : p 0 <;> cases k : p n
    · exact diff (h.trans k.symm)
    · have i := a false 0 x (zeroCount _ _) (h.symm ▸ r)
      have l := b true n x (fullCount _ _) (k.symm ▸ j)
      exact Bool.noConfusion (i.symm.trans l)
    · have i := a true n x (fullCount _ _) (k.symm ▸ r)
      have l := b false 0 x (zeroCount _ _) (h.symm ▸ j)
      exact Bool.noConfusion (l.symm.trans i)
    · exact diff (h.trans k.symm)

def cut (t x : Nat) := decide (t<x)
theorem read (f : Radius) (n t : Nat) (k : inRange f n t)
    (b : Bool) (x : Nat) (h : (counts n f).R b x) : cut t x=b := by
  unfold inRange at k
  cases b <;> simp [counts] at h <;> simp [cut] <;> omega
theorem sufficesAt (s : Regime) (n m : Nat) (t : Nat × Nat) (h : inside s n m t) :
    works s n m (cut t.1) (cut t.2) := by
  apply (exactAt _ _ _ _ _).mpr
  intro b x y a v
  rw [read _ _ _ h.1 _ _ a] at v
  exact read _ _ _ h.2 _ _ v

variable {J : Type} (s : J → Regime) (n m K : Nat)
def code := ∃ (tag : J → Fin K) (p g : Fin K → Nat → Bool),
    ∀ i, works (s i) n m (p (tag i)) (g (tag i))
def colors := ∃ tag : J → Fin K, ∀ i j, tag i=tag j → compatible (s i) (s j) n m
def pierce := ∃ points : Fin K → Nat × Nat, ∀ i, ∃ k, inside (s i) n m (points k)

theorem chooseCut (f : J → Radius) (t : J → Fin K)
    (h : ∀ i j, t i=t j → (f i).lo+(f j).hi<n) :
    ∃ u : Fin K → Nat, ∀ i,inRange (f i) n (u (t i)) := by
  classical
  let P := fun j x => x=0 ∨ ∃ i,t i=j ∧ (f i).lo=x
  have bound (j) := Human.largest (P j) (Or.inl rfl) n (by
    rintro _ (rfl|⟨i,_,rfl⟩)
    · omega
    have := h i i rfl;omega)
  refine ⟨fun j => (bound j).choose,?_⟩
  intro i
  have c := (bound (t i)).choose_spec
  refine ⟨c.2 _ (Or.inr ⟨i,rfl,rfl⟩),?_⟩
  dsimp only
  rcases c.1 with z|⟨l,k,w⟩
  · have := h i i rfl;omega
  · rw [←w];exact h l i k

theorem toBoxes (h : colors s n m K) : pierce s n m K := by
  obtain ⟨t,l⟩ := h
  obtain ⟨u,r⟩ := chooseCut n K (fun i => (s i).info) t (fun i j e => (l i j e).1)
  obtain ⟨v,q⟩ := chooseCut m K (fun i => (s i).act) t (fun i j e => (l i j e).2)
  exact ⟨fun j => (u j,v j),fun i => ⟨t i,r i,q i⟩⟩
theorem fromBoxes (h : pierce s n m K) : code s n m K := by
  classical
  obtain ⟨x,a⟩ := h
  exact ⟨fun i => (a i).choose,fun l => cut (x l).1,fun l => cut (x l).2,
    fun i => sufficesAt _ _ _ _ (a i).choose_spec⟩
theorem coloring : code s n m K ↔ colors s n m K := by
  constructor
  · rintro ⟨t,p,g,h⟩
    refine ⟨t,fun i j e => necessity _ _ _ _ (h i) ?_⟩
    rw [e];exact h j
  exact fun h => fromBoxes _ _ _ _ (toBoxes _ _ _ _ h)
theorem price : code s n m K ↔ pierce s n m K :=
  ⟨fun h => toBoxes _ _ _ _ ((coloring _ _ _ _).mp h),fromBoxes _ _ _ _⟩
end Twin
