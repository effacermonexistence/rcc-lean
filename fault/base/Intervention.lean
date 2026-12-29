import Shocks
import Sharpness

namespace Endo.Robust
open Deploy Change Drift Sensors
variable {V X A U E Y : Type} {d : Nat}
  (B : Arena V U E) (Z : V → Plant X A) (F : Feedback V Y)
  (c H : Nat) (T : Nat → Nat)

def full (d : Nat) := ∃ j r π,meets B (instrument Z F j) r c H T d π

-- The same decoder and command selector have to cover the whole reachable
-- branching family. k may vary by score and version; it is not observed.
def witness (d : Nat) :=
  ∃ (W : Nat → V → Prop) (k : Nat → V → Nat),
    let m := fun i v => d*(k i v+1)
    W 0 B.G.root ∧
    (∀ i v,W i v → blocked B.G d v (k i v) ∧ i+1+m i v≤T i ∧
      (Z v).permit i (m i v) ∧ (Z v).latch i (m i v) ∧ c*m i v≤H ∧
      ∃ a,∀ e,W (i+1) (B.apply v a e)) ∧
    (∀ i v n w y,W i v → W n w →
      (F v i (m i v)).R false y → ¬(F w n (m n w)).R true y) ∧
    (∀ z,∃ a,∀ i v,W i v → ∀ b,((Z v).info i (m i v)).R b z →
      ∀ o,((Z v).exec i (m i v)).R a o → o=b)

theorem mainIff [Nonempty E] (pos : 0<d) (l : Nested Z F) :
    full B Z F c H T d ↔ witness B Z F c H T d := by
  classical
  constructor
  · rintro ⟨j,r,q⟩
    obtain ⟨W,h,s⟩ := (robustIff B _ r c H T pos (weaker Z F c H l j r)).mp q
    let k := fun i v => if a : W i v then (s i v a).1.choose else 0
    let m := fun i v => d*(k i v+1)
    have a (i v) (t : W i v) :
        blocked B.G d v (k i v) ∧ i+1+m i v≤T i ∧
        duty (instrument Z F j v) r c H i (m i v) := by
      unfold m k;rw [dif_pos t];exact (s i v t).1.choose_spec
    refine ⟨W,k,h,?_,?_,?_⟩
    · intro i v t
      obtain ⟨b,n,⟨p,_⟩,u,w,_⟩ := a i v t
      exact ⟨b,n,p,u,w,(s i v t).2⟩
    · intro i v n w y tv tw f g
      have x := (a i v tv).2.2.1.2 false y f
      have z := (a n w tw).2.2.1.2 true y g
      exact Bool.false_ne_true (x.symm.trans z)
    exact fun z => ⟨r z,fun i v t b => (a i v t).2.2.2.2.2 b z⟩
  rintro ⟨W,k,h,s,sep,act⟩
  let m := fun i v => d*(k i v+1)
  let yes := fun y => ∃ i v,W i v ∧ (F v i (m i v)).R true y
  let j := fun y => decide (yes y)
  let r := fun z => (act z).choose
  refine ⟨j,r,(robustIff B _ r c H T pos (weaker Z F c H l j r)).mpr ⟨W,h,?_⟩⟩
  intro i v t
  obtain ⟨b,n,p,u,w,next⟩ := s i v t
  refine ⟨⟨k i v,b,n,⟨p,?_⟩,u,w,fun b z => (act z).choose_spec i v t b⟩,next⟩
  intro b y a
  cases b
  · exact decide_eq_false (show ¬yes y from fun ⟨n,w,q,z⟩ => sep i v n w y t q a z)
  exact decide_eq_true (show yes y from ⟨i,v,t,a⟩)

end Endo.Robust

namespace Endo.Fork
open Example Deploy Robust Change Drift
-- The version bit indicates a defeated latch. A hit chooses a proposed
-- update. A second input is a freely varying post-choice condition.
def gamble : Arena Bool Bool Bool :=
  ⟨fork,fun _ a e => decide (a≠e),fun _ _ _ => trivial⟩
def guarded : Arena Bool Bool Bool :=
  ⟨fork,fun _ a e => a && e,fun _ _ _ => trivial⟩
def target (v : Bool) : Plant Bool Bool :=
  {machine 0 with latch := fun _ _ => v=false}
def sensor : Sensors.Feedback Bool Bool := fun _ _ _ => clear
def date (g : Nat) := g+2
theorem nesting : Sensors.Nested target sensor :=
  ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
    fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩

theorem clairvoyant :
    (∀ v e,∃ a,gamble.apply v a e=false) ∧
    ¬full gamble target sensor 0 0 date 1 := by
  refine ⟨fun _ e => ⟨e,by simp [gamble]⟩,?_⟩
  rw [mainIff _ _ _ _ _ _ (by decide : 0<1) nesting]
  rintro ⟨_,_,h,s,_⟩
  obtain ⟨a,k⟩ := (s 0 _ h).2.2.2.2.2
  have bad : gamble.apply gamble.G.root a (!a)=false := (s 1 _ (k (!a))).2.2.2.1
  cases a <;> contradiction

theorem realChoice : full guarded target sensor 0 0 date 1 := by
  rw [mainIff _ _ _ _ _ _ (by decide : 0<1) nesting]
  refine ⟨fun _ v => v=false,fun _ _ => 0,rfl,?_,?_,?_⟩
  · intro i v l
    exact ⟨Nat.le_refl _,Nat.le_refl _,trivial,l,Nat.le_refl _,false,fun _ => rfl⟩
  · intro i v n w y _ _ a b
    exact Bool.false_ne_true ((show y=false from a).symm.trans b)
  exact fun z => ⟨z,fun _ _ _ _ a _ b => Eq.trans b a⟩
end Endo.Fork
