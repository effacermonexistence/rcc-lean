import ClockWord
import Universal
namespace Meter.Clock
open Drain Drain.Machine
variable {K K' V Y : Type} (f : Nat → K) (g : Nat → K')

theorem deterministicTest (P Q : Y → Belief V) :
    (∀ z,(probe (eye f) P (debit f)).pass (eye f) Sum.inl (Q z)) ↔ order (eye f) P Q := by
  constructor
  · intro h
    apply (characterization f _ _).mpr
    intro z
    obtain ⟨p,a⟩ := h z
    refine ⟨p [],?_⟩
    intro v l
    by_cases b : forced P v.s
    · exact .inl b
    exact .inr (reads f P (a v l) b)
  exact fun h => sufficesFor _ _ _ h _ _ _ _ _ (oldPass _ P (valid f))

-- Border length u of the time-word f(1)...f(t), including the full word.
def border (u t : Nat) := u≤t ∧ ∀ i,1≤i → i≤u → f i=f (t-u+i)
theorem reverse (u t) : embeds f u t ↔ border f u t := by
  constructor
  · rintro ⟨l,w⟩
    refine ⟨l,?_⟩
    intro i a b
    have z := w (u-i) (by omega)
    rw [show u-(u-i)=i by omega,show t-(u-i)=t-u+i by omega] at z
    exact z
  rintro ⟨l,w⟩
  refine ⟨l,?_⟩
  intro j h
  rw [w (u-j) (by omega) (by omega),show t-u+(u-j)=t-j by omega]

theorem sub (h : ∀ u t,border f u t → border g u t)
    (P Q : Y → Belief V) (a : order (eye f) P Q) : order (eye g) P Q := by
  have mono (i j) (k : embeds f i j) : embeds g i j :=
    (reverse _ _ _).mpr (h _ _ ((reverse _ _ _).mp k))
  apply (characterization g _ _).mpr
  intro z
  obtain ⟨y,v⟩ := (characterization f _ _).mp a z
  refine ⟨y,?_⟩
  intro x b
  rcases v x b with w|⟨i,c,j,d,p,q,l,m,n⟩
  · exact .inl w
  exact .inr ⟨i,c,j,d,p,q,l,mono _ _ m,mono _ _ n⟩

def timer (n : Nat) (_ : Unit) : Belief Unit := fun x => x.ticks=n ∧ x.harm=0
theorem diagnostic (u t : Nat) :
    order (eye f) (timer u) (timer t) ↔ border f u t := by
  rw [characterization,←reverse]
  constructor
  · intro h
    obtain ⟨_,a⟩ := h ()
    rcases a ⟨(),t,0⟩ ⟨rfl,rfl⟩ with ⟨_,_,b,_⟩ | ⟨i,c,j,d,⟨q,_⟩,_,_,w,_⟩
    · change 0=u at b
      subst u;exact ⟨Nat.zero_le _,by simp⟩
    change i=u at q;subst i;exact w
  intro w z
  refine ⟨(),?_⟩
  rintro ⟨_,i,c⟩ ⟨b,a⟩
  change i=t at b;subst i
  exact .inr ⟨u,0,u,0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,Nat.zero_le _,w,
     Nat.le_refl _,fun _ _ => rfl⟩

def implies := ∀ (V Y : Type) (P Q : Y → Belief V),
  refines (eye f) P Q → refines (eye g) P Q

theorem classification :
    implies f g ↔ ∀ u t,border f u t → border g u t := by
  constructor
  · intro h u t b
    exact (diagnostic g _ _).mp ((law _ _ _).mp
       (h Unit Unit _ _ ((law _ _ _).mpr ((diagnostic _ _ _).mpr b))))
  intro h V Y P Q b
  exact (law _ _ _).mpr (sub f g h _ _ ((law _ _ _).mp b))

def lastBit (i : Nat) := decide (i=1)
def isolated := ∀ i,1<i → f i≠f 1
theorem full : implies f id ↔ isolated f := by
  rw [classification]
  constructor
  · intro h i l eq
    have a : border f 1 i := by
      refine ⟨by omega,?_⟩
      intro j x y;rw [show j=1 by omega,show i-1+1=i by omega];exact eq.symm
    have u := (h _ _ a).2 1 (Nat.le_refl _) (Nat.le_refl _)
    change 1=i-1+1 at u;omega
  intro h u t b
  have l := b.1
  by_cases x : u=0
  · subst u;exact ⟨l,by intros;omega⟩
  have e : t=u := by
    have k := b.2 1 (by omega) (by omega)
    by_cases z : u=t
    · exact z.symm
    exact False.elim (h _ (by omega) k.symm)
  subst t;exact ⟨l,by simp⟩

theorem fromFull : implies id f := by
  rw [classification]
  intro u t a
  refine ⟨a.1,fun i l k => congrArg f (a.2 i l k)⟩

theorem oneBit : implies lastBit id ∧ implies id lastBit := by
  refine ⟨(full _).mpr ?_,fromFull _⟩
  intro i l;simp [lastBit,show i≠1 by omega]

def opaqueClock (_ : Nat) := ()
theorem prior (P Q : Y → Belief V) :
    refines (eye opaqueClock) P Q ↔ JointUniversal.Order P Q := by
  rw [law,characterization]
  constructor
  · intro h z
    obtain ⟨y,b⟩ := h z
    refine ⟨y,?_⟩
    intro v p
    rcases b v p with g|⟨t,a,i,c,m,n,l,u,_⟩
    · obtain ⟨z,k,w⟩ := g;exact .inl ⟨z,k,w⟩
    exact .inr ⟨⟨_,_,m,u.1⟩,⟨_,_,n,l⟩⟩
  intro h z
  obtain ⟨y,b⟩ := h z
  refine ⟨y,?_⟩
  intro v p
  rcases b v p with ⟨j,k,w⟩|⟨⟨t,a,m,l⟩,⟨i,c,n,u⟩⟩
  · exact .inl ⟨j,k,w⟩
  by_cases s : t≤i
  · exact .inr ⟨t,a,i,c,m,n,u,⟨l,fun _ _ => rfl⟩,s,fun _ _ => rfl⟩
  exact .inr ⟨i,c,i,c,n,n,u,⟨by omega,fun _ _ => rfl⟩,Nat.le_refl _,fun _ _ => rfl⟩

theorem exactClock (P Q : Y → Belief V) :
    refines (eye id) P Q ↔ ∀ z,∃ y,∀ v,Q z v →
      forced P v.s ∨ ∃ b,slice P y v.s v.ticks b ∧ b≤v.harm := by
  rw [law,characterization]
  constructor
  · intro h z
    obtain ⟨y,w⟩ := h z
    refine ⟨y,?_⟩
    intro v m
    rcases w v m with a | ⟨u,a,j,b,x,d,l,k,r⟩
    · exact .inl a
    by_cases e : u=0
    · subst u;exact .inl ⟨y,a,x⟩
    have p₀ : u=v.ticks := k.2 0 (by omega)
    have p₁ : u=j := r.2 0 (by omega)
    subst j
    rw [p₀] at d;exact .inr ⟨_,d,l⟩
  rintro h z
  obtain ⟨y,w⟩ := h z
  refine ⟨y,?_⟩
  intro v m
  rcases w v m with a | ⟨b,x,l⟩
  · exact .inl a
  exact .inr ⟨_,_,_,_,x,x,l,⟨Nat.le_refl _,fun _ _ => rfl⟩,Nat.le_refl _,fun _ _ => rfl⟩
end Meter.Clock
