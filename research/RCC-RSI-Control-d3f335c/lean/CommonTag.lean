import BoxControl
namespace OneTag
open Twin
variable {J X Y : Type} (r : J → Regime) (n m K : Nat)
variable (R : J → X → Prop) (a : J → Y) (t : J → Fin K)
def decode := ∃ read : X → Fin K → Y, ∀ i x, R i x → read x (t i)=a i
def equal := ∀ i j x,R i x → R j x → t i=t j → a i=a j
def coherent := ∀ i j,t i=t j → compatible (r i) (r j) n m
def imposes := ∃ (p g : Fin K → Nat → Bool), ∀ i,works (r i) n m (p (t i)) (g (t i))

theorem readIff [Nonempty Y] : decode K R a t ↔ equal K R a t := by
  classical
  constructor
  · rintro ⟨p,h⟩ i j x k b e
    rw [←h i x k,←h j x b,e]
  · intro h
    let P := fun x k i => R i x ∧ t i=k
    let read := fun x k => if u : ∃ i,P x k i then a u.choose else Classical.ofNonempty
    refine ⟨read,?_⟩
    intro i x e
    have p : ∃ j,P x (t i) j := ⟨i,e,rfl⟩
    simp only [read,dif_pos p]
    exact h _ _ x p.choose_spec.1 e p.choose_spec.2

theorem enforceIff : imposes r n m K t ↔ coherent r n m K t := by
  constructor
  · rintro ⟨p,g,h⟩ i j e
    exact Twin.necessity _ _ _ _ (h i) (by rw [e];exact h j)
  · intro h
    obtain ⟨u,w⟩ := chooseCut n K (fun i => (r i).info) t (fun i j l => (h i j l).1)
    obtain ⟨v,y⟩ := chooseCut m K (fun i => (r i).act) t (fun i j l => (h i j l).2)
    exact ⟨fun j => cut (u j),fun j => cut (v j),fun i =>
      sufficesAt _ _ _ (u (t i),v (t i)) ⟨w i,y i⟩⟩

-- For arbitrary physical outputs, the relay is not the vote count.
-- This theorem applies exactly to the two-stage count subfamily.
def joint :=
  ∃ t, decode K R a t ∧ imposes r n m K t
theorem unionLaw [Nonempty Y] :
    joint r n m K R a ↔ ∃ t, equal K R a t ∧ coherent r n m K t := by
  simp only [joint,readIff,enforceIff]

-- A common label fixed before the fault also has to work for each timed packet.
-- This version is offline: R can be a full report and a is an entire path.
open RCC17 (Path)
def packet (l : J → Path) (b : Nat → Nat) (k : Nat) :=
  ∃ send : X → Fin K → Joint.Packet b k, ∀ i w u x y, R w x → R u y →
    Joint.same (send x (t w)) (send y (t u)) i → l w i=l u i

theorem timed [Nonempty J] (live : ∀ w, ∃ x,R w x) (l : J → Path) (b : Nat → Nat) (k : Nat) :
    (∃ t,packet K R t l b k ∧ imposes r n m K t) ↔
    Joint.Wire l b k ∧ ∃ t, equal K R l t ∧ coherent r n m K t := by
  classical
  constructor
  · rintro ⟨tag,⟨send,h⟩,p⟩
    have z : Joint.Protocol R l b K k := ⟨tag,send,h⟩
    refine ⟨((Joint.splitCost R live l b K k).mp z).2,
      tag,?_,(enforceIff _ _ _ _ _).mp p⟩
    intro w u x a1 a2 e
    funext i
    exact h i w u x x a1 a2 (by rw [e];exact ⟨rfl,fun _ _ => rfl⟩)
  · rintro ⟨⟨f,q⟩,tag,a1,a2⟩
    let P := fun x j w => R w x ∧ tag w=j
    let rep := fun x j => if h : ∃ w,P x j w then h.choose else Classical.ofNonempty
    have eq (w x) (h : R w x) : l (rep x (tag w)) = l w := by
      have p : ∃ i,P x (tag w) i := ⟨w,h,rfl⟩
      simp only [rep,dif_pos p]
      exact a1 _ _ _ p.choose_spec.1 h p.choose_spec.2
    refine ⟨tag,⟨fun x j => f (rep x j),?_⟩,(enforceIff _ _ _ _ _).mpr a2⟩
    intro i w u x y a3 a4 e
    rw [←eq _ _ a3,←eq _ _ a4]
    exact q i _ _ e

theorem full [Nonempty J] (live : ∀ w, ∃ x,R w x) (l : J → Path) (rich : RCC17.Full l)
    (b : Nat → Nat) (k : Nat) :
    (∃ t,packet K R t l b k ∧ imposes r n m K t) ↔
    (∀ h,RCC18.Raw.messages b h ≤ k) ∧ ∃ t,equal K R l t ∧ coherent r n m K t := by
  rw [timed _ _ _ _ _ live,Joint.wireFull _ rich]
end OneTag
