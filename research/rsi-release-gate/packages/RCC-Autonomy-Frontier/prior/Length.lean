import LiveSharp
namespace Dialogue
open Adaptive LocalControl JointUniversal Drain Drain.Machine
variable {S : Type}

-- Same channel and goal as optional transfer, but EXACTLY k steps.
-- Impossible report branches are harmless for empty beliefs.
def fixed (g : Link S) (P : Bool → Belief S) (n : Nat) :=
  ok (advance g) (cover P) n

theorem fixedUpper (g : Link S) (P : Bool → Belief S) (n : Nat) :
    Core (fixed g P n) (2^(n+1)) := by
  rw [Nat.pow_succ]
  exact binary _ (by decide) (last P) n

theorem empty (g : Link S) (P : Bool → Belief S) (n : Nat) (A : Belief S)
    (h : ∀ u,¬A u) : fixed g P n A := by
  induction n generalizing A with
  | zero => exact ⟨false,fun x s => False.elim (h x s)⟩
  | succ n ih =>
    refine ⟨false,fun x s => False.elim (h x s),fun _ => ih _ ?_⟩
    rintro _ ⟨u,v,_⟩;exact h u v

theorem forcedContinue (k : Nat) (A : Belief Site) (a : Bool) (h : tidy (k+1) A) :
    tries (advance channel) (fixed channel library k) a A ↔
    fixed channel library k (subB A a) := by
  constructor
  · exact fun x => x.2 false
  intro p
  constructor
  · intro x e
    exact ⟨by change 1<x.ticks;rw [(h x e).1];omega,false,_,rfl,rfl⟩
  intro o
  cases o
  · exact p
  apply empty
  rintro _ ⟨_,_,e,_⟩;contradiction

theorem forceInterval (k : Nat) (A : Belief Site) (h : tidy k A) :
    ¬fixed channel library k A ↔
      ∀ j,2^k≤j → j<2^(k+1) → ∀ b,hits k A j b := by
  induction k generalizing A with
  | zero =>
    rw [fixed,Adaptive.ok,miss _ _ h]
    constructor
    · intro v j r t b
      have e : j=1 := by simp at r t;omega
      subst j;exact v b
    exact fun p => p 1 (by decide) (by decide)
  | succ k ih =>
    have p : 0<2^k := Nat.pow_pos (by decide)
    have e : fixed channel library (k+1) A ↔ ∃ a, fixed channel library k (subB A a) :=
      exists_congr (fun a => forcedContinue _ _ a h)
    rw [e,not_exists]
    constructor
    · intro v j l r b
      rw [Nat.pow_succ 2 (k+1)] at r
      rw [Nat.pow_succ 2 k] at l r
      have use (a : Bool) := (shift k A a h (j/2) (by omega) b).mp
        ((ih _ (subGood k A a h)).mp (v a) _ (by omega) (by rw [Nat.pow_succ];omega) b)
      by_cases z : j%2=0
      · simpa only [show 2*(j/2)+false.toNat=j by simp;omega] using use false
      simpa only [show 2*(j/2)+true.toNat=j by simp;omega] using use true
    intro v a
    apply (ih _ (subGood k A a h)).mpr
    intro j l r b
    rw [Nat.pow_succ] at r
    rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 2 k] at v
    exact (shift k A a h j (by omega) b).mpr (v _ (by omega) (by cases a <;> simp <;> omega) b)

theorem fixedWidth (k r : Nat) :
    (∀ (S : Type) (g : Link S) (P : Bool → Belief S),Core (fixed g P k) r)
    ↔ 2^(k+1)≤r := by
  constructor
  · intro c
    let A : Belief Site := fun x => x.ticks=k+1 ∧ x.harm=0 ∧ block k x.s
    have bad : ¬fixed channel library k A := by
      rw [forceInterval k _ (fun _ h => ⟨h.1,h.2.1⟩)]
      exact fun _ p q _ => ⟨rfl,rfl,p,q⟩
    obtain ⟨l,u,v,w⟩ := c Site channel library _ bad
    have q := w (fun x => x∈l) (fun _ a => a)
    rw [forceInterval k _ (fun x h => ⟨(v x h).1,(v x h).2.1⟩)] at q
    have sub : ∀ j,j∈List.range (2^(k+1)) → j∈l.map (fun x => label k x.s) := by
      intro j a
      have m := List.mem_range.mp a
      rw [Nat.pow_succ] at m
      let b := decide (j%2=1)
      refine List.mem_map.mpr ⟨_,q (2^k+j/2) (by omega) (by rw [Nat.pow_succ];omega) b,?_⟩
      dsimp only [label,b]
      by_cases t : j%2=1 <;> simp [t] <;> omega
    have m := Drain.Cover.fewer List.nodup_range sub
    rw [List.length_range,List.length_map] at m
    omega
  intro u S g P A h
  obtain ⟨l,v,t,p⟩ := fixedUpper g P k A h
  exact ⟨l,Nat.le_trans v u,t,p⟩

theorem flexible (g : Link S) (P : Bool → Belief S) (n : Nat) (A : Belief S) :
    fixed g P n A → transfer g P n A := by
  rw [link]
  induction n generalizing A with
  | zero => rw [start];exact fun h => h
  | succ n ih =>
    rintro ⟨a,h,t⟩
    rw [unfoldStep]
    have p : tries (advance g) (ready g P n) a A := ⟨h,fun o => ih _ (t o)⟩
    cases a
    · exact Or.inr (Or.inl p)
    exact Or.inr (Or.inr p)

theorem static (v : Unit → S → Unit) (P : Bool → Belief S) (k : Nat) (A : Belief S) :
    transfer (BridgeLive.frozen v) P k A ↔ cover P A := by
  rw [link]
  change (∃ t,depth t≤k ∧ BridgeLive.run (BridgeLive.frozen v) (cover P) t A) ↔ _
  rw [BridgeLive.freeze]
  constructor
  · rintro ⟨t,_,f⟩
    by_cases h : ∃ u,A u
    · obtain ⟨u,hu⟩ := h
      obtain ⟨b,m⟩ := f (trace v t u.s)
      exact ⟨b,fun y a => m y ⟨a,blind v y.s u.s (fun _ => rfl) t⟩⟩
    exact ⟨false,fun y a => False.elim (h ⟨y,a⟩)⟩
  exact fun h => (by obtain ⟨b,m⟩ := h;exact ⟨.halt,Nat.zero_le _,fun _ => ⟨b,fun y q => m y q.1⟩⟩)
end Dialogue
