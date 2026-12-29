/- Zero-error coding with heterogeneous observation masks. Sending choices are
listed as plans: a plan specifies the part of the communication protocol
apart from its initial (reliable) message. -/
namespace RCC16.Noise
variable {W V P T Z Y : Type}

structure System (W V P T Z Y : Type) where
  start : W → V
  allowed : P → Prop
  obs : P → T → W → Z → Prop
  target : T → W → Y

variable (s : System W V P T Z Y)
def Edge (p : P) (x y : V) :=
  ∃ w w' t z, s.start w = x ∧ s.start w' = y ∧
    s.obs p t w z ∧ s.obs p t w' z ∧ s.target t w ≠ s.target t w'

def Colorable (k : Nat) :=
  ∃ p, s.allowed p ∧ ∃ c : V → Fin k, ∀ x y, Edge s p x y → c x ≠ c y

def Exact (k : Nat) :=
  ∃ p, s.allowed p ∧ ∃ (m : V → Fin k) (decode : T → Fin k → Z → Y),
     ∀ t w z, s.obs p t w z → decode t (m (s.start w)) z = s.target t w

theorem coloring [Inhabited Y] (k : Nat) : Exact s k ↔ Colorable s k := by
  classical
  constructor
  · rintro ⟨p,ok,m,d,h⟩
    refine ⟨p,ok,m,?_⟩
    rintro _ _ ⟨w,v,t,z,rfl,rfl,a,b,ne⟩ eq
    exact ne ((h _ _ _ a).symm.trans ((congrArg (fun j => d t j z) eq).trans (h _ _ _ b)))
  · rintro ⟨p,ok,c,a⟩
    let R := fun (t : T) (i : Fin k) (z : Z) (w : W) => c (s.start w) = i ∧ s.obs p t w z
    let d := fun t i z => if h : ∃ w, R t i z w then s.target t (Classical.choose h) else default
    refine ⟨p,ok,c,d,?_⟩
    intro t w z h
    have witness : ∃ w', R t (c (s.start w)) z w' := ⟨w,rfl,h⟩
    unfold d
    rw [dif_pos witness]
    have sel := Classical.choose_spec witness
    exact Classical.byContradiction (fun ne => a _ _
      ⟨_,w,t,z,rfl,rfl,sel.2,h,ne⟩ sel.1)

theorem monotone [Inhabited Y] (k j : Nat) (le : k ≤ j) (ok : Exact s k) : Exact s j := by
  obtain ⟨p,h,c,w⟩ := (coloring _ _).mp ok
  apply (coloring _ _).mpr
  exact ⟨p,h,fun x => Fin.castLE le (c x),fun x y e eq =>
    w _ _ e (Fin.ext (congrArg (@Fin.val j) eq))⟩

theorem noLoops [Inhabited Y] (n : Nat) (tag : V → Fin n)
    (inj : ∀ x y, tag x = tag y → x = y) :
    (∃ k, Exact s k) ↔ ∃ p, s.allowed p ∧ ∀ x, ¬ Edge s p x x := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨p,g,c,j⟩ := (coloring _ _).mp h
    exact ⟨p,g,fun _ e => j _ _ e rfl⟩
  · rintro ⟨p,g,h⟩
    refine ⟨n,(coloring _ _).mpr ⟨p,g,tag,?_⟩⟩
    intro x y e eq
    have a := inj _ _ eq
    subst y;exact h _ e

def emptyCount (good : Nat → Prop) [DecidablePred good] : Nat → Nat
  | 0 => 0
  | n+1 => emptyCount good n + if good n then 0 else 1

theorem initialSegment (good : Nat → Prop) [DecidablePred good]
    (up : ∀ k j, k≤j → good k → good j) (n : Nat) :
    emptyCount good n ≤ n ∧
    (∀ j, j<n → (good j ↔ emptyCount good n ≤ j)) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    rw [emptyCount]
    split
    · rename_i h
      rw [Nat.add_zero]
      refine ⟨by omega,?_⟩
      intro j hj
      by_cases e : j=n
      · subst j;exact ⟨fun _ => ih.1,fun _ => h⟩
      · exact ih.2 _ (by omega)
    · rename_i h
      have b : emptyCount good n = n := by
        apply Nat.le_antisymm ih.1
        exact Nat.le_of_not_lt fun e => h (up _ _ (Nat.le_of_lt e) ((ih.2 _ e).mpr (Nat.le_refl _)))
      rw [b]
      exact ⟨Nat.le_refl _,fun j hj =>
        ⟨fun p => False.elim (h (up _ _ (by omega) p)),fun e => False.elim (by omega)⟩⟩

theorem finiteFormula [Inhabited Y] [DecidablePred (Colorable s)] (n : Nat)
    (last : Colorable s n) (k : Nat) :
    Exact s k ↔ emptyCount (Colorable s) n ≤ k := by
  have up (j l : Nat) (le : j≤l) (e : Colorable s j) : Colorable s l :=
    (coloring _ _).mp (monotone _ _ _ le ((coloring _ _).mpr e))
  have a := initialSegment _ up n
  rw [coloring]
  by_cases e : k<n
  · exact a.2 _ e
  · exact ⟨fun _ => by omega,fun _ => up n k (by omega) last⟩
end RCC16.Noise

#print axioms RCC16.Noise.coloring
#print axioms RCC16.Noise.monotone
#print axioms RCC16.Noise.noLoops
#print axioms RCC16.Noise.initialSegment
#print axioms RCC16.Noise.finiteFormula
