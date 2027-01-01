import TwoReply
namespace IW
variable {W Q O A E V K : Type}

-- A single encoder of the surviving local observation across all public
-- scenes. The controller is given the scene and the transmitted symbol.
def route (g : Lab W Q O A) (d : Nat) (start : E → Cell W) (cue : E → W → V)
    (code : V → K) :=
  ∃ p : E → K → Plan Q O A d, ∀ e w, start e w → succeeds g (p e (code (cue e w))) w

theorem perCell (g : Lab W Q O A) (d : Nat) (start : E → Cell W) (cue : E → W → V)
    (code : V → K) : route g d start cue code ↔
    ∀ e k, can g d (fun w => start e w ∧ code (cue e w)=k) := by
  constructor
  · rintro ⟨p,ok⟩ e k
    refine ⟨p e k,?_⟩
    rintro w ⟨h,rfl⟩
    exact ok e w h
  intro h
  exact ⟨fun e k => Classical.choose (h e k),
    fun e w t => Classical.choose_spec (h e _) w ⟨t,rfl⟩⟩

def avoids (g : Lab W Q O A) (d : Nat) (start : E → Cell W) (cue : E → W → V)
    (code : V → K) (N : Nat) :=
  ∀ e (f : Fin N → W), (∀ i, start e (f i)) → ¬can g d (image f) →
      ∀ k, ¬∀ i, code (cue e (f i))=k

theorem reduction {g : Lab W Q O A} {d N} (width : small g d N)
    (start : E → Cell W) (cue : E → W → V) (code : V → K) :
    route g d start cue code ↔ avoids g d start cue code N := by
  rw [perCell]
  constructor
  · intro h e f mem bad k same
    apply bad
    apply weaken _ (h e k)
    rintro _ ⟨i,rfl⟩
    exact ⟨mem i,same i⟩
  intro h e k
  apply Classical.byContradiction
  intro no
  obtain ⟨f,a,b⟩ := width _ no
  exact h e f (fun i => (a i).1) b k (fun i => (a i).2)

-- An edge is given as a tuple (repetitions allowed). Weak coloring
-- forbids an entirely monochromatic edge. No pairwise approximation.
def proper {I : Type} (incident : E → I → V) (code : V → K) :=
  ∀ e k, ¬∀ i, code (incident e i)=k

namespace Shadow
variable {r : Nat} {T : Type}
theorem represent (hr : 0<r) (d : Nat) (b : Task T A)
    (edge : E → State (Fin r) T → V) (code : V → K) :
    route (lab (Fin r) b) d (fun _ : E => level d) edge code ↔
    ∀ e k, ¬∀ x, level d x → code (edge e x)=k := by
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  rw [perCell]
  constructor
  · intro ok e k same
    exact impossible b d _ (fun x h => ⟨h,same x h⟩) (ok e k)
  intro no e k
  exact (missingIff _ _ _ (fun _ h => h.1)).mpr
    (fun h => no e k (fun x l => (h x l).2))

-- No observation of the full hidden state by the encoder: the
-- only input is edge e x, fixed independently of the chosen code.
theorem universal {h : Nat} (hr : 0<r) (d : Nat) (b : Task T A)
    (hh : 0<h) {table : Fin (h*r^d) → State (Fin r) T} (ct : Counts d table)
    (edges : E → Fin (h*r^d) → V) :
    ∃ cue : E → State (Fin r) T → V, ∀ (code : V → K),
      route (lab (Fin r) b) d (fun _ : E => level d) cue code ↔ proper edges code := by
  classical
  have hit (x : State (Fin r) T) (l : level d x) := ct.2.2 x l
  let choose := fun x => if u : level d x then Classical.choose (hit x u)
    else (⟨0,Nat.mul_pos hh (Nat.pow_pos hr)⟩ : Fin (h*r^d))
  have inv (i) : choose (table i)=i := by
    simp only [choose,dif_pos (ct.1 i)]
    exact ct.2.1 _ i (Classical.choose_spec (hit _ (ct.1 i)))
  refine ⟨fun e x => edges e (choose x),fun code => ?_⟩
  rw [represent hr]
  constructor
  · exact fun no e k same => no e k (fun x _ => same _)
  intro no e k same
  apply no e k
  intro i
  have a := same _ (ct.1 i)
  rw [inv] at a
  exact a

-- Arbitrary families of binary-target obstructions of rank at most
-- 2*r^d (use repeated vertices to pad shorter, nonempty edges).
theorem binaryRepresentation (hr : 0<r) (d : Nat) (edges : E → Fin (2*r^d) → V) :
    ∃ cue : E → State (Fin r) Bool → V, ∀ (code : V → K),
      route (lab (Fin r) binary) d (fun _ : E => level d) cue code ↔ proper edges code := by
  obtain ⟨_,ct⟩ := boolCount hr d
  exact universal hr d binary (by decide) ct edges

end Shadow

namespace TwoReply
open World
variable {r : Nat}
theorem represent (hr : 0<r) (d : Nat) (edge : E → World r → V) (code : V → K) :
    route (sys r) (d+1) (fun _ : E => cohort r d) edge code ↔
    ∀ e k, ¬∀ xs : List (Fin r), xs.length=d → ∀ t, code (edge e (active xs t))=k := by
  rw [perCell]
  constructor
  · intro ok e k same
    apply bad d _ _ (ok e k)
    exact fun xs l tag => ⟨⟨xs,tag,rfl,l⟩,same xs l tag⟩
  intro no e k
  exact (classify hr _ _ (fun _ h => h.1)).mpr
    (fun f => no e k (fun xs l tag => (f xs l tag).2))

theorem bitRepresentation (hr : 0<r) (d : Nat)
    (edges : E → Fin ((r+1)*r^d) → V) :
    ∃ cue : E → World r → V, ∀ (code : V → K),
      route (sys r) (d+1) (fun _ : E => cohort r d) cue code ↔ proper edges code := by
  classical
  obtain ⟨table,a,b,_⟩ := Shadow.enumerate hr tag (tagBij r).1 (tagBij r).2 d
  let toWorld := fun i => active (table i).1 (table i).2
  let choose := fun x => if u : ∃ i, toWorld i=x then Classical.choose u
    else (⟨0,Nat.mul_pos (by omega) (Nat.pow_pos hr)⟩ : Fin ((r+1)*r^d))
  have inv (i) : choose (toWorld i)=i := by
    have ex : ∃ j, toWorld j=toWorld i := ⟨i,rfl⟩
    simp only [choose,dif_pos ex]
    have eq := World.active.inj (Classical.choose_spec ex)
    exact b _ i (Prod.ext eq.1 eq.2)
  refine ⟨fun e x => edges e (choose x),fun code => ?_⟩
  rw [represent hr]
  constructor
  · exact fun no e k same => no e k (fun _ _ _ => same _)
  intro no e k same
  exact no e k (fun i => (congrArg (fun j => code (edges e j)) (inv i)).symm.trans
    (same _ (a i) _))
end TwoReply
end IW
