import Reconstruction
import Frames
import Modulated
import WindowD
import Resolution

namespace Nine.Action
open Nine.Regime Nine.Bridge Nine.Sep Nine.ISEI AtlasMind.ISEI

def flag (b : Bool) := if b then profileA else profileB
def read (x : Bit) := flag (x 0)
def tick (x : Bit) (_ : Unit) := fun n => x (n+1)
def same (x y : Bit) :=
  ∀ u : List Unit, read (replay tick x u)=read (replay tick y u)

theorem paths (x : Bit) (u : List Unit) (j) :
    replay tick x u j=x (j+u.length) := by
  induction u generalizing x with
  | nil => rfl
  | cons a t ih =>
    rw [replay,ih]
    rfl

theorem visibleBit (x : Bit) (u : List Unit) :
    read (replay tick x u)=flag (x u.length) := by
  unfold read
  rw [paths,Nat.zero_add]

theorem difference (a b : Bool) : flag a=flag b ↔ a=b := by
  cases a <;> cases b <;> decide

-- No scalar dependence can stand in for observing the profile.
theorem scalarLoss (x y : Bit) (u : List Unit) :
    score (read (replay tick x u))=score (read (replay tick y u)) := by
  rw [visibleBit,visibleBit]
  cases x u.length <;> cases y u.length <;> decide

theorem meansIdentity (x y : Bit) : same x y ↔ x=y := by
  constructor
  · intro e
    funext n
    have h := e (List.replicate n ())
    rw [visibleBit,visibleBit,List.length_replicate] at h
    exact (difference ..).mp h
  rintro rfl u
  rfl

def works {I : Type} (b : I → Budget) (n : Nat) :=
  ∃ restart : (Fin n → Option Bool) → Bit, ∀ i x z,
    fits (b i) n x z → same (restart (cue z n)) x

theorem operational {I : Type} (b : I → Budget) (hp : ∀ i, 0<(b i).period) (n : Nat) :
    works b n ↔ ∀ i j, price (b i) (b j)≤n := by
  rw [←unannouncedIff b hp n]
  simp only [works,unified,meansIdentity]

theorem demoThreshold (n : Nat) : works (demo 5 1) n ↔ 10≤n := by
  have e : works (demo 5 1) n ↔ unified (demo 5 1) n := by
    simp only [works,unified,meansIdentity]
  rw [e,twoModes 5 1 n (by decide),show plainLength 5=8 by decide]
  omega

-- Identical first nine received symbols: only tick four is true.
def record (j : Nat) := some (decide (j=4))
theorem ambiguity : fits (demo 5 1 true) 9 (pulse 5) record ∧
    fits (demo 5 1 false) 9 flat record ∧ ¬same (pulse 5) flat := by
  refine ⟨⟨⟨5,by decide,by decide,periodicPulse 5⟩,by unfold faithful;decide⟩,
    ⟨⟨1,by decide,by decide,periodicFlat 1⟩,by unfold faithful;decide⟩,?_⟩
  rw [meansIdentity]
  intro eq
  exact (by decide : pulse 5 4≠flat 4) (congrFun eq 4)
end Nine.Action
