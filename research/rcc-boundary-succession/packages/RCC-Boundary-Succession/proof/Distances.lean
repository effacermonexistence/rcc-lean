import ExactCost
namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h : Nat}

theorem threeDistances (v : dispersed C s) (x y z : W)
    (p : opposed C x y) (q : opposed C x z) (e : y≠z) :
    weight (outsideBoth C x y z) s+s.length=dist C x y s+dist C x z s ∧
    weight (rainbow C x y z) s+2*s.length=dist C x y s+dist C x z s+dist C y z s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i t ih =>
    have a := ih (fun x y z u r w j m => v x y z u r w j (by simp [m]))
    have r := v x y z p (fun j => q (congrArg C.value j.symm)) (Ne.symm e) i (by simp)
    have d : outsideBoth C x y z i+1=miss (C.read i x) (C.read i y)+miss (C.read i x) (C.read i z) ∧
        rainbow C x y z i+2=miss (C.read i x) (C.read i y)+miss (C.read i x) (C.read i z)+
          miss (C.read i y) (C.read i z) := by
      by_cases o : C.read i x=C.read i y
      · have u := r o
        simp [rainbow,outsideBoth,miss,←o,u]
      by_cases g : C.read i x=C.read i z
      · simp [rainbow,outsideBoth,miss,←g,o,Ne.symm o]
      by_cases k : C.read i y=C.read i z
      · simp [rainbow,outsideBoth,miss,o,g,k]
      simp [rainbow,outsideBoth,miss,o,g,k]
    rw [weight,weight,dist,dist,dist,List.length_cons]
    omega

def spectral (s : List I) (b h : Nat) :=
  ∀ x y z, opposed C x y → opposed C x z → y≠z →
    2*s.length+h < dist C x y s+dist C x z s+dist C y z s ∨
    s.length+b+h < dist C x y s+dist C x z s

theorem reduction (v : dispersed C s) (b h : Nat) :
    robust C s b h ↔ spectral C s b h := by
  constructor
  · intro r x y z p q e
    have := threeDistances C v x y z p q e
    have := r x y z p q e
    omega
  intro r x y z p q e
  have := threeDistances C v x y z p q e
  have := r x y z p q e
  omega

theorem deadlineIff (v : sparse C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧ spectral C s b h := by
  rw [exactCost C v pos,reduction C ((sameCondition C s).mp v)]

-- Inverse theorem for an arbitrary placement constraint. The separation
-- premises are checked on the selected set, not on some discarded menu.
theorem synthesize (allowed : List I → Prop) (pos : 0<b) (h : Nat)
    (clean : ∀ s, allowed s → sparse C s 0) :
    (∃ s, allowed s ∧ can C s b h (3*b+h+1)) ↔
    ∃ s, allowed s ∧ enough C s b h ∧ spectral C s b h := by
  constructor
  · rintro ⟨u,v,k⟩
    exact ⟨u,v,(deadlineIff C (clean u v) pos h).mp k⟩
  rintro ⟨u,v,k⟩
  exact ⟨u,v,(deadlineIff C (clean u v) pos h).mpr k⟩
end Triangular
