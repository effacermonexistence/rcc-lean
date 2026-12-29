import Maximal
namespace Mutable
open Drift Endo Endo.Change Endo.Robust Endo.Sensors
variable {V X A Y U E Q : Type} {d : Nat}
  (B : Arena V U E) (J : Interface V X A Y) (D : Spec)

-- The actual decoder installed by earlier reports processes the next one.
-- Neither the version nor a trusted label is supplied to the decoder.
def hist (u : List Bool → V) (y : Stream Y) : Nat → List Bool
  | 0 => []
  | i+1 =>
    let h := hist u y i
    J.judge (u h) (y i)::h

variable (u : Plan B.G) (p : Policy d) (x : World d)
def raw (y : Stream Y) :=
  ∀ i,let h := hist J u.atLog y i
      switches x (i+1)≤limit B.G u h ∧
      (J.data (u.atLog h) (h.count true) (h.count false)).R
        (decide (p h=x i)) (y i)

theorem reflects {c H} (ok : winsAll B.G J.checked id c H d u p)
    {y} (a : raw B J u p x y) :
    valid B.G u p x ∧ ∀ n,hist J u.atLog y n=log p x n := by
  let bits := fun i => J.judge (u.atLog (hist J u.atLog y i)) (y i)
  have eq (n) : actual id bits n=hist J u.atLog y n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [actual,hist,ih];rfl
  have b : feasible B.G J.observed u p x id bits := by
    intro i
    rw [eq]
    exact ⟨(a i).1,y i,(a i).2,rfl⟩
  obtain ⟨v,l⟩ := replay B.G J.wire J.observed _ _ _ _ _ _ bits ok b
  exact ⟨v,fun n => (eq n).symm.trans (l n)⟩

theorem rawIff {c H} (ok : winsAll B.G J.checked id c H d u p) :
    valid B.G u p x ↔ ∃ y,raw B J u p x y := by
  constructor
  · intro v
    obtain ⟨bits,k⟩ := realize B.G J.wire J.observed _ _ _ _ _ _ ok v
    let y := fun i => (show ∃ t,(J.data (u.atLog (actual id bits i))
        ((actual id bits i).count true) ((actual id bits i).count false)).R
        (decide (p (actual id bits i)=x i)) t ∧
        J.judge (u.atLog (actual id bits i)) t=bits i from (k i).2).choose
    have eq (n) : hist J u.atLog y n=actual id bits n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have z : J.judge (u.atLog (actual id bits n)) (y n)=bits n :=
          (Exists.choose_spec (k n).2).2
        rw [hist,actual,ih,z];rfl
    refine ⟨y,?_⟩
    intro i
    rw [eq]
    exact ⟨(k i).1,(Exists.choose_spec (k i).2).1⟩
  exact fun ⟨_,a⟩ => (reflects _ _ _ _ _ ok a).1

theorem decoded {π} (h : meets B J.checked id D.charge D.allowance D.byTrial D.d π)
    (shock : Stream E) {w y} (a : raw B J (π.u shock) (π.p shock) w y) :
    ∀ g,g+1≤(hist J (π.u shock).atLog y (D.byTrial g)).count true := by
  obtain ⟨v,b⟩ := reflects _ _ _ _ _ (h shock).1 a
  intro g;rw [b];exact (h shock).2 _ v g

theorem simple [Nonempty E] (n : Nested J.plant J.data)
    (w : possible B J D) :
    ∃ π,meets B J.checked id D.charge D.allowance D.byTrial D.d π ∧
      ∀ s,π.p s=track D.d := by
  have a := weaker _ _ D.charge D.allowance (J.nesting n) id id
  exact upper _ _ _ _ _ _ a ((robustIff B J.checked id _ _ _ D.pos a).mp w)
end Mutable
