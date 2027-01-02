import BoundaryLower
namespace Depth
open Inverse ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {P Q : Side W} {s u : List I} {i : I} {l : W → Nat} {b h r t : Nat}

-- A large rectangle of urgent pairs is impossible with positive slack.
-- With zero slack keep the residual slot obstruction out of its future.
def shield (s : List I) (l : W → Nat) (b h r t : Nat) :=
  ∀ P Q, big P → big Q →
    (∀ x y, P x → Q y → urgent C l b r t x y) →
      r=0 ∧ ∀ x y, P x → Q y → ¬jam C s P Q (b-l x) (b-l y) h

omit [DecidableEq Y] in
theorem shieldStart (a : r=0 → corners C s b h) :
    shield C s (fun _ => 0) b h r 0 := by
  intro P Q p q e
  obtain ⟨x,_,m,_,_⟩ := (show ∃ x z, P x ∧ P z ∧ x≠z from p)
  obtain ⟨y,_,n,_,_⟩ := (show ∃ y z, Q y ∧ Q z ∧ y≠z from q)
  have k := (e x y m n).2.2.2
  have z : r=0 := by omega
  exact ⟨z,fun _ _ _ _ => a z P Q p q fun i j u v => (e i j u v).1⟩

omit [DecidableEq Y] in
theorem shieldHole (a : shield C s l b h r t) (d : s.Perm (i::u)) (pos : 0<h) :
    shield C u l b (h-1) r t := by
  intro P Q p q e
  obtain ⟨z,f⟩ := a _ _ p q e
  exact ⟨z,fun x y hx hy k => f x y hx hy (plusSlot C d (.inl ⟨pos,k⟩))⟩

-- A new tight rectangle hits at least one endpoint of every edge.
-- No mixed triple can match. Thus one entire side is hit and the
-- other side is entirely missed.
theorem pattern (p : big P) (q : big Q) (g : dispersed C s)
    (v : safe C l b r t) (m : i ∈ s) (a : Y)
    (e : ∀ x y, P x → Q y → urgent C (bump C l i a) b r (t+1) x y) :
    ((∀ x, P x → C.read i x=a) ∧ (∀ y, Q y → C.read i y≠a)) ∨
    ((∀ x, P x → C.read i x≠a) ∧ (∀ y, Q y → C.read i y=a)) := by
  classical
  have hit (x y) (hx : P x) (hy : Q y) : C.read i x=a ∨ C.read i y=a := by
    obtain ⟨ne,ex,ey,z⟩ := e x y hx hy
    unfold bump at ex ey z
    have := v x y ne (by omega) (by omega)
    by_cases l : C.read i x=a
    · exact .inl l
    by_cases j : C.read i y=a
    · exact .inr j
    rw [miss,miss,if_neg l,if_neg j] at z;omega
  by_cases all : ∀ x, P x → C.read i x=a
  · refine .inl ⟨all,?_⟩
    intro y hy eq
    obtain ⟨x,z,hx,hz,d⟩ := p
    have zy : z≠y := fun k => (e z y hz hy).1 (congrArg C.value k)
    exact g x y z (e x y hx hy).1 (Ne.symm d) zy i m
      ((all x hx).trans eq.symm) ((all x hx).trans (all z hz).symm)
  have other (y) (hy : Q y) : C.read i y=a := by
    apply Classical.byContradiction
    intro no
    exact all fun x hx => (hit x y hx hy).resolve_right no
  refine .inr ⟨?_,other⟩
  intro x hx eq
  obtain ⟨y,z,hy,hz,d⟩ := q
  have zx : z≠x := fun k => (e x z hx hz).1 (congrArg C.value k.symm)
  exact g x y z (e x y hx hy).1 zx (Ne.symm d) i m
    (eq.trans (other y hy).symm) (eq.trans (other z hz).symm)

theorem shieldStep (a : shield C s l b h r t) (d : s.Perm (i::u))
    (g : dispersed C s) (v : safe C l b r t) (z : Y) :
    shield C u (bump C l i z) b h r (t+1) := by
  intro P Q p q e
  have pat := pattern C p q g v (d.mem_iff.mpr (List.mem_cons_self ..)) z e
  have prior (x y) (hx : P x) (hy : Q y) : urgent C l b r t x y := by
    obtain ⟨a1,a2,a3,a4⟩ := e x y hx hy
    unfold bump miss at a2 a3 a4
    rcases pat with ⟨f,k⟩|⟨f,k⟩
    · simp only [if_pos (f x hx),if_neg (k y hy)] at a2 a3 a4
      exact ⟨a1,by omega,by omega,by omega⟩
    simp only [if_neg (f x hx),if_pos (k y hy)] at a2 a3 a4
    exact ⟨a1,by omega,by omega,by omega⟩
  obtain ⟨eq,no⟩ := a _ _ p q prior
  refine ⟨eq,?_⟩
  intro x y hx hy k
  apply no x y hx hy
  apply plusSlot C d
  have hh := (e x y hx hy).2
  unfold bump miss at hh k
  rcases pat with ⟨f,j⟩|⟨f,j⟩
  · simp only [if_pos (f x hx),if_neg (j y hy),Nat.add_zero] at hh k
    refine .inr (.inr ⟨⟨z,f⟩,by omega,?_⟩)
    rwa [show b-l y-1=b-(l y+1) by omega]
  simp only [if_neg (f x hx),if_pos (j y hy),Nat.add_zero] at hh k
  refine .inr (.inl ⟨⟨z,j⟩,by omega,?_⟩)
  rwa [show b-l x-1=b-(l x+1) by omega]
end Depth
