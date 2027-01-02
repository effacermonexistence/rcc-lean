import Rectangle
namespace Depth
open Inverse ReadGame
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {P Q : Side W} {s : List I} {l : W → Nat} {a c b h m : Nat}

theorem jamLoses (p : big P) (q : big Q) (e : ∀ x y, P x → Q y → opposed C x y)
    (v : jam C s P Q a c h) (w : win C b m s l h)
    (A : ∀ x, P x → a+l x=b) (B : ∀ y, Q y → c+l y=b)
    (clock : m=a+c+h+1) : False := by
  induction m generalizing s l h a c with
  | zero => omega
  | succ m ih =>
    rw [win] at w
    rcases w with leaf|⟨i,u,r,k,f⟩
    · obtain ⟨x,_,hx,_,_⟩ := p
      obtain ⟨y,_,hy,_,_⟩ := q
      have := A x hx
      have := B y hy
      exact e x y hx hy (leaf _ _ (by omega) (by omega))
    have sep : separates C P Q i := by
      intro x y hx hy eq
      have a1 := A x hx
      have a2 := B y hy
      have u1 : bump C l i (C.read i x) x=l x := by simp [bump,miss]
      have u2 : bump C l i (C.read i x) y=l y := by simp [bump,miss,eq]
      have := (noConfusion C (k (C.read i x)) x y (e _ _ hx hy) (by omega) (by omega)).2
      omega
    rcases spendSlot C r sep v with ⟨t,d⟩|⟨⟨j,bk⟩,t,d⟩|⟨⟨j,bk⟩,t,d⟩
    · exact ih d (f t) A B (by omega)
    · apply ih d (k j) _ _ (by omega)
      · intro x hx
        obtain ⟨y,_,hy,_,_⟩ := q
        have ne : C.read i x≠j := by rw [←bk y hy];exact sep _ _ hx hy
        have := A x hx
        rw [bump,miss,if_neg ne];omega
      intro y hy
      simpa [bump,miss,bk y hy] using B y hy
    apply ih d (k j) _ _ (by omega)
    · intro x hx
      simpa [bump,miss,bk x hx] using A x hx
    intro y hy
    obtain ⟨x,_,hx,_,_⟩ := p
    have ne : C.read i y≠j := by rw [←bk x hx];exact Ne.symm (sep _ _ hx hy)
    have := B y hy
    rw [bump,miss,if_neg ne];omega

theorem noJam (w : can C s b h (2*b+h+1)) : corners C s b h := by
  intro P Q p q e v
  exact jamLoses C p q e v w (fun _ _ => rfl) (fun _ _ => rfl) (by omega)

-- Crossing the two tight sides does not make a slack pair.
omit [DecidableEq Y] in
theorem cross {t r : Nat} (v : safe C l b r t)
    {x y u z} (a : urgent C l b r t x y) (d : urgent C l b r t u z)
    (f : C.value x=C.value u) : l x=l u ∧ l y=l z := by
  have j := v x z (fun k => d.1 (f.symm.trans k)) a.2.1 d.2.2.1
  have k := v u y (fun k => a.1 (f.trans k)) d.2.1 a.2.2.1
  have := a.2.2.2
  have := d.2.2.2
  omega
end Depth
