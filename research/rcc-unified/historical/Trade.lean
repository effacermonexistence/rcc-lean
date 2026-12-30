import Realization
namespace SplitExample
open Twin OneTag TestRig
def fits (n m K : Nat) := Coupled.possible regime n m K observation id
    (fun _ => ⟨_,rfl⟩) true
theorem trade (n m K : Nat) :
    fits n m K ↔ (2≤n ∧ 1≤m ∧ 4≤K) ∨ (3≤n ∧ 1≤m ∧ 2≤K) := by
  rw [fits,Coupled.law]
  constructor
  · rintro ⟨_,t,v,w⟩
    have left := w 0 0 rfl
    have u : 1<n ∧ 0<m := left
    have diff : (t 0).val ≠ (t 1).val :=
      fun l => (by decide : (0:Mode)≠1) (v 0 1 0 rfl rfl (Fin.ext l))
    by_cases q : n=2
    · subst n
      have v' : coherent regime 2 1 K t := by
        intro i j e
        exact ⟨(w i j e).1,by simp [regime]⟩
      exact Or.inl ⟨Nat.le_refl _,u.2,(exact K).mp ((unionLaw _ _ _ _ _ _).mpr ⟨t,v,v'⟩)⟩
    · exact Or.inr ⟨by omega,u.2,by omega⟩
  · intro h
    refine ⟨rfl,?_⟩
    rcases h with ⟨hn,hm,hk⟩|⟨hn,hm,hk⟩
    · have same {i j : Mode} (eq : Fin.castLE hk i=Fin.castLE hk j) : i=j :=
        Fin.ext (congrArg (@Fin.val K) eq)
      refine ⟨Fin.castLE hk,fun _ _ _ _ _ e => same e,?_⟩
      intro i j e
      rw [same e]
      simp only [compatible,regime]
      split <;> simp <;> omega
    · refine ⟨fun i => Fin.castLE hk (low i),?_,?_⟩
      · intro i j x a b e
        have z : i.val%2=j.val%2 := congrArg (@Fin.val K) e
        unfold observation at a b
        change i=j
        exact Fin.ext (by omega)
      · intro i j _
        simp only [compatible,regime]
        split <;> split <;> simp <;> omega

theorem cheapest (fee : Nat → Nat → Nat → Nat)
    (mono : ∀ a b c n m k,a≤n → b≤m → c≤k → fee a b c≤fee n m k) (B : Nat) :
    (∃ n m K, fits n m K ∧ fee n m K≤B) ↔ min (fee 2 1 4) (fee 3 1 2) ≤ B := by
  constructor
  · rintro ⟨n,m,k,v,p⟩
    rcases (trade _ _ _).mp v with ⟨x,y,z⟩|⟨x,y,z⟩
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (mono _ _ _ _ _ _ x y z) p)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (mono _ _ _ _ _ _ x y z) p)
  · intro h
    by_cases a : fee 2 1 4 ≤ B
    · exact ⟨2,1,4,(trade _ _ _).mpr (by decide),a⟩
    exact ⟨3,1,2,(trade _ _ _).mpr (by decide),by omega⟩
end SplitExample
