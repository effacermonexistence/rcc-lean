import PriceThree
namespace Depth
open Inverse ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h m R : Nat}

-- Lower bounds survive even if triples can coincide.
theorem universalLower (ne : nontrivial C) (F : leastFee C s b h R)
    (w : can C s b h m) : 2*b+h+1+R≤m := by
  obtain ⟨x,y,k⟩ := ne
  have u := (noConfusion C w x y k (Nat.zero_le _) (Nat.zero_le _)).2
  have eq : 2*b+h+1+(m-(2*b+h+1))=m := by omega
  have v : can C s b h (2*b+h+1+(m-(2*b+h+1))) := by rwa [eq]
  have a : check C s b h (m-(2*b+h+1)) :=
    ⟨necessary C v,fun e => noJam C (by rw [e,Nat.add_zero] at v;exact v)⟩
  have := F.2 _ ((priceForm ..).mp a).2
  omega

theorem constantLabel (z : ¬nontrivial C) (s : List I) (b h m : Nat) : can C s b h m := by
  classical
  apply mono C s b h 0 m _ (Nat.zero_le _)
  exact fun x y _ _ => Classical.byContradiction (fun k => z ⟨x,y,k⟩)

-- For a general response table: search an explicit bounded interval
-- with the deterministic sheet oracle. No structural sufficiency is
-- inferred on an input that failed the mixed-triple gate.
theorem interval (nd : s.Nodup) (ne : nontrivial C)
    (F : leastFee C s b h R) {a : Nat} (cap : sparse C s a)
    (d : enough C s b h) :
    ∃ N, 2*b+h+1+R≤N ∧ N≤min s.length (a+3*b+h+2) ∧
      (∀ j, can C s b h j ↔ N≤j) ∧
      ∀ j, Reduction.lookup C j s (Reduction.expand C b h s (fun _ => 0)) ↔ N≤j := by
  have w : can C s b h s.length := ReadGame.forget _ ((fixedIff ..).mpr d)
  obtain ⟨N,v,lo⟩ := Nine.TDR.least (can C s b h) ⟨s.length,w⟩
  have up := lo _ ((tripleLaw C cap (Nat.le_refl (a+3*b+h+2))).mpr d)
  have bound := lo _ w
  have e (j) : can C s b h j ↔ N≤j := ⟨lo j,mono C s b h N j v⟩
  exact ⟨N,universalLower C ne F v,by omega,e,
    fun j => (Reduction.toDFEP C s nd b h j).symm.trans (e j)⟩

-- A single theorem covering every binary table, not just those
-- satisfying the structural hypothesis.
theorem allTables (nd : s.Nodup) (ne : nontrivial C) (b h m : Nat)
    (F : leastFee C s b h R) :
    can C s b h m ↔ enough C s b h ∧ 2*b+h+1+R≤m ∧
      (¬dispersed C s → Reduction.lookup C m s (Reduction.expand C b h s (fun _ => 0))) := by
  classical
  constructor
  · exact fun v => ⟨necessity C v,universalLower C ne F v,
      fun _ => (Reduction.toDFEP C s nd _ _ _).mp v⟩
  rintro ⟨d,k,a⟩
  by_cases g : dispersed C s
  · exact (optimum C g ne _ _ _ F _).mpr ⟨d,k⟩
  exact (Reduction.toDFEP C s nd _ _ _).mpr (a g)

-- A diagnostic that falsifies universal extrapolation of the formula.
theorem wideFailure :
    ∃ s, fixed (Limits.needles 3) s 0 0 ∧ ∀ R, leastFee (Limits.needles 3) s 0 0 R →
       ¬can (Limits.needles 3) s 0 0 (2*0+0+1+R) := by
  obtain ⟨s,g,h⟩ := Limits.noConstant 3
  refine ⟨s,g,?_⟩
  intro R F w
  have := F.2 _ (top (Limits.needles 3) s 0 0)
  have := h _ w;omega
end Depth
