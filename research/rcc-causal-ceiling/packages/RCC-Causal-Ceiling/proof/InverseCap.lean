import Cutoff
namespace Lineage
open TraceBudget
variable {K : Type} (R : Menu K) {s : List K}

-- No finite-kind assumption. Form the least local solution for every
-- active kind by extracting its own maximizing expansion.
theorem localIff (B : Nat) :
    cap (Rewrite R) s B ↔ ∃ v, prices R s v ∧ total v s≤B := by
  classical
  constructor
  · intro t
    have sel (x) : ∃ n, active R s x → mature R n x := by
      by_cases e : active R s x
      · obtain ⟨n,k⟩ := saturates R t e
        exact ⟨n,fun _ => k⟩
      exact ⟨0,fun w => False.elim (e w)⟩
    let v := fun x => level R (Classical.choose (sel x)) x
    have bound (x) (e : active R s x) (j : Nat) : level R j x≤v x :=
      Classical.choose_spec (sel x) e j
    have together (l : List K) : ∃ j, total v l ≤ total (level R j) l := by
      induction l with
      | nil => exact ⟨0,Nat.le_refl _⟩
      | cons i l ih =>
        obtain ⟨k,h⟩ := ih
        let n := Classical.choose (sel i)
        refine ⟨max n k,Nat.add_le_add (inc R (Nat.le_max_left n k) i) ?_⟩
        exact Nat.le_trans h (totalMono l (fun x _ => inc R (Nat.le_max_right n k) x))
    refine ⟨v,?_,?_⟩
    · intro x e c u p
      obtain ⟨j,h⟩ := together u
      exact Nat.le_trans (Nat.add_le_add_left h c)
        (Nat.le_trans (earns R p j) (bound x e _))
    obtain ⟨j,h⟩ := together s
    exact Nat.le_trans h ((depthIff ..).mp t j)
  rintro ⟨v,t,q⟩ c y p
  exact Nat.le_trans (soundPrices R s t c y p) q

-- A check over enabled rule alternatives, not over the private program
-- choosing among them. Disabled rules have no firing edge.
variable {I : Type}
def chooseRules (allRules : I → K → Nat → List K → Prop)
    (P : I → Prop) (x : K) (c : Nat) (l : List K) :=
  ∃ i, P i ∧ allRules i x c l

theorem policyIff (allRules : I → K → Nat → List K → Prop) (P : I → Prop)
    (same : ∀ x c l, (c,l)∈R x ↔ chooseRules allRules P x c l) :
    (∃ B, cap (Rewrite R) s B) ↔
    ∃ v, ∀ i, P i → ∀ x, active R s x → ∀ c l,
      allRules i x c l → c+total v l≤v x := by
  constructor
  · rintro ⟨_,g⟩
    obtain ⟨v,h,_⟩ := (localIff ..).mp g
    exact ⟨v,fun i u x a c l b => h x a c l ((same ..).mpr ⟨i,u,b⟩)⟩
  rintro ⟨v,h⟩
  refine ⟨_,soundPrices R s (v:=v) ?_⟩
  intro x a c u w
  obtain ⟨i,k,r⟩ := (same ..).mp w
  exact h i k x a c u r

-- Fixing a proposed structural price admits every nonexpansive edit.
-- A different price can certify other edits; no greatest safe library
-- is asserted when the certificate is not fixed.
def guard (v : K → Nat) (x : K) (q : Nat × List K) : Bool :=
  decide (q.1+total v q.2≤v x)

def limited (v : K → Nat) : Menu K := fun x => (R x).filter (guard v x)

theorem guardSound (v : K → Nat) (s : List K) :
    cap (Rewrite (limited R v)) s (total v s) := by
  apply soundPrices
  intro x _ c u w
  exact of_decide_eq_true (List.mem_filter.mp w).2

theorem includes {S : Menu K} (h : ∀ x, ∀ q∈S x, q∈R x)
    {v : K → Nat} (p : prices S s v) (x) (e : active S s x) (q) (w : q∈S x) :
    q∈limited R v x := by
  obtain ⟨c,u⟩ := q
  exact List.mem_filter.mpr ⟨h x _ w,decide_eq_true (p x e c u w)⟩
end Lineage

namespace Competing
open TraceBudget Lineage

-- Each version alone terminates productive work in at most two units.
-- Switching creates arbitrarily many valuable siblings with zero split fee.
def variant (a : Bool) : Menu Bool :=
  fun x => if x=a then [(0,[!x,!x])] else [(1,[])]
def both : Menu Bool := fun x => [(0,[!x,!x]),(1,[])]
def valuation (a x : Bool) := if x=a then 2 else 1

theorem each (a x : Bool) : cap (Rewrite (variant a)) [x] 2 := by
  apply (localIff ..).mpr
  refine ⟨valuation a,?_,?_⟩
  · intro j _ c l m
    by_cases h : j=a
    · subst j
      simp [variant] at m
      rcases m with ⟨rfl,rfl⟩
      cases a <;> decide +kernel
    simp [variant,h] at m
    rcases m with ⟨rfl,rfl⟩
    simp [valuation,h,total]
  simp [total,valuation];split <;> decide

theorem switching : ¬∃ b, cap (Rewrite both) [false] b := by
  rintro ⟨b,p⟩
  obtain ⟨v,q,_⟩ := (localIff ..).mp p
  have l := inSeed both (s:=[false]) (y:=false) (by simp)
  have m : (0,[true,true])∈both false := by simp [both]
  have r := spent both l m (y:=true) (by simp)
  have k := q _ l _ _ m
  have u := q _ r 0 [false,false] (by simp [both])
  have d := q _ l 1 [] (by simp [both])
  simp [total] at k u d;omega
end Competing
