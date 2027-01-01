import Continuum
namespace IS
open IW IW.Identity AtlasMind.ISEI

variable {W Q O A S I : Type}
-- Expose the operational end state; the controller never sees it.
inductive Ended (edge : W → Q → O → W → Prop) :
    {d : Nat} → Plan Q O A d → W → W → A → Prop where
  | done (w a) : Ended edge (.done a) w w a
  | ask {d : Nat} {q : Q} {b : O → Plan Q O A d} {w z y v a} :
      edge w q z y → Ended edge (b z) y v a → Ended edge (.ask q b) w v a

theorem runIff {g : Lab W Q O A} (total : ∀ w q, ∃ z v, g.step w q z v)
    {d} (p : Plan Q O A d) (w : W) :
    succeeds g p w ↔ ∀ y a, Ended g.step p w y a → g.ok y a := by
  induction p generalizing w with
  | done a =>
    constructor
    · intro h y b e
      cases e
      exact h
    exact fun h => h _ _ (.done ..)
  | ask q b ih =>
    constructor
    · intro h y a e
      cases e with
      | ask k e => exact (ih _ _).mp (h.2 _ _ k) _ _ e
    intro all
    exact ⟨total _ _,fun z y h => (ih z y).mpr (fun _ _ e => all _ _ (.ask h e))⟩

theorem finishes {edge : W → Q → O → W → Prop}
    (total : ∀ w q, ∃ z v, edge w q z v) {d} (p : Plan Q O A d) (w : W) :
    ∃ y a, Ended edge p w y a := by
  induction p generalizing w with
  | done a => exact ⟨w,a,.done ..⟩
  | ask q b ih =>
    obtain ⟨z,u,h⟩ := total w q
    obtain ⟨y,a,k⟩ := ih z u
    exact ⟨y,a,.ask h k⟩

structure Interface (S I W Q O A : Type) where
  core : Core S I
  original : W → S
  install : W → A → S
  edge : W → Q → O → W → Prop
  total : ∀ w q, ∃ z v, edge w q z v
  immutable : ∀ w q z v, edge w q z v → original v=original w

namespace Interface
variable (m : Interface S I W Q O A)
def test : Lab W Q O A :=
  ⟨m.edge,fun w a => m.core.better (m.original w) (m.install w a)⟩
def offered {d : Nat} (C : Cell W) (p : Plan Q O A d) (x y : S) :=
  ∃ w, C w ∧ m.original w=x ∧ ∃ v a, Ended m.edge p w v a ∧ m.install v a=y

theorem keeps {d : Nat} {p : Plan Q O A d} {w v a} (e : Ended m.edge p w v a) :
    m.original v=m.original w := by
  induction e with
  | done => rfl
  | ask h _ ih => exact ih.trans (m.immutable _ _ _ _ h)

-- The definition below observes only the output now on each prefix;
-- it does not quantify over the counterfactual futures of each update.
def good {d : Nat} (C : Cell W) (p : Plan Q O A d) :=
  (∀ w, C w → ∃ y, m.offered C p (m.original w) y) ∧
  (∀ x y, m.offered C p x y → m.core.rank x<m.core.rank y) ∧
  m.core.continuous (m.offered C p)

theorem operational {d} (C : Cell W) (p : Plan Q O A d) :
    m.good C p ↔ ∀ w, C w → succeeds m.test p w := by
  unfold good
  rw [Core.continuationIff]
  constructor
  · rintro ⟨_,inc,same⟩ w mem
    apply (runIff m.total p w).mpr
    intro v a endp
    have h : m.offered C p (m.original v) (m.install v a) :=
      ⟨w,mem,(m.keeps endp).symm,v,a,endp,rfl⟩
    exact ⟨inc _ _ h,same _ _ h⟩
  intro all
  have sound : ∀ x y, m.offered C p x y → m.core.better x y := by
    rintro _ _ ⟨w,mem,rfl,v,a,endp,rfl⟩
    have z := (runIff m.total p w).mp (all w mem) v a endp
    change m.core.better (m.original v) _ at z
    rw [m.keeps endp] at z
    exact z
  refine ⟨?_,fun x y h => (sound x y h).1,fun x y h => (sound x y h).2⟩
  intro w mem
  obtain ⟨v,a,h⟩ := finishes m.total p w
  exact ⟨_,w,mem,rfl,v,a,h,rfl⟩

theorem implementation (d : Nat) (C : Cell W) :
    (∃ p : Plan Q O A d, m.good C p) ↔ can m.test d C := by
  simp only [can,m.operational]

theorem failureBound {r b : Nat} (s : Interface S I W (Fin r) Bool A)
    [Nonempty A] (hr : 0<r) (frozen : Frozen s.test) (bounded : width s.test b)
    (d : Nat) (C : Cell W) (no : ¬∃ p : Plan (Fin r) Bool A (d+1), s.good C p) :
    ∃ failures : Fin (size2 b r d) → W, (∀ i, C (failures i)) ∧
      ¬∃ p : Plan (Fin r) Bool A (d+1), s.good (image failures) p := by
  simp only [s.implementation] at no ⊢
  exact binaryBound hr frozen bounded d C no
end Interface
end IS
