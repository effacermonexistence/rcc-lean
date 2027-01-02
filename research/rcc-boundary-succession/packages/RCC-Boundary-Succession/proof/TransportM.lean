import ReadFuse
namespace Mutable
open Blueprint
variable {S W I R A J V K T B : Type}
variable (D : Plant S W I R A J) (E : Plant S V I T B K)
variable (P Q : Pool I)

-- Old and new outcome-path types can differ. Public state names are shared.
-- A refinement certificate is sufficient but not required by the exact law.
structure Adapter where
  forget : V → W
  wire : I → I
  translate : I → T → R
  emit : Bool × A → Bool × B
  distinct : ∀ i j, wire i=wire j → i=j
  stock : ∀ i, P i → Q (wire i)
  cost : ∀ s, D.budget s ≤ E.budget s
  entry : ∀ s v, E.initial s v → D.initial s (forget v)
  sim : ∀ i v r l u, E.see v (wire i) r l u →
    D.see (forget v) i (translate i r) l (forget u)
  meaning : ∀ v, E.truth v=D.truth (forget v)
  verdict : ∀ a, (emit a).1=a.1
  available : ∀ a, sub (D.needs a) P → sub (E.needs (emit a)) Q
  effect : ∀ v a u, release E v (emit a) u ↔ release D (forget v) a u
  successor : ∀ v a u s, E.after v (emit a) u s → D.after (forget v) a u s
  delivery : ∀ v a u, (∃ s, D.after (forget v) a u s) → ∃ s, E.after v (emit a) u s

namespace Adapter
variable {D E P Q}
variable (M : Adapter D E P Q)

def recode : Plan I R A → Plan I T B
  | .leaf a => .leaf (M.emit a)
  | .ask i k => .ask (M.wire i) (fun r => recode (k (M.translate i r)))

def project (z : V × Bool) : W × Bool := (M.forget z.1,z.2)

theorem runBack (p : Plan I R A) {v w : V × Bool} {c : Bool × B}
    (h : Run E (M.recode p) v w c) :
    ∃ a, c=M.emit a ∧ Run D p (M.project v) (M.project w) a := by
  induction p generalizing v w c with
  | leaf a =>
    rw [recode] at h
    cases h
    exact ⟨a,rfl,.finish ..⟩
  | ask i k ih =>
    rw [recode] at h
    cases h with
    | read x t =>
      obtain ⟨a,b,f⟩ := ih _ t
      exact ⟨a,b,.read (M.sim i _ _ _ _ x) f⟩

theorem postBack (i : I) (r : T) {X : Bel W} {Y : Bel V}
    (z : ∀ u, Y u → X (M.project u)) :
    ∀ v, post E Y (M.wire i) r v → post D X i (M.translate i r) (M.project v) := by
  rintro v ⟨u,l,h,t,k⟩
  exact ⟨_,l,z u h,M.sim i _ _ _ _ t,k⟩

theorem within (p : Plan I R A) {X : Bel W} {Y : Bel V} {U L : Pool I} {m n}
    (z : ∀ u, Y u → X (M.project u)) (a : ∀ i, U i → L (M.wire i))
    (b : m≤n) (f : fits (game D (fun _ => True) P) p X m U) :
    fits (game E (fun _ => True) Q) (M.recode p) Y n L := by
  induction p generalizing X Y U L m n with
  | leaf => exact trivial
  | ask i k ih =>
    cases m with
    | zero => exact False.elim f
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [recode,fits]
        refine ⟨a _ f.1,?_⟩
        intro r ok
        obtain ⟨w,h⟩ := ok
        have old : possible D X i (M.translate i r) := ⟨_,M.postBack i r z w h⟩
        exact ih _ (M.postBack i r z)
          (fun j t => ⟨a _ t.1,fun e => t.2 (M.distinct j i e)⟩)
          (Nat.le_of_succ_le_succ b) (f.2 _ old)

theorem transport {x : S} {X : S → Prop} {p : Plan I R A}
    (h : stepOK D P X x p) :
    stepOK E Q X x (M.recode p) := by
  have back {z c} (e : reaches E (root E x) (M.recode p) z c) :
      ∃ a, c=M.emit a ∧ reaches D (root D x) p (M.project z) a := by
    obtain ⟨u,b,t⟩ := e
    obtain ⟨a,k,f⟩ := M.runBack p t
    exact ⟨a,k,_,⟨M.entry _ _ b.1,b.2⟩,f⟩
  refine ⟨⟨M.within p (fun _ b => ⟨M.entry _ _ b.1,b.2⟩) M.stock
    (M.cost x) h.1.1,?_⟩,?_⟩
  · intro z c e
    obtain ⟨a,rfl,u⟩ := back e
    obtain ⟨r,l,v,g⟩ := h.1.2 _ _ u
    refine ⟨M.available _ r,l,((M.verdict _).trans v).trans (M.meaning _).symm,?_⟩
    intro d
    have eq : wanted D (M.forget z.1) d ↔ wanted E z.1 d := by
      simp only [wanted,M.meaning]
    exact ⟨(M.effect ..).trans ((g d).1.trans eq),M.delivery _ _ _ (g d).2⟩
  rintro y ⟨z,c,d,e,t⟩
  obtain ⟨a,rfl,u⟩ := back e
  exact h.2 y ⟨_,_,_,u,M.successor _ _ _ _ t⟩

include M in
theorem carries {s : S} (h : kernel D P s) : kernel E Q s := by
  refine ⟨kernel D P,h,?_⟩
  intro x z
  obtain ⟨p,a⟩ := (preIff ..).mp ((unfoldKernel ..).mp z)
  exact (preIff ..).mpr ⟨_,M.transport a⟩

theorem permit {s : S} {p : Plan I R A} (h : gate D P s p) :
    gate E Q s (M.recode p) := by
  obtain ⟨a,b⟩ := M.transport h
  exact ⟨a,fun _ v => M.carries (b _ v)⟩
end Adapter
end Mutable
