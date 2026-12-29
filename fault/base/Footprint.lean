import Live
/- Protection is a restriction on the implementable updates. Nothing
   says that the default action is good, only that it remains possible. -/
namespace Mutable.Cut
open Endo Endo.Robust Endo.Sensors
variable {I V X A Y U E Q : Type} (B : Arena V U E) (J : Interface V X A Y) (D : Spec)
structure Cost (V U I : Type) where
  uses : Nat → V → U → I → Prop
  base : Nat → V → U
  free : ∀ g v i,¬uses g v (base g v) i

variable (C : Cost V U I)
def avoids (P S : I → Prop) := ∀ i,P i → ¬S i
def respects (P : I → Prop) (L : Law V Q U) :=
  ∀ g v q,avoids P (C.uses g v (L g v q))

-- No restriction on unapproved code on other branches, except for
-- the same lock. Q can encode any number of proposals.
def protectedBy (Q : Type) (P : I → Prop) :=
  ∀ L : Law V Q U,respects C P L → secure B J D L

inductive Trail : Nat → V → (I → Prop) → Prop where
  | start : Trail 0 B.G.root (fun _ => False)
  | append {g v S} (p : Trail g v S) (a : U) (e : E) :
      Trail (g+1) (B.apply v a e) (fun i => S i ∨ C.uses g v a i)

def fatal (S : I → Prop) := ∃ g v,Trail B C g v S ∧ ¬ready B J D g v

theorem earlier {L M : Law V Q U} {n w} (a : Visit B L n w)
    (same : ∀ i,i<n → ∀ v q,L i v q=M i v q) : Visit B M n w := by
  induction a with
  | root => exact .root
  | @next i v _ q e ih =>
    rw [same i (Nat.lt_succ_self _)]
    exact .next (ih (fun j h => same j (by omega))) _ _

theorem realize [Nonempty Q] {P S : I → Prop} {g v} (p : Trail B C g v S)
    (d : avoids P S) : ∃ L : Law V Q U,respects C P L ∧ Visit B L g v := by
  classical
  obtain ⟨q⟩ := ‹Nonempty Q›
  induction p with
  | start => exact ⟨fun i v _ => C.base i v,fun i v _ j _ => C.free i v j,.root⟩
  | @append n w s _ a e ih =>
    obtain ⟨L,r,z⟩ := ih (fun i h y => d i h (.inl y))
    let M : Law V Q U := fun i v b => if i=n ∧ v=w then a else L i v b
    refine ⟨M,?_,?_⟩
    · intro i v b
      unfold M;split
      next t =>
        obtain ⟨rfl,rfl⟩ := t
        exact fun j l h => d j l (.inr h)
      exact r i v b
    have m : Visit B M n w := earlier B z (by
      intro i h v b
      simp [M,show i≠n by omega])
    have res := Visit.next m q e
    rw [show M n w q=a by simp [M]] at res
    exact res

theorem trace {L : Law V Q U} {P} (z : respects C P L) {g v}
    (a : Visit B L g v) : ∃ S,Trail B C g v S ∧ avoids P S := by
  induction a with
  | root => exact ⟨_,.start,fun _ _ h => h⟩
  | @next n w _ q e ih =>
    obtain ⟨S,p,d⟩ := ih
    exact ⟨_,.append p (L n w q) e,fun i b t => t.elim (d i b) (z _ _ _ i b)⟩

theorem pathCut (Q : Type) [Nonempty E] [Nonempty Q]
    (h : Nested J.plant J.data) (P : I → Prop) :
    protectedBy B J D C Q P ↔ ∀ S,fatal B J D C S → ∃ i,P i ∧ S i := by
  constructor
  · rintro ok S ⟨g,v,p,no⟩
    apply Classical.byContradiction
    intro notHit
    obtain ⟨L,r,z⟩ := realize B C (Q:=Q) (P:=P) p (fun i a b => notHit ⟨i,a,b⟩)
    exact no ((allEdits _ _ _ _ h).mp (ok L r) _ _ z)
  intro hit L r
  apply (allEdits _ _ _ _ h).mpr
  intro g v a
  obtain ⟨_,p,d⟩ := trace B C r a
  apply Classical.byContradiction
  intro no
  obtain ⟨i,b,t⟩ := hit _ ⟨g,v,p,no⟩
  exact d i b t

-- Scanned against an immutable external contract, not an evaluation
-- that can be made true by rewriting a local definition of success.
theorem impossible (Q : Type) [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data) :
    (¬∃ P,protectedBy B J D C Q P) ↔ fatal B J D C (fun _ => False) := by
  constructor
  · intro no
    by_cases a : ∃ S,fatal B J D C S ∧ ¬∃ i,S i
    · obtain ⟨S,b,c⟩ := a
      have eq : S=(fun _ => False) := by
        funext i;exact propext ⟨fun j => c ⟨_,j⟩,False.elim⟩
      rw [←eq];exact b
    apply False.elim;apply no
    refine ⟨fun _ => True,(pathCut B J D C Q h _).mpr ?_⟩
    intro S b
    obtain ⟨i,j⟩ := (Classical.byContradiction (fun z => a ⟨S,b,z⟩) : ∃ i,S i)
    exact ⟨i,trivial,j⟩
  rintro bad ⟨P,z⟩
  obtain ⟨_,_,f⟩ := (pathCut B J D C Q h _).mp z _ bad
  exact f
end Mutable.Cut
