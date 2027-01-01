import AmbiguousPrefix
namespace Belief
open Effect Terminal OldAuthority Charters Migration
variable {X I V Q K R : Type} {s : Site X I V Q} {root : X}
  {issue : K → X → Prop} {pay : K → X → Option (Cmd I) → X → Prop}
local notation "E" => Sample s root issue pay

-- Newest observation first. A valid witness must retain both the old
-- state and the debt it actually came with. It cannot recombine them.
inductive Possible (obs : E → R → Prop) : List R → Hist X K → Prop where
  | start : Possible obs [] (root,fun _ => False)
  | more {log : List R} (e : E) (r : R) : Possible obs log e.pre → obs e r →
      Possible obs (r::log) (e.dest,after e)

def unionDue (obs : E → R → Prop) (log : List R) (k : K) :=
  ∃ x, Possible obs log x ∧ x.2 k

theorem conservative (obs : E → R → Prop) (log : List R) (x : Hist X K)
    (p : Possible obs log x) (k : K) (h : x.2 k) :
    unionDue obs log k := ⟨x,p,h⟩

theorem least (obs : E → R → Prop) (u : List R → K → Prop) :
    (∀ log x, Possible obs log x → ∀ k, x.2 k → u log k) ↔
    ∀ log k, unionDue obs log k → u log k := by
  constructor
  · rintro h log k ⟨x,p,d⟩;exact h log x p k d
  exact fun h l x p k d => h l k ⟨x,p,d⟩

theorem step (obs : E → R → Prop) (r : R) (l : List R) (k : K) :
    unionDue obs (r::l) k ↔
      ∃ e, Possible obs l e.pre ∧ obs e r ∧ after e k := by
  constructor
  · rintro ⟨x,p,d⟩
    cases p with
    | more e _ q t => exact ⟨e,q,t,d⟩
  rintro ⟨e,q,t,d⟩
  exact ⟨_,.more e r q t,d⟩

theorem readout (obs : E → R → Prop) :
    (∃ f : List R → K → Prop, ∀ l x, Possible obs l x → f l=x.2) ↔
    ∀ l x y, Possible obs l x → Possible obs l y → x.2=y.2 := by
  constructor
  · rintro ⟨f,h⟩ l x y a b;exact (h l x a).symm.trans (h l y b)
  intro same
  refine ⟨unionDue obs,?_⟩
  intro l x p
  funext k;apply propext
  refine ⟨?_,fun d => ⟨_,p,d⟩⟩
  rintro ⟨y,v,u⟩
  rw [same l x y p v];exact u

open AmbiguousPrefix
theorem realBranch (v : Bool) :
    Possible obs [true,false] ((second v).dest, after (second v)) := by
  exact .more (second v) true (.more (first v) false .start (stageOne v).2) (stageTwo v).1

theorem repaired :
    unionDue obs [true,false] false ∧ ¬hold obs (hold obs allDue false) true false :=
  ⟨⟨_,realBranch true,unpaid⟩,by rw [keepAll];exact erased⟩

-- Both histories are still possible. Keeping the obligation does
-- not turn an ambiguous observation into exact knowledge.
theorem noExact :
    ¬∃ f : List Bool → Bool → Prop, ∀ l x, Possible obs l x → f l=x.2 := by
  intro h
  have eq := (readout obs).mp h _ _ _ (realBranch true) (realBranch false)
  have r : after (second false) false := by
    change after (second true)=after (second false) at eq
    rw [←eq];exact unpaid
  exact r.2 alternative.2
end Belief
