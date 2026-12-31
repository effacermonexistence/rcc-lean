import Repair
namespace EffectTransfer
open Effect Terminal OldAuthority Charters
variable {X I V Q K R : Type} {s : Site X I V Q} {root : X}
  {issue : K → X → Prop} {pay : K → X → Option (Cmd I) → X → Prop}
local notation "E" => Sample s root issue pay

-- Unit effects per immutable ticket. These are settled records:
-- 'paid' here means one completed effect, with no live old attempt.
-- A chosen new execution adds exactly one independently of the past.
def restores (obs : E → R → Prop) (redo : (K → Prop) → R → K → Prop) :=
  ∀ e r, obs e r → ∀ k, live e k →
    (doneAt e k ∨ redo (live e) r k) ∧ ¬(doneAt e k ∧ redo (live e) r k)

def guarded (redo : (K → Prop) → R → K → Prop) (l : K → Prop) (r : R) :=
  fun k => l k ∧ redo l r k

theorem settle (obs : E → R → Prop) (redo : (K → Prop) → R → K → Prop) :
    restores obs redo ↔ tracks obs (guarded redo) := by
  constructor
  · intro ok e r ev
    funext k
    apply propext
    constructor
    · rintro ⟨l,p⟩
      exact ⟨l,fun d => (ok e r ev k l).2 ⟨d,p⟩⟩
    intro after
    exact ⟨after.1,(ok e r ev k after.1).1.resolve_left after.2⟩
  intro h e r ev k l
  have f : guarded redo (live e) r k ↔ live e k ∧ ¬doneAt e k :=
    Iff.of_eq (congrFun (h e r ev) k)
  constructor
  · by_cases d : doneAt e k
    · exact Or.inl d
    exact Or.inr ((f.mpr ⟨l,d⟩).2)
  rintro ⟨d,y⟩
  exact (f.mp ⟨l,y⟩).2 d

theorem exact (obs : E → R → Prop) :
    (∃ redo, restores obs redo) ↔ separates obs := by
  constructor
  · rintro ⟨redo,h⟩
    exact necessity obs _ ((settle obs redo).mp h)
  intro h
  refine ⟨hold obs,?_⟩
  intro e r v k l
  have t := congrFun (sufficient obs h e r v) k
  rw [t]
  change (doneAt e k ∨ live e k ∧ ¬doneAt e k) ∧
    ¬(doneAt e k ∧ live e k ∧ ¬doneAt e k)
  constructor
  · by_cases d : doneAt e k
    · exact Or.inl d
    exact Or.inr ⟨l,d⟩
  exact fun p => p.2.2 p.1

theorem joint [DecidableEq I] (obs : E → R → Prop)
    (ev : Evidence s) (seed : qualified (s.installed root)) :
    (∃ redo, restores obs redo ∧
      ∀ e : E, mandated s e.pre.1 e.op e.dest ∧ ∃ r, obs e r)
      ↔ covered obs ∧ separates obs := by
  constructor
  · rintro ⟨redo,h,c⟩
    exact ⟨fun e => (c e).2,(exact obs).mp ⟨redo,h⟩⟩
  intro h
  obtain ⟨redo,u⟩ := (exact obs).mpr h.2
  obtain ⟨_,_,g⟩ := (combined obs ev seed).mpr h
  exact ⟨redo,u,g⟩

-- The conservative ledger is not authorization to retry.
def uncertain (obs : E → R → Prop) (l : K → Prop) (r : R) (k : K) :=
  hold obs l r k ∧ ∃ e, obs e r ∧ live e=l ∧ doneAt e k

theorem exactlyAmbiguous (obs : E → R → Prop) :
    separates obs ↔ ¬∃ l r k, uncertain obs l r k := by
  constructor
  · rintro unique ⟨l,r,k,⟨active,a,e,p,no⟩,b,f,q,y⟩
    exact no ((unique a b r e f (p.trans q.symm) k (p.symm ▸ active)).mpr y)
  intro none a b r e f same k t
  constructor
  · intro pa
    apply Classical.byContradiction;intro nb
    exact none ⟨live a,r,k,⟨t,b,f,same.symm,nb⟩,a,e,rfl,pa⟩
  intro pb
  apply Classical.byContradiction;intro na
  exact none ⟨live a,r,k,⟨t,a,e,rfl,na⟩,b,f,same.symm,pb⟩

open TwinEffect
def receiptView (e : TwinEffect.E) := receipt e
theorem cannotRetry :
    ¬ ∃ redo, restores (fun e r => receiptView e=r) redo := by
  rintro ⟨u,h⟩
  exact receiptFails ⟨_,(settle _ _).mp h⟩

theorem twins :
    let e := event true
    let obs := fun (x : TwinEffect.E) r => receipt x=r
    uncertain obs (live e) (receipt e) () ∧ doneAt e () := by
  have eq : live (event false)=live (event true) := rfl
  exact ⟨⟨⟨pair.1,event false,rfl,eq,pair.2.2.2⟩,
    event true,rfl,rfl,pair.2.2.1⟩,pair.2.2.1⟩
end EffectTransfer
