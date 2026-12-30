import Obstructions
namespace Drain.Queue
variable {I : Type} [DecidableEq I] {L : List I}
def single (i : I) : Job I := ⟨fun j => if j=i then 1 else 0,0⟩
omit [DecidableEq I] in
theorem ones (l : List I) : total l (fun _ => 1)=l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [cons,ih,List.length_cons];omega

theorem tight (nd : L.Nodup) (u : 0<L.length) :
    ¬fits L (fun w => ∃ i,i∈L ∧ single i=w) (L.length-1) ∧
    ∀ x,x∈L → fits L (fun w => ∃ i,i∈L ∧ i≠x ∧ single i=w) (L.length-1) := by
  constructor
  · rintro ⟨p,h,z⟩
    have v (i) (t : i∈L) : 1≤solo p i := by
      have := (front (z _ ⟨i,t,rfl⟩) t).1;simpa [single] using this
    have j := inc (f:=fun _ => 1) v;rw [ones] at j
    have := charged L nd p;omega
  intro x k
  let f := fun j => if j=x then 0 else 1
  have e := equation nd k (fun _ => 1) (⟨fun _ => 0,0⟩ : Job I)
  rw [ones] at e
  change total L f+1=L.length+0 at e
  refine ⟨serial L f,by rw [(accounting _ _).1];omega,?_⟩
  rintro _ ⟨j,t,m,rfl⟩
  refine ⟨_,[],by rw [List.append_nil],Nat.le_of_eq (accounting _ _).2.1,?_⟩
  intro i l
  have w := (accounting L f).2.2 i l
  by_cases a : i=j
  · subst i;simpa [single,f,m,(accounting L f).2.1] using w
  simp [single,a]

-- A common code may be chosen iff none of its fibers contains a bad
-- tuple. Overlapping reports are allowed, so this need not be a partition.
variable {Z : Type}
theorem signal (nd : L.Nodup) (B : Z → Job I → Prop) (D) :
    (∃ p : Z → Word I,∀ z,(p z).length≤D ∧
      ∀ w,B z w → serves L (p z) w.demand w.reserve) ↔
      ∀ z,cells L (B z) D := by
  constructor
  · rintro ⟨p,k⟩ z;exact (checkCells nd _ _).mp ⟨p z,k z⟩
  intro h
  have f (z) := (checkCells nd _ _).mpr (h z)
  exact ⟨fun z => (f z).choose,fun z => (f z).choose_spec⟩

-- A single tick suffices to serve either singleton, but it need not
-- suffice for their union. Uniformly forcing a shared pulse costs one.
def pair (b : Nat) (w : Job Bool) :=
  ∃ i,w=⟨(single i).demand,b⟩
theorem trade (b D : Nat) : fits [false,true] (pair b) D ↔
    1≤D ∧ 2≤D+b := by
  let f := fun _ : Bool => 1-b
  have s : floorAt [false,true] (pair b) f := by
    constructor
    · rintro i _ _ ⟨j,rfl⟩
      simp only [mandatory,single,f];split <;> omega
    exact fun i _ => .inr ⟨_,⟨i,rfl⟩,by simp [mandatory,single,f]⟩
  rw [frontier (by decide) s]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f]
  constructor
  · rintro ⟨_,w⟩
    have := w false (by simp) _ ⟨false,rfl⟩
    simp [single] at this;omega
  rintro ⟨m,k⟩
  refine ⟨by omega,?_⟩
  rintro i _ _ ⟨j,rfl⟩;simp only [single];split <;> omega
end Drain.Queue
