import FrontierQ
namespace Drain.Queue
variable {I : Type} [DecidableEq I] {L : List I} (nd : L.Nodup)
    (B : Job I → Prop) (D : Nat)

def cells (L : List I) (B : Job I → Prop) (D : Nat) :=
  ∀ f : I → Job I,(∀ j,j∈L → B (f j)) →
    ∀ i,i∈L → peak L i (fun j => mandatory (f j) j) (f i)≤D
omit [DecidableEq I] in
theorem coordinate {a} (u : a∈L) (f : I → Nat) : f a≤total L f := by
  induction L with
  | nil => cases u
  | cons i l ih =>
    rw [cons]
    rcases List.mem_cons.mp u with rfl|z
    · omega
    have := ih z;omega

include nd
theorem checkCells : fits L B D ↔ cells L B D := by
  classical
  constructor
  · rintro ⟨p,h,k⟩ f u a b
    have v : ∀ j,j∈L → mandatory (f j) j≤solo p j := by
      intro j w;have := (front (k _ (u j w)) w).1;unfold mandatory;omega
    let x := fun j => mandatory (f j) j
    have e := equation nd b x (f a)
    have t : total L x+solo p a≤total L (solo p)+x a := gap v b
    have := (front (k _ (u a b)) b).2
    have := charged L nd p
    change peak L a x (f a) ≤ D;omega
  intro h
  have b (i) (u : i∈L) (w) (z : B w) : w.demand i≤D := by
    have a := h (fun _ => w) (fun _ _ => z) i u
    apply Nat.le_trans _ a
    simpa only [if_pos] using coordinate u
      (fun j => if j=i then w.demand j else mandatory w j)
  obtain ⟨f,r⟩ := existsFloor b
  have test (i) (u : i∈L) (w) (z : B w) :
      total L f+w.demand i≤D+f i := by
    have xs (j) : ∃ x,B x ∧ (j=i → x=w) ∧ (j∈L → j≠i → mandatory x j=f j) := by
      by_cases e : j∈L ∧ j≠i
      · rcases r.2 j e.1 with l|⟨x,m,d⟩
        · exact ⟨w,z,fun _ => rfl,fun _ _ => by have := r.1 j e.1 w z;omega⟩
        exact ⟨x,m,fun p => False.elim (e.2 p),fun _ _ => d⟩
      exact ⟨w,z,fun _ => rfl,fun t y => False.elim (e ⟨t,y⟩)⟩
    let y := fun j => (xs j).choose
    have k := h y (fun j _ => (xs j).choose_spec.1) i u
    have eq : peak L i (fun j => mandatory (y j) j) (y i)=peak L i f w := by
      unfold peak total
      apply congrArg List.sum
      apply List.map_congr_left
      intro j l
      by_cases e : j=i
      · subst j;rw [show y i=w from (xs i).choose_spec.2.1 rfl]
        simp
      rw [if_neg e,if_neg e];exact (xs j).choose_spec.2.2 l e
    rw [eq] at k;have := equation nd u f w;omega
  apply (frontier nd r D).mpr
  refine ⟨?_,test⟩
  by_cases m : ∃ i,i∈L ∧ 0<f i
  · obtain ⟨i,u,k⟩ := m
    rcases r.2 i u with e|⟨w,z,l⟩
    · omega
    have := test i u w z;unfold mandatory at l;omega
  have eq : L.map f=L.map (fun _ => 0) := by
    apply List.map_congr_left;intro i u
    exact Nat.eq_zero_of_not_pos (fun k => m ⟨i,u,k⟩)
  unfold total;rw [eq]
  suffices e : ∀ a : List I,(a.map (fun _ => (0 : Nat))).sum=0 by rw [e];omega
  intro a;induction a <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]

-- A nonworking hidden class has a nonworking subfamily with at most
-- one representative per lane. The class need not be finite.
theorem finiteCore : fits L B D ↔
    ∀ f : I → Job I,(∀ j,j∈L → B (f j)) →
    fits L (fun w => ∃ i,i∈L ∧ f i=w) D := by
  constructor
  · rintro ⟨p,h,k⟩ f a
    exact ⟨p,h,by rintro _ ⟨i,b,rfl⟩;exact k _ (a i b)⟩
  intro h
  apply (checkCells nd B D).mpr
  intro f b
  exact (checkCells nd _ D).mp (h f b) f (fun j l => ⟨j,l,rfl⟩)
end Drain.Queue
