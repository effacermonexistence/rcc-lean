import Sampling
namespace Window.Last
open Meter Meter.Clock
variable (C : Pool) (t h : Nat)

def direct := ∃ b,C t b ∧ b≤h
-- Nonzero read offsets. Only timers that can recruit an affordable
-- row at least as long can contribute.
def relevant (j : Nat) := 0<j ∧ ∃ v,Window.pair C t h (j+1) v
open Classical in
noncomputable def positions := (List.range t).filter (fun j => decide (relevant C t h j))

theorem mem (j) : j∈positions C t h ↔ relevant C t h j := by
  simp only [positions,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  intro a;refine ⟨?_,a⟩
  obtain ⟨_,_,_,_,_,b,_⟩ := a
  omega

theorem one (u v) (a : Window.pair C t h u v) (no : ¬direct C t h) (j : Nat) :
    ¬agrees lastBit u v t j ↔ j=u-1 := by
  obtain ⟨_,⟨i,q,z⟩,l,b,c⟩ := a
  have e : v=t → u≠t := by
    intro f _;exact no ⟨i,f ▸ q,z⟩
  unfold agrees lastBit
  by_cases x : j=u-1
  · subst j
    by_cases k : u=t
    · have s : v≠t := fun g => e g k
      simp [show u- (u-1)=1 by omega,show v-(u-1)≠1 by omega,
            show u-1<u by omega,show t-(u-1)=1 by omega]
    simp [show u-(u-1)=1 by omega,show t-(u-1)≠1 by omega,show u-1<u by omega]
  rw [iff_false_intro x,iff_false,Classical.not_not]
  intro u₀
  simp [show u-j≠1 by omega,show v-j≠1 by omega,show t-j≠1 by omega]

theorem target (L) (pos : 0<t) :
    blocks lastBit C t h L ↔ ¬direct C t h ∧ ∀ j,j∈positions C t h → j∈L := by
  constructor
  · intro a
    have no : ¬direct C t h := by
      rintro ⟨i,q,l⟩
      obtain ⟨_,_,e⟩ := a t t ⟨⟨i,q⟩,⟨i,q,l⟩,pos,Nat.le_refl _,Nat.le_refl _⟩
      exact e (fun _ => ⟨rfl,rfl⟩)
    refine ⟨no,?_⟩
    intro j m
    obtain ⟨p,v,w⟩ := (mem C t h j).mp m
    obtain ⟨i,l,z⟩ := a _ _ w
    have := (one _ _ _ _ _ w no i).mp z
    have e : i=j := by omega
    subst i
    exact (List.mem_cons.mp l).resolve_left (Nat.ne_of_gt p)
  rintro ⟨no,k⟩ u v q
  refine ⟨u-1,?_,(one _ _ _ _ _ q no _).mpr rfl⟩
  by_cases e : u=1
  · subst u;exact List.mem_cons_self
  apply List.mem_cons_of_mem;apply k
  rw [mem];have := q.2.2.1
  exact ⟨by omega,v,by rw [show u-1+1=u by omega];exact q⟩

theorem count (l s : List Nat) (nd : l.Nodup) (sub : ∀ j,j∈l → j∈s) :
    l.length≤s.length := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have u := sub i List.mem_cons_self
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have k := ih (s.erase i) b (by
      intro j v;apply (List.mem_erase_of_ne (show j≠i from fun z => a (z ▸ v))).mpr
      exact sub _ (List.mem_cons_of_mem _ v))
    rw [List.length_erase_of_mem u] at k
    have := List.length_pos_of_mem u;rw [List.length_cons];omega

theorem leastDepth (pos : 0<t) (n) :
    ¬inherits lastBit C t h n ↔ ¬zero C ∧ ¬direct C t h ∧ (positions C t h).length≤n := by
  rw [threshold]
  constructor
  · rintro ⟨b,L,k,v⟩
    obtain ⟨x,y⟩ := (target _ _ _ _ pos).mp v
    exact ⟨b,x,Nat.le_trans (count _ _
      (List.Nodup.sublist List.filter_sublist List.nodup_range) y) k⟩
  rintro ⟨b,x,y⟩
  exact ⟨b,_,y,(target _ _ _ _ pos).mpr ⟨x,fun _ z => z⟩⟩
end Window.Last
