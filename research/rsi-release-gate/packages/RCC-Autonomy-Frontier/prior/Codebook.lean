import ReleaseQ

namespace Drain.Code
open Queue
variable {I : Type} [DecidableEq I] {L : List I}
def target (i : I) (n : Nat) := fun j => if j=i then n else 0
def useful (p : Word I) (n h : Nat) (i : I) :=
  ∃ u v,p=u++v ∧ shared u≤h ∧ n≤solo u i+shared u
theorem trueDemand {i} (a : i∈L) (p : Word I) (n h) :
    useful p n h i ↔ serves L p (target i n) h := by
  constructor
  · rintro ⟨u,v,r,c,w⟩
    refine ⟨u,v,r,c,?_⟩
    intro j _
    by_cases e : j=i
    · simpa [target,e] using w
    simp [target,e]
  rintro ⟨u,v,e,c,w⟩
  exact ⟨u,v,e,c,by simpa [target] using w i a⟩
omit [DecidableEq I] in
theorem flat (l : List I) (r) : total l (fun _ => r)=l.length*r := by
  induction l with
  | nil => simp [total]
  | cons i l ih => rw [cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def duration (b n h : Nat) := b*(n-h)+min n h
theorem lower (nd : L.Nodup) {p n h}
    (b : ∀ i,i∈L → useful p n h i) (u : L≠[]) :
    duration L.length n h≤p.length := by
  have small (i) (a : i∈L) : n-h≤solo p i := by
    have := (front ((trueDemand a _ _ _).mp (b i a)) a).1
    simp only [target,if_pos] at this;omega
  obtain ⟨i,a⟩ := List.exists_mem_of_ne_nil _ u
  have w := (front ((trueDemand a _ _ _).mp (b i a)) a).2
  simp only [target,if_pos] at w
  have m := gap (f:=fun _ => n-h) small a
  rw [flat] at m
  have := charged L nd p
  dsimp only at m
  unfold duration;omega

def word (l : List I) (n h) :=
  serial l (fun _ => n-h) ++ List.replicate (min n h) none
theorem upper (l : List I) (n h : Nat) :
    (word l n h).length=duration l.length n h ∧ ∀ i,i∈l → useful (word l n h) n h i := by
  constructor
  · unfold word duration;rw [List.length_append,(accounting _ _).1,flat,List.length_replicate]
  intro i a
  apply (trueDemand a _ _ _).mpr
  apply late
  intro j _
  unfold target;split <;> omega

def relay (l : List I) (n h k D : Nat) :=
  ∃ C : List (Word I),C.length≤k ∧ (∀ p,p∈C → p.length≤D) ∧
     ∀ i,i∈l → ∃ p,p∈C ∧ useful p n h i

omit [DecidableEq I] in
theorem split (f : I → Bool) (l : List I) :
    (l.filter f).length+(l.filter (fun i => !(f i))).length=l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases a : f i <;> simp [a] <;> omega

theorem pigeon (nd : L.Nodup) {n h D}
    (a : min n h≤D) (C : List (Word I)) (fit : ∀ p,p∈C → p.length≤D)
    (s : ∀ i,i∈L → ∃ p,p∈C ∧ useful p n h i) :
    ∃ b, L.length≤C.length*b ∧ duration b n h≤D := by
  classical
  induction C generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨0,Nat.zero_le _,by simpa [duration]⟩
    | cons i l => obtain ⟨_,q,_⟩ := s i (by simp);cases q
  | cons p l ih =>
    let f := fun i => decide (useful p n h i)
    have k : duration (L.filter f).length n h≤D := by
      by_cases g : L.filter f=[]
      · simpa [duration,g]
      apply Nat.le_trans (lower (List.Nodup.sublist List.filter_sublist nd) _ g)
        (fit p (by simp))
      intro i z;exact of_decide_eq_true (List.mem_filter.mp z).2
    have y (i) (z : i∈L.filter (fun j => !(f j))) : ∃ q,q∈l ∧ useful q n h i := by
      obtain ⟨b,c⟩ := List.mem_filter.mp z
      obtain ⟨q,r,t⟩ := s i b
      rcases List.mem_cons.mp r with rfl|m
      · simp [f,t] at c
      exact ⟨_,m,t⟩
    obtain ⟨j,m,w⟩ := ih (List.Nodup.sublist List.filter_sublist nd)
      (fun q b => fit q (List.mem_cons_of_mem _ b)) y
    have v := split f L
    by_cases e : (L.filter f).length≤j
    · exact ⟨j,by rw [List.length_cons,Nat.succ_mul];omega,w⟩
    have := Nat.mul_le_mul_left l.length (Nat.le_of_not_ge e)
    exact ⟨_,by rw [List.length_cons,Nat.succ_mul];omega,k⟩

theorem pack (L : List I) (n h D b k) (v : L.length≤k*b)
    (w : duration b n h≤D) : relay L n h k D := by
  induction k generalizing L with
  | zero =>
    have a := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (show L.length≤0 by simpa using v))
    subst L;exact ⟨[],by simp,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at v
    obtain ⟨C,x,y,z⟩ := ih (L.drop b) (by rw [List.length_drop];omega)
    refine ⟨word (L.take b) n h::C,by simp;omega,?_,?_⟩
    · intro p a
      rcases List.mem_cons.mp a with rfl|m
      · rw [(upper _ _ _).1,List.length_take]
        exact Nat.le_trans (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) _) w
      exact y p m
    intro i a
    have q := List.mem_append.mp (show i∈(L.take b)++(L.drop b) by rw [List.take_append_drop];exact a)
    rcases q with u|u
    · exact ⟨_,List.mem_cons_self,(upper _ _ _).2 i u⟩
    obtain ⟨p,o,j⟩ := z i u
    exact ⟨p,List.mem_cons_of_mem _ o,j⟩

theorem optimal (nd : L.Nodup) (nonempty : L≠[]) (n h D k : Nat) (pos : 0<k) :
    relay L n h k D ↔ duration ((L.length-1)/k+1) n h≤D := by
  constructor
  · rintro ⟨C,w,fit,t⟩
    obtain ⟨i,u⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨p,m,z⟩ := t i u
    have c := lower (L:=[i]) (by simp) (fun j r =>
       (show j=i by simpa using r).symm ▸ z) (by simp)
    have e := fit p m
    unfold duration at c
    obtain ⟨b,l,j⟩ := pigeon nd (by omega : min n h≤D) C fit t
    have q := Nat.le_trans l (Nat.mul_le_mul_right b w)
    have gl : 0<L.length := List.length_pos_of_mem u
    have v : (L.length-1)/k<b := (Nat.div_lt_iff_lt_mul pos).mpr
      (by rw [Nat.mul_comm];omega)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _) j
  intro a
  apply pack _ _ _ _ _ k _ a
  rw [Nat.mul_succ];have := Nat.mod_add_div (L.length-1) k
  have := Nat.mod_lt (L.length-1) pos;omega
end Drain.Code
