import Codebook

/- Several residual lanes may be live at once. A trusted code of k symbols
   then reduces exactly to lane groups: each symbol owns one group and every
   admissible live set must lie inside a group. -/
namespace Drain.Cover
open Queue Code
variable {I : Type} [DecidableEq I] {L : List I}

-- Demand n on every lane of the live set T, zero elsewhere.
def hot (T : List I) (n : Nat) : I → Nat := fun j => if j∈T then n else 0
-- At most t live lanes, all of them listed lanes. Repeats are harmless.
def upto (L : List I) (t : Nat) (T : List I) := (∀ j,j∈T → j∈L) ∧ T.length≤t

def relay (L : List I) (F : List I → Prop) (n h k D : Nat) :=
  ∃ C : List (Word I),C.length≤k ∧ (∀ p,p∈C → p.length≤D) ∧
    ∀ T,F T → ∃ p,p∈C ∧ serves L p (hot T n) h
def groups (L : List I) (F : List I → Prop) (n h k D : Nat) :=
  ∃ U : List (List I),U.length≤k ∧
    (∀ u,u∈U → u.Nodup ∧ (∀ j,j∈u → j∈L) ∧ (u≠[] → duration u.length n h≤D)) ∧
    ∀ T,F T → ∃ u,u∈U ∧ ∀ j,j∈T → j∈L → j∈u

omit [DecidableEq I] in
theorem fewer {l m : List I} (nd : l.Nodup) (s : ∀ x,x∈l → x∈m) : l.length≤m.length := by
  classical
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have ma : a∈m := s a (by simp)
    have r := ih nl (m:=m.erase a) (fun x z => (List.mem_erase_of_ne
      (fun e : x=a => na (e ▸ z))).mpr (s x (List.mem_cons_of_mem _ z)))
    rw [List.length_erase_of_mem ma] at r
    have := List.length_pos_of_mem ma
    rw [List.length_cons];omega

theorem less {p : Word I} {d e : I → Nat} {b} (s : serves L p d b)
    (le : ∀ i,i∈L → e i≤d i) : serves L p e b := by
  obtain ⟨u,v,r,c,w⟩ := s
  exact ⟨u,v,r,c,fun i a => Nat.le_trans (le i a) (w i a)⟩
theorem widen {u : List I} {p : Word I} {d : I → Nat} {b} (s : serves u p d b)
    (z : ∀ i,i∈L → i∉u → d i=0) : serves L p d b := by
  obtain ⟨x,y,r,c,w⟩ := s
  refine ⟨x,y,r,c,fun i a => ?_⟩
  by_cases m : i∈u
  · exact w i m
  rw [z i a m];exact Nat.zero_le _
theorem lane {p : Word I} {T : List I} {n h j} (s : serves L p (hot T n) h)
    (t : j∈T) (a : j∈L) : useful p n h j := by
  apply (trueDemand a p n h).mpr
  apply less s
  intro i _
  unfold target hot
  by_cases e : i=j
  · subst e;simp [t]
  simp [e]

def plan (u : List I) (n h : Nat) : Word I := if u=[] then [] else word u n h
theorem planFits (u : List I) (n h D) (b : u≠[] → duration u.length n h≤D) :
    (plan u n h).length≤D := by
  unfold plan;split
  · simp
  rename_i e;rw [(upper u n h).1];exact b e
theorem planServes {u T : List I} {n h} (c : ∀ j,j∈T → j∈L → j∈u) :
    serves L (plan u n h) (hot T n) h := by
  unfold plan;split
  · rename_i e;subst e
    refine ⟨[],[],rfl,Nat.zero_le _,fun i a => ?_⟩
    have : i∉T := fun t => by simpa using c i t a
    simp [hot,this]
  apply widen (u:=u)
  · unfold word;apply late
    intro i _;unfold hot;split <;> omega
  intro i a m
  have : i∉T := fun t => m (c i t a)
  simp [hot,this]

-- Exact reduction: a trusted k-symbol code exists iff k lane groups exist.
theorem reduce (nd : L.Nodup) (F : List I → Prop) (n h k D : Nat) :
    relay L F n h k D ↔ groups L F n h k D := by
  classical
  constructor
  · rintro ⟨C,len,fit,srv⟩
    let g := fun p : Word I => L.filter (fun j => decide (useful p n h j))
    have sub (p) : (g p).Nodup := List.Nodup.sublist List.filter_sublist nd
    refine ⟨C.map g,by rw [List.length_map];exact len,?_,?_⟩
    · intro u m
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp m
      refine ⟨sub p,fun j z => (List.mem_filter.mp z).1,fun ne => ?_⟩
      exact Nat.le_trans (lower (sub p)
        (fun i z => of_decide_eq_true (List.mem_filter.mp z).2) ne) (fit p pm)
    intro T f
    obtain ⟨p,pm,s⟩ := srv T f
    exact ⟨g p,List.mem_map.mpr ⟨p,pm,rfl⟩,
      fun j t a => List.mem_filter.mpr ⟨a,decide_eq_true (lane s t a)⟩⟩
  rintro ⟨U,len,good,cov⟩
  refine ⟨U.map (fun u => plan u n h),by rw [List.length_map];exact len,?_,?_⟩
  · intro p m
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp m
    exact planFits u n h D (good u um).2.2
  intro T f
  obtain ⟨u,um,c⟩ := cov T f
  exact ⟨plan u n h,List.mem_map.mpr ⟨u,um,rfl⟩,planServes c⟩

omit [DecidableEq I] in
theorem hitting (U : List (List I)) (miss : ∀ u,u∈U → ∃ j,j∈L ∧ j∉u) :
    ∃ T : List I,T.length≤U.length ∧ (∀ j,j∈T → j∈L) ∧
      ∀ u,u∈U → ∃ j,j∈T ∧ j∉u := by
  induction U with
  | nil => exact ⟨[],Nat.le_refl _,by simp,by simp⟩
  | cons u U ih =>
    obtain ⟨T,len,sub,hit⟩ := ih (fun v m => miss v (List.mem_cons_of_mem _ m))
    obtain ⟨j,jL,ju⟩ := miss u (by simp)
    refine ⟨j::T,by rw [List.length_cons,List.length_cons];omega,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact jL
      exact sub x m
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨j,by simp,ju⟩
    obtain ⟨x,xm,xv⟩ := hit v m
    exact ⟨x,List.mem_cons_of_mem _ xm,xv⟩

omit [DecidableEq I] in
theorem mono {a b : Nat} (n h : Nat) (l : a≤b) : duration a n h≤duration b n h := by
  unfold duration;have := Nat.mul_le_mul_right (n-h) l;omega

-- With at most t live lanes, k≤t trusted symbols buy nothing.
theorem whole (nd : L.Nodup) (ne : L≠[]) {t k} (pos : 0<k) (few : k≤t) (n h D : Nat) :
    relay L (upto L t) n h k D ↔ duration L.length n h≤D := by
  rw [reduce nd]
  constructor
  · rintro ⟨U,len,good,cov⟩
    have full : ∃ u,u∈U ∧ ∀ j,j∈L → j∈u := by
      apply Classical.byContradiction
      intro no
      have miss : ∀ u,u∈U → ∃ j,j∈L ∧ j∉u := by
        intro u m
        apply Classical.byContradiction
        intro q
        exact no ⟨u,m,fun j a => Classical.byContradiction (fun z => q ⟨j,a,z⟩)⟩
      obtain ⟨T,tl,sub,hit⟩ := hitting U miss
      obtain ⟨u,m,c⟩ := cov T ⟨sub,by omega⟩
      obtain ⟨j,jt,ju⟩ := hit u m
      exact ju (c j jt (sub j jt))
    obtain ⟨u,m,all⟩ := full
    have une : u≠[] := by
      obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil _ ne
      intro e;have := all x xm;rw [e] at this;simp at this
    exact Nat.le_trans (mono n h (fewer nd all)) ((good u m).2.2 une)
  intro d
  refine ⟨[L],by simp;omega,?_,?_⟩
  · intro u m
    have e : u=L := by simpa using m
    subst e
    exact ⟨nd,fun j a => a,fun _ => d⟩
  intro T _
  exact ⟨L,by simp,fun j _ a => a⟩

-- t+1 groups over l; each omits a different block of q lanes.
def blocks (q : Nat) : Nat → List I → List (List I)
  | 0,l => [l.drop q]
  | t+1,l => l.drop q :: (blocks q t (l.drop q)).map (fun w => l.take q ++ w)

omit [DecidableEq I] in
theorem blocksLength (q : Nat) : ∀ t (l : List I),(blocks q t l).length=t+1
  | 0,_ => rfl
  | t+1,l => by rw [blocks,List.length_cons,List.length_map,blocksLength q t]

omit [DecidableEq I] in
theorem blocksShape (q : Nat) : ∀ t (l : List I),l.Nodup → (t+1)*q≤l.length →
    ∀ u,u∈blocks q t l → u.Nodup ∧ (∀ j,j∈u → j∈l) ∧ u.length≤l.length-q
  | 0,l,nd,_,u,m => by
    have e : u=l.drop q := by simpa [blocks] using m
    subst e
    exact ⟨List.Nodup.sublist (List.drop_sublist _ _) nd,
      fun j z => (List.drop_sublist _ _).subset z,Nat.le_of_eq List.length_drop⟩
  | t+1,l,nd,big,u,m => by
    rw [blocks] at m
    have ndr : (l.drop q).Nodup := List.Nodup.sublist (List.drop_sublist _ _) nd
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨ndr,fun j z => (List.drop_sublist _ _).subset z,Nat.le_of_eq List.length_drop⟩
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp m
    have e : (t+1+1)*q=(t+1)*q+q := by rw [Nat.add_mul,Nat.one_mul]
    have pq := Nat.le_mul_of_pos_left q (show 0<t+1 by omega)
    have lr : (t+1)*q≤(l.drop q).length := by rw [List.length_drop];omega
    obtain ⟨wn,ws,wl⟩ := blocksShape q t (l.drop q) ndr lr w wm
    have pw : List.Pairwise (· ≠ ·) (l.take q ++ l.drop q) := by
      rw [List.take_append_drop];exact nd
    obtain ⟨_,_,dis⟩ := List.pairwise_append.mp pw
    refine ⟨List.pairwise_append.mpr ⟨List.Nodup.sublist (List.take_sublist _ _) nd,wn,
      fun a am b bm => dis a am b (ws b bm)⟩,?_,?_⟩
    · intro j z
      rcases List.mem_append.mp z with z|z
      · exact (List.take_sublist _ _).subset z
      exact (List.drop_sublist _ _).subset (ws j z)
    rw [List.length_append,List.length_take]
    rw [List.length_drop] at wl
    omega

theorem blocksCover (q : Nat) : ∀ t (l : List I),l.Nodup → (t+1)*q≤l.length →
    ∀ T : List I,(∀ j,j∈T → j∈l) → T.length≤t → ∃ u,u∈blocks q t l ∧ ∀ j,j∈T → j∈u
  | 0,l,_,_,T,_,len => by
    have e : T=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst e;exact ⟨l.drop q,by simp [blocks],by simp⟩
  | t+1,l,nd,big,T,sub,len => by
    have whole (j) (jt : j∈T) : j∈l.take q ++ l.drop q := by
      rw [List.take_append_drop];exact sub j jt
    by_cases a : ∃ j,j∈T ∧ j∈l.take q
    · let T' := T.filter (fun j => !decide (j∈l.take q))
      have hl : T'.length≤t := by
        have s := Code.split (fun j => decide (j∈l.take q)) T
        obtain ⟨j,jt,ja⟩ := a
        have := List.length_pos_of_mem (List.mem_filter.mpr ⟨jt,decide_eq_true ja⟩ :
          j∈T.filter (fun j => decide (j∈l.take q)))
        change _+T'.length=_ at s
        omega
      have hs : ∀ j,j∈T' → j∈l.drop q := by
        intro j z
        obtain ⟨jt,nj⟩ := List.mem_filter.mp z
        rcases List.mem_append.mp (whole j jt) with y|y
        · simp [y] at nj
        exact y
      have ndr : (l.drop q).Nodup := List.Nodup.sublist (List.drop_sublist _ _) nd
      have e : (t+1+1)*q=(t+1)*q+q := by rw [Nat.add_mul,Nat.one_mul]
      have lr : (t+1)*q≤(l.drop q).length := by rw [List.length_drop];omega
      obtain ⟨w,wm,c⟩ := blocksCover q t (l.drop q) ndr lr T' hs hl
      refine ⟨l.take q ++ w,by rw [blocks];exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,wm,rfl⟩),?_⟩
      intro j jt
      by_cases y : j∈l.take q
      · exact List.mem_append_left _ y
      exact List.mem_append_right _ (c j (List.mem_filter.mpr ⟨jt,by simp [y]⟩))
    refine ⟨l.drop q,by rw [blocks];exact List.mem_cons_self,?_⟩
    intro j jt
    rcases List.mem_append.mp (whole j jt) with y|y
    · exact False.elim (a ⟨j,jt,y⟩)
    exact y

omit [DecidableEq I] in
theorem scale (U : List (List I)) (f : List I → Nat) (c : Nat) :
    total U (fun u => f u*c)=total U f*c := by
  induction U with
  | nil => simp [total]
  | cons u U ih => rw [Queue.cons,Queue.cons,ih,Nat.add_mul]

-- Miss sets that are pairwise disjoint fit inside the universe W.
theorem disjointSum : ∀ (U : List (List I)) (W : List I),W.Nodup →
    (∀ a,a∈U → ∀ b,b∈U.erase a → ∀ x,x∈W → x∉a → x∈b) →
    total U (fun u => (W.filter (fun x => decide (x∉u))).length)≤W.length
  | [],W,_,_ => by simp [total]
  | a::U,W,nd,dis => by
    rw [Queue.cons]
    let W' := W.filter (fun x => decide (x∈a))
    have nd' : W'.Nodup := List.Nodup.sublist List.filter_sublist nd
    have ih := disjointSum U W' nd' (by
      intro a' m b bm x xw xa
      apply dis a' (List.mem_cons_of_mem _ m) b ?_ x (List.mem_filter.mp xw).1 xa
      by_cases e : a=a'
      · subst e;rw [List.erase_cons_head];exact List.mem_of_mem_erase bm
      rw [List.erase_cons_tail (by simpa using e)];exact List.mem_cons_of_mem _ bm)
    have step : total U (fun u => (W.filter (fun x => decide (x∉u))).length)≤
        total U (fun u => (W'.filter (fun x => decide (x∉u))).length) := by
      apply inc
      intro u m
      apply fewer (List.Nodup.sublist List.filter_sublist nd)
      intro x z
      obtain ⟨xw,xu⟩ := List.mem_filter.mp z
      have xu' : x∉u := by simpa using xu
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨xw,decide_eq_true ?_⟩,xu⟩
      apply Classical.byContradiction;intro xa
      exact xu' (dis a (by simp) u (by rw [List.erase_cons_head];exact m) x xw xa)
    have sp := Code.split (fun x => decide (x∈a)) W
    have eq : (W.filter (fun x => !decide (x∈a))).length=(W.filter (fun x => decide (x∉a))).length := by
      congr 1;apply List.filter_congr;intro x _;simp
    change W'.length+_=_ at sp
    omega

-- With at most t live lanes and t+1 groups, some miss set is small.
theorem small (nd : L.Nodup) {t} (U : List (List I)) (len : U.length≤t+1)
    (cov : ∀ T,upto L t T → ∃ u,u∈U ∧ ∀ j,j∈T → j∈L → j∈u) :
    ∃ u,u∈U ∧ (L.filter (fun x => decide (x∉u))).length*(t+1)≤L.length := by
  apply Classical.byContradiction
  intro no
  have big : ∀ u,u∈U → L.length<(L.filter (fun x => decide (x∉u))).length*(t+1) := by
    intro u m;apply Nat.lt_of_not_le;intro z;exact no ⟨u,m,z⟩
  have miss : ∀ u,u∈U → ∃ j,j∈L ∧ j∉u := by
    intro u m
    have b := big u m
    have ne : L.filter (fun x => decide (x∉u))≠[] := by
      intro e;rw [e] at b;simp at b
    obtain ⟨j,jm⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨jl,ju⟩ := List.mem_filter.mp jm
    exact ⟨j,jl,by simpa using ju⟩
  have none : ∀ T : List I,T.length≤t → (∀ j,j∈T → j∈L) → ¬∀ u,u∈U → ∃ j,j∈T ∧ j∉u := by
    intro T tl sub hit
    obtain ⟨u,m,c⟩ := cov T ⟨sub,tl⟩
    obtain ⟨j,jt,ju⟩ := hit u m
    exact ju (c j jt (sub j jt))
  have full : U.length=t+1 := by
    obtain ⟨T,tl,sub,hit⟩ := hitting U miss
    apply Classical.byContradiction;intro ne
    exact none T (by omega) sub hit
  have dis : ∀ a,a∈U → ∀ b,b∈U.erase a → ∀ x,x∈L → x∉a → x∈b := by
    intro a am b bm x xl xa
    apply Classical.byContradiction;intro xb
    have more : ∀ u,u∈(U.erase a).erase b → ∃ j,j∈L ∧ j∉u :=
      fun u m => miss u (List.mem_of_mem_erase (List.mem_of_mem_erase m))
    obtain ⟨T,tl,sub,hit⟩ := hitting _ more
    have l1 := List.length_erase_of_mem am
    have l2 := List.length_erase_of_mem bm
    have l3 := List.length_pos_of_mem bm
    apply none (x::T) (by rw [List.length_cons];omega) ?_ ?_
    · intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact xl
      exact sub j m
    intro u m
    by_cases ea : u=a
    · subst ea;exact ⟨x,by simp,xa⟩
    by_cases eb : u=b
    · subst eb;exact ⟨x,by simp,xb⟩
    obtain ⟨j,jt,ju⟩ := hit u ((List.mem_erase_of_ne eb).mpr ((List.mem_erase_of_ne ea).mpr m))
    exact ⟨j,List.mem_cons_of_mem _ jt,ju⟩
  have sum := disjointSum U L nd dis
  have each := inc (L:=U) (f:=fun _ => L.length+1)
    (g:=fun u => (L.filter (fun x => decide (x∉u))).length*(t+1)) (fun u m => big u m)
  rw [flat,scale,full] at each
  have := Nat.mul_le_mul_right (t+1) sum
  rw [Nat.mul_comm (t+1) (L.length+1),Nat.add_mul,Nat.one_mul] at each
  omega

-- With at most t live lanes, t+1 trusted symbols are exactly worth one omitted block.
theorem next (nd : L.Nodup) (ne : L≠[]) {t} (pos : 0<t) (n h D : Nat) :
    relay L (upto L t) n h (t+1) D ↔ duration (L.length-L.length/(t+1)) n h≤D := by
  rw [reduce nd]
  constructor
  · rintro ⟨U,len,good,cov⟩
    obtain ⟨u,m,s⟩ := small nd U len cov
    have q := (Nat.le_div_iff_mul_le (show 0<t+1 by omega)).mpr s
    have sp := Code.split (fun x => decide (x∈u)) L
    have inU := fewer (List.Nodup.sublist List.filter_sublist nd)
      (fun x (z : x∈L.filter (fun x => decide (x∈u))) => of_decide_eq_true (List.mem_filter.mp z).2)
    have eq : (L.filter (fun x => !decide (x∈u))).length=(L.filter (fun x => decide (x∉u))).length := by
      congr 1;apply List.filter_congr;intro x _;simp
    have une : u≠[] := by
      intro e;subst e
      have z : (L.filter (fun x => decide (x∉([] : List I)))).length=L.length := by simp
      have := Nat.div_lt_self (List.length_pos_iff.mpr ne) (show 1<t+1 by omega)
      omega
    exact Nat.le_trans (mono n h (by omega)) ((good u m).2.2 une)
  intro d
  have bl := Nat.mul_div_le L.length (t+1)
  refine ⟨blocks (L.length/(t+1)) t L,Nat.le_of_eq (blocksLength _ _ _),?_,?_⟩
  · intro u m
    obtain ⟨a,b,c⟩ := blocksShape _ t L nd bl u m
    exact ⟨a,b,fun _ => Nat.le_trans (mono n h c) d⟩
  rintro T ⟨sub,len⟩
  obtain ⟨u,m,c⟩ := blocksCover _ t L nd bl T sub len
  exact ⟨u,m,fun j jt _ => c j jt⟩


-- The same code as installed controllers on the physical tail machine.
-- Reports are Unit, so a controller cannot learn anything after the stop.
theorem machine (F : List I → Prop) (n h k D : Nat) :
    relay L F n h k D ↔ ∃ C : List (Controller Unit (Option I)),C.length≤k ∧
      ∀ T,F T → ∃ p,p∈C ∧ (rig L).run p ⟨hot T n,D,h⟩ D := by
  constructor
  · rintro ⟨C,len,fit,srv⟩
    refine ⟨C.map schedule,by rw [List.length_map];exact len,?_⟩
    intro T f
    obtain ⟨p,pm,s⟩ := srv T f
    refine ⟨schedule p,List.mem_map.mpr ⟨p,pm,rfl⟩,(executes L _ _ _ _).mpr ?_⟩
    obtain ⟨v,e⟩ := emit p D (fit p pm)
    obtain ⟨x,y,r,c,w⟩ := s
    exact ⟨x,y++v,by rw [e,r,List.append_assoc],c,w⟩
  rintro ⟨C,len,srv⟩
  refine ⟨C.map (fun p => tape p D),by rw [List.length_map];exact len,?_,?_⟩
  · intro p m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    exact Nat.le_of_eq (Queue.length q D)
  intro T f
  obtain ⟨p,pm,r⟩ := srv T f
  exact ⟨tape p D,List.mem_map.mpr ⟨p,pm,rfl⟩,(executes L _ _ _ _).mp r⟩

-- The parent codebook is exactly the one-live-lane slice.
theorem single (ne : L≠[]) (n h k D : Nat) :
    relay L (upto L 1) n h k D ↔ Code.relay L n h k D := by
  constructor
  · rintro ⟨C,len,fit,srv⟩
    refine ⟨C,len,fit,fun i a => ?_⟩
    obtain ⟨p,pm,s⟩ := srv [i] ⟨by simpa using a,by simp⟩
    exact ⟨p,pm,lane s (by simp) a⟩
  rintro ⟨C,len,fit,srv⟩
  refine ⟨C,len,fit,?_⟩
  rintro T ⟨sub,tl⟩
  match T,tl with
  | [],_ =>
    obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨p,pm,_⟩ := srv x xm
    refine ⟨p,pm,[],p,rfl,Nat.zero_le _,fun i _ => ?_⟩
    simp [hot]
  | [i],_ =>
    obtain ⟨p,pm,u⟩ := srv i (sub i (by simp))
    refine ⟨p,pm,less ((trueDemand (sub i (by simp)) p n h).mp u) ?_⟩
    intro j _;unfold hot target;by_cases e : j=i <;> simp [e]
  | _::_::_,l => simp at l

-- Two live lanes reduce to pair coverage.
omit [DecidableEq I] in
theorem pairs (ne : L≠[]) {U : List (List I)}
    (c : ∀ a,a∈L → ∀ b,b∈L → ∃ u,u∈U ∧ a∈u ∧ b∈u) :
    ∀ T,upto L 2 T → ∃ u,u∈U ∧ ∀ j,j∈T → j∈L → j∈u := by
  rintro T ⟨sub,len⟩
  match T,len with
  | [],_ =>
    obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨u,m,_⟩ := c x xm x xm
    exact ⟨u,m,by simp⟩
  | [a],_ =>
    obtain ⟨u,m,y,_⟩ := c a (sub a (by simp)) a (sub a (by simp))
    exact ⟨u,m,fun j z _ => by simp at z;subst z;exact y⟩
  | [a,b],_ =>
    obtain ⟨u,m,y,z⟩ := c a (sub a (by simp)) b (sub b (by simp))
    refine ⟨u,m,fun j w _ => ?_⟩
    simp at w;rcases w with rfl|rfl
    · exact y
    exact z
  | _::_::_::_,l => simp at l

-- The parent package's instance: 8 lanes, 3 residual units, harm credit 1.
def eight : List Nat := [0,1,2,3,4,5,6,7]
def fourGroups : List (List Nat) := [[3,4,5,6,7],[2,4,5,6,7],[0,1,2,3,7],[0,1,4,5,6]]
def sixGroups : List (List Nat) := [[0,1,2,3],[0,1,4,5],[0,1,6,7],[2,3,4,5],[2,3,6,7],[4,5,6,7]]

theorem eightOne :
    (∀ D,relay eight (upto eight 1) 3 1 1 D ↔ 17≤D) ∧
    (∀ D,relay eight (upto eight 1) 3 1 2 D ↔ 9≤D) := by
  refine ⟨fun D => ?_,fun D => ?_⟩
  · rw [whole (by decide) (by decide) (by decide : 0<1) (by decide : 1≤1)];rfl
  rw [next (by decide) (by decide) (by decide : 0<1)];rfl

theorem eightTwo :
    (∀ D,relay eight (upto eight 2) 3 1 1 D ↔ 17≤D) ∧
    (∀ D,relay eight (upto eight 2) 3 1 2 D ↔ 17≤D) ∧
    (∀ D,relay eight (upto eight 2) 3 1 3 D ↔ 13≤D) ∧
    relay eight (upto eight 2) 3 1 4 11 ∧
    relay eight (upto eight 2) 3 1 6 9 := by
  refine ⟨fun D => ?_,fun D => ?_,fun D => ?_,?_,?_⟩
  · rw [whole (by decide) (by decide) (by decide : 0<1) (by decide : 1≤2)];rfl
  · rw [whole (by decide) (by decide) (by decide : 0<2) (by decide : 2≤2)];rfl
  · rw [next (by decide) (by decide) (by decide : 0<2)];rfl
  · apply (reduce (by decide) _ _ _ _ _).mpr
    refine ⟨fourGroups,by decide,?_,pairs (by decide) (by decide)⟩
    intro u m
    have k : ∀ u,u∈fourGroups → u.Nodup ∧ (∀ j,j∈u → j∈eight) ∧ duration u.length 3 1≤11 := by decide
    exact ⟨(k u m).1,(k u m).2.1,fun _ => (k u m).2.2⟩
  apply (reduce (by decide) _ _ _ _ _).mpr
  refine ⟨sixGroups,by decide,?_,pairs (by decide) (by decide)⟩
  intro u m
  have k : ∀ u,u∈sixGroups → u.Nodup ∧ (∀ j,j∈u → j∈eight) ∧ duration u.length 3 1≤9 := by decide
  exact ⟨(k u m).1,(k u m).2.1,fun _ => (k u m).2.2⟩
end Drain.Cover
