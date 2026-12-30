import DepthGap

/- Counts successful reference transactions, not elapsed clock units.
   One row is a possible pair (time remaining, harm remaining) at the
   same physical state under one old report. -/
namespace Window
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K W A O : Type} (f : Nat → K)

-- Entries are gaps minus one. Every experiment reads at offset zero.
def times : List Nat → List Nat
  | [] => [0]
  | d::l => 0::(times l).map (fun j => d+1+j)

def agrees (u v t j : Nat) := j<u → f (u-j)=f (t-j) ∧ f (v-j)=f (t-j)
def Valid (C : Pool) (t h : Nat) (L : List Nat) :=
  ∃ u a v b,C u a ∧ C v b ∧ 0<u ∧ u≤t ∧ u≤v ∧ b≤h ∧ ∀ j,j∈L → agrees f u v t j
def Cover (C : Pool) (t h n : Nat) :=
  zero C ∨ ∀ l : List Nat,l.length≤n → Valid f C t h (times l)

def inherits (C : Pool) (t h n : Nat) :=
  ∀ (W A O : Type) (M : Device K W A O) (p : Controller O A) (s : W),
    (∀ u b,C u b → M.Safe (eye f) p s u b ∧ short M (eye f) (n+1) p s u b) →
    M.Safe (eye f) p s t h

-- If both witnesses are stopped by the same debit there is no
-- outstanding obligation. Otherwise lift the suffix sampling pattern.
theorem shiftCover {C t h n d c}
    (a : Cover f C t h (n+1)) (live : ¬zero C)
    (l : legal (eye f) C (f t) d c) :
    Cover f (post (eye f) C (f t) d c) (t-d) (h-c) n := by
  by_cases stop : zero (post (eye f) C (f t) d c)
  · exact .inl stop
  right;intro xs b
  obtain ⟨u,i,v,j,x,y,m,s,r,w,z⟩ :=
    a.resolve_left live ((d-1)::xs) (by simp [b])
  obtain ⟨q,q'⟩ := z 0 (by simp [times]) m
  obtain ⟨u₀,u₁⟩ := l.2 u i x q
  obtain ⟨v₀,v₁⟩ := l.2 v j y q'
  have p : d<u := by
    apply Nat.lt_of_le_of_ne u₀
    intro e;apply stop;refine ⟨i-c,?_⟩
    unfold Meter.post;rw [Nat.zero_add,Nat.sub_add_cancel u₁,e];exact ⟨x,q⟩
  refine ⟨u-d,i-c,v-d,j-c,?_,?_,by omega,by omega,by omega,by omega,?_⟩
  · unfold Meter.post;rw [Nat.sub_add_cancel u₀,Nat.sub_add_cancel u₁];exact ⟨x,q⟩
  · unfold Meter.post;rw [Nat.sub_add_cancel v₀,Nat.sub_add_cancel v₁];exact ⟨y,q'⟩
  intro k g e
  have eq : d-1+1=d := by have := l.1;omega
  have inlist : d+k∈times ((d-1)::xs) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,g,by simp only [eq]⟩)
  rw [Nat.sub_sub,Nat.sub_sub,Nat.sub_sub]
  exact z _ inlist (by omega)

theorem safe {C t h n} (a : Cover f C t h n) : inherits f C t h n := by
  induction n using Nat.strongRecOn generalizing C t h with
  | ind n ih =>
    intro S B R M p s w
    rcases a with ⟨i,g⟩|a
    · have z := M.expired _ (w _ _ g).1
      exact .rest z.1 z.2
    obtain ⟨u,i,v,j,x,y,m,r,e,b,z⟩ := a [] (Nat.zero_le _)
    obtain ⟨q,q'⟩ := z 0 (by simp [times]) m
    by_cases stop : M.quiet s
    · exact .rest stop (M.off _ (w _ _ x).1 stop)
    have live : ¬zero C := by
      rintro ⟨_,k⟩;exact stop (M.expired _ (w _ _ k).1).1
    have get (l H) (k : C l H) (o : f l=f t) (a s' d c)
        (g : M.fire s (f t) (p []) a s' d c) :
        (M.allow s (f t) (p []) a s' ∧ 0<d ∧ d≤l ∧ c≤H) ∧
        M.Safe (eye f) (tail p a) s' (l-d) (H-c) ∧
        short M (eye f) n (tail p a) s' (l-d) (H-c) := by
      have eq : eye f l H=f t := o
      rw [←eq] at g ⊢
      obtain ⟨u₀,h₀⟩ := w l H k
      cases u₀ with
      | rest v => exact False.elim (stop v)
      | play _ _ k₀ y₀ => exact ⟨k₀ _ _ _ _ g,y₀ _ _ _ _ g,h₀ stop _ _ _ _ g⟩
    refine .play stop ?_ ?_ ?_
    · have eq : eye f t h=eye f u i := q.symm
      rw [eq]
      cases (w _ _ x).1 with
      | rest v => exact False.elim (stop v)
      | play _ l => exact l
    · intro o y' d c g
      obtain ⟨l,p₀,v₀,_⟩ := (get _ _ x q _ _ _ _ g).1
      exact ⟨l,p₀,Nat.le_trans v₀ r,Nat.le_trans (get _ _ y q' _ _ _ _ g).1.2.2.2 b⟩
    intro o s' d c g
    cases n with
    | zero =>
      obtain ⟨k,l⟩ := (get _ _ x q _ _ _ _ g).2
      exact .rest l (M.off _ k l)
    | succ n =>
      have lg : legal (eye f) C (f t) d c :=
        ⟨(get _ _ x q _ _ _ _ g).1.2.1,fun _ _ k o' =>
          (get _ _ k o' _ _ _ _ g).1.2.2⟩
      apply ih n (Nat.lt_succ_self _) (shiftCover f (.inr a) live lg)
      rintro u' h' ⟨k,l⟩
      simpa only [Nat.add_sub_cancel] using (get _ _ k l _ _ _ _ g).2
end Window
