import Probe
namespace Window
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K : Type} (f : Nat → K)

theorem atLast {C t h m b L} (a : pay f C (f t) m b) (w : ¬zero C)
    (x : m≤t) (y : b≤h) (e : ∀ i,i∈L → i<m → i=0) : Valid f C t h L := by
  obtain ⟨g,j,u⟩ := a.1.1
  obtain ⟨v,l,z⟩ := a.2.1
  refine ⟨m,g,v,b,j,l,pos f a w,x,a.1.2 v ⟨_,l,z⟩,y,?_⟩
  intro i k h
  rw [e i k h];exact ⟨u,z⟩

theorem recover (L) (C : Pool) (t h) (p : Controller Unit Unit)
    (ok : (device f).Safe (eye f) p (some (C,L)) t h)
    (a : ¬zero C) : Valid f C t h (times L) := by
  induction L generalizing C t h p with
  | nil =>
    cases ok with
    | rest z => exact False.elim (a z)
    | play _ live pay =>
      obtain ⟨o,y,d,c,⟨m,b,u,l⟩⟩ := live
      rw [response] at l;cases l
      obtain ⟨_,_,j,w⟩ := pay o none d c ⟨d,c,u,rfl⟩
      exact atLast f u a j w (by simp [times])
  | cons d L ih =>
    cases ok with
    | rest z => exact False.elim (a z)
    | play _ live costs rest =>
      obtain ⟨o,y,n,c,⟨m,b,u,l⟩⟩ := live
      rw [response] at l
      by_cases small : d+1<m
      · rw [if_pos small] at l;cases l
        have r := rest o _ _ _ (show issued f C (f t) (d::L)
            (some (Meter.post (eye f) C (f t) (d+1) 0,L)) (d+1) 0
            from ⟨m,b,u,by rw [response,if_pos small]⟩)
        have p₁ : ¬zero (Meter.post (eye f) C (f t) (d+1) 0) := by
          rintro ⟨j,x,y⟩
          have v := u.1.2 _ ⟨_,x,y⟩;omega
        obtain ⟨i,g,v,k,⟨l,e⟩,⟨q,z⟩,a₁,a₂,a₃,a₄,j⟩ := ih _ _ _ _ r p₁
        refine ⟨i+(d+1),g,v+(d+1),k,l,q,by omega,by omega,by omega,a₄,?_⟩
        intro b u y
        rcases List.mem_cons.mp u with rfl|m'
        · exact ⟨e,z⟩
        obtain ⟨s,x,rfl⟩ := List.mem_map.mp m'
        have z₁ := j s x (by omega)
        change f (i-s)=f (t-(d+1)-s) ∧ f (v-s)=f (t-(d+1)-s) at z₁
        rw [show i+(d+1)-(d+1+s)=i-s by omega,show v+(d+1)-(d+1+s)=v-s by omega,
          ←Nat.sub_sub]
        exact z₁
      rw [if_neg small] at l;cases l
      obtain ⟨_,_,j,w⟩ := costs o none n c ⟨n,c,u,by rw [response,if_neg small]⟩
      apply atLast f u a j w
      intro i z b'
      rcases List.mem_cons.mp z with rfl|z'
      · rfl
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp z'
      omega

-- For a single proposed account, deterministic and adversarial test
-- devices have the same distinguishing power at each reference depth.
def idController : Controller Unit Unit := fun _ => ()
def det (C : Pool) (t h n : Nat) :=
  ∀ (W : Type) (M : Device K W Unit Unit) (s : W),M.unique →
    (∀ i j,C i j → M.Safe (eye f) idController s i j ∧
      short M (eye f) (n+1) idController s i j) →
    M.Safe (eye f) idController s t h

theorem restriction (C t h n) : inherits f C t h n → det f C t h n :=
  fun u W M s _ w => u W _ _ M _ s w

theorem necessity (C t h n) (u : det f C t h n) : Cover f C t h n := by
  by_cases a : zero C
  · exact .inl a
  right
  intro l b
  have increase {W : Type} {M : Device K W Unit Unit} {m r}
      (s : W) (i j) (h : short M (eye f) m idController s i j) (r₀ : m≤r) :
      short M (eye f) r idController s i j := by
    induction m generalizing r s i j with
    | zero =>
      cases r with
      | zero => exact h
      | succ _ => exact fun x => False.elim (x h)
    | succ m ih =>
      cases r with
      | zero => omega
      | succ r =>
        intro q o x d c e
        exact ih _ _ _ (h q o x d c e) (by omega)
  apply recover f l C t h idController _ a
  apply u _ _ _ (deterministic f)
  intro i j x
  obtain ⟨w,v⟩ := legacy f l C i j x idController
  exact ⟨w,increase _ _ _ v (by omega)⟩

theorem exact (C t h n) : inherits f C t h n ↔ Cover f C t h n :=
  ⟨fun h => necessity _ _ _ _ _ (restriction _ _ _ _ _ h),safe f⟩
theorem singleton (C t h n) : det f C t h n ↔ inherits f C t h n :=
  ⟨fun h => safe _ (necessity _ _ _ _ _ h),restriction _ _ _ _ _⟩
end Window
