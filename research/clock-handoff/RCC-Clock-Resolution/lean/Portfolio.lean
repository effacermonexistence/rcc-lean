import Trade

namespace Window.Portfolio
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K : Type} (f : Nat → K) (u h : Nat)

-- Each test may use its own arbitrary deterministic apparatus.
-- After a pass the remaining targets are those admitting some safe policy.
def can : List Nat → Pool → Prop
  | [],P => ∀ t j,P t j → False
  | k::ks,P =>
    ∃ (W A O : Type) (M : Device K W A O) (s : W) (p : Controller O A),
      M.unique ∧ M.Safe (eye f) p s u h ∧ short M (eye f) (k+1) p s u h ∧
      can ks (fun t j => P t j ∧ ∃ a,M.Safe (eye f) a s t j)

theorem fullProbe (L : List Nat) (pos : 0<u) :
    ∃ s : Site,(device f).Safe (eye f) idController s u h ∧
     short (device f) (eye f) (L.length+1) idController s u h ∧
     ∀ t j,(∃ p,(device f).Safe (eye f) p s t j) → u≤t ∧ h≤j ∧ indist f u t L := by
  obtain ⟨d,l,w⟩ := arrange L
  obtain ⟨x,b⟩ := legacy f d (ref u h) u h ⟨rfl,rfl⟩ idController
  refine ⟨_,x,Report.relax _ _ b (Nat.succ_le_succ l),?_⟩
  rintro t j ⟨p,q⟩
  have z : ¬zero (ref u h) := by rintro ⟨_,e,_⟩;omega
  obtain ⟨i,y,v,c,g,h₀,a₀,a₁,a₂,a₃,s⟩ := recover _ _ _ _ _ _ q z
  have r : u≤t := g.1 ▸ a₁
  have k : h≤j := h₀.2 ▸ a₃
  refine ⟨r,k,(singlePool f r k pos L).mp ?_⟩
  refine ⟨_,_,_,_,g,h₀,a₀,a₁,a₂,a₃,?_⟩
  intro m n
  exact s _ ((List.mem_cons.mp n).elim (fun e => e.symm ▸ hitsZero d) (w m))

def covers (P : Pool) (r : Nat) :=
  ∃ L : List Nat,L.length≤r ∧ ∀ t j,P t j → ¬(u≤t ∧ h≤j ∧ indist f u t L)

theorem merge (t : Nat) (a b : List Nat) :
    indist f u t (a++b) ↔ indist f u t a ∧ indist f u t b := by
  unfold indist
  simp only [List.mem_cons,List.mem_append]
  constructor
  · intro h
    exact ⟨fun i x => h i (x.imp_right Or.inl),fun i x => h i (x.imp_right Or.inr)⟩
  rintro ⟨x,y⟩ i (z|z|z)
  · exact x i (.inl z)
  · exact x i (.inr z)
  exact y i (.inr z)

theorem exactSum (pos : 0<u) (P : Pool)
    (k : Nat) (ks : List Nat) :
    can f u h (k::ks) P ↔ covers f u h P (k+ks.sum) := by
  induction ks generalizing P k with
  | nil =>
    rw [can,List.sum_nil,Nat.add_zero]
    constructor
    · rintro ⟨W,A,O,M,s,p,a,b,c,d⟩
      obtain ⟨L,r,v⟩ := transcript f M a k p s u h b c
      rw [can] at d
      exact ⟨L,r,fun t j y z => d _ _ ⟨y,_,v t j z.1 z.2.1 z.2.2⟩⟩
    rintro ⟨L,r,v⟩
    obtain ⟨s,b,c,d⟩ := fullProbe f u h L pos
    refine ⟨_,_,_,_,s,_,deterministic f,b,Report.relax f _ c (Nat.succ_le_succ r),?_⟩
    rw [can]
    exact fun t j y => v t j y.1 (d _ _ y.2)
  | cons m ms ih =>
    rw [can,List.sum_cons]
    constructor
    · rintro ⟨W,A,O,M,s,p,a,b,c,d⟩
      obtain ⟨L,r,v⟩ := transcript f M a k p s u h b c
      obtain ⟨B,r',v'⟩ := (ih _ m).mp d
      refine ⟨L++B,by rw [List.length_append];omega,?_⟩
      intro t j y z
      obtain ⟨x,w⟩ := (merge f u _ _ _).mp z.2.2
      exact v' t j ⟨y,_,v t j z.1 z.2.1 x⟩ ⟨z.1,z.2.1,w⟩
    rintro ⟨L,r,v⟩
    obtain ⟨s,b,c,d⟩ := fullProbe f u h (L.take k) pos
    refine ⟨_,_,_,_,s,_,deterministic f,b,Report.relax f _ c
       (Nat.succ_le_succ (by rw [List.length_take];exact Nat.min_le_left _ _)),(ih _ m).mpr ?_⟩
    refine ⟨L.drop k,by rw [List.length_drop];omega,?_⟩
    intro t j y z
    apply v t j y.1
    refine ⟨z.1,z.2.1,?_⟩
    have w := (merge f u t (L.take k) (L.drop k)).mpr
      ⟨(d _ _ y.2).2.2,z.2.2⟩
    rwa [List.take_append_drop] at w

theorem coalesce (pos : 0<u) (P : Pool)
    (k : Nat) (ks : List Nat) :
    can f u h (k::ks) P ↔ can f u h [k+ks.sum] P := by
  rw [exactSum f u h pos P,exactSum f u h pos P,List.sum_nil,Nat.add_zero]
end Window.Portfolio
