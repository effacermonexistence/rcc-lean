import Gate
namespace Mixed
variable {W I T B E : Type}
def allowed (f : Nat) (r : T → Nat) (F : T × I → Prop) :=
  ∃ (P : List I) (Q : T → List I), P.length≤f ∧ (∀ t, (Q t).length≤r t) ∧
  ∀ t i, F (t,i) → i ∈ P ∨ i ∈ Q t

variable (good : W → Prop) (obs : W → E) (a : W → T × I → B)
    (f : Nat) (r : T → Nat)
def panel : Review.Model W (T × I) B E := ⟨good,obs,a,fun _ => allowed f r⟩

theorem split (xs : List I) (i : I) (j : Nat) (h : i∈xs) :
    i ∈ xs.take j ∨ i ∈ xs.drop j :=
  List.mem_append.mp (by rw [List.take_append_drop];exact h)

theorem cover (x y : W) :
    (panel good obs a f r).Clash x y ↔
    allowed (2*f) (fun t => 2*r t) (fun z => a x z≠a y z) := by
  constructor
  · rintro ⟨F,H,⟨p,q,hp,hq,c⟩,⟨u,v,hu,hv,d⟩,common⟩
    refine ⟨p++u,fun t => q t++v t,by rw [List.length_append];omega,?_,?_⟩
    · intro t;dsimp only;rw [List.length_append];have := hq t;have := hv t;omega
    · intro t i diff
      have either : F (t,i) ∨ H (t,i) := by
        by_cases l : F (t,i)
        · exact .inl l
        · exact .inr (Classical.byContradiction (fun h => diff (common _ l h)))
      rcases either with l|l
      · rcases c _ _ l with p'|q'
        · exact .inl (List.mem_append_left _ p')
        · exact .inr (List.mem_append_left _ q')
      · rcases d _ _ l with p'|q'
        · exact .inl (List.mem_append_right _ p')
        · exact .inr (List.mem_append_right _ q')
  · rintro ⟨p,q,h,k,m⟩
    let F := fun z : T × I => z.2∈p.take f ∨ z.2∈(q z.1).take (r z.1)
    let H := fun z : T × I => z.2∈p.drop f ∨ z.2∈(q z.1).drop (r z.1)
    refine ⟨F,H,⟨p.take f,fun t => (q t).take (r t),by rw [List.length_take];omega,
       fun t => by rw [List.length_take];omega,fun _ _ l => l⟩,
       ⟨p.drop f,fun t => (q t).drop (r t),by rw [List.length_drop];omega,?_,
         fun _ _ l => l⟩,?_⟩
    · intro t
      have hq : (q t).length ≤ 2*r t := k t;rw [List.length_drop];omega
    · rintro ⟨t,i⟩ l u
      apply Classical.byContradiction
      intro diff
      rcases m _ _ diff with hp|hq
      · exact (split p i f hp).elim (fun w => l (.inl w)) (fun w => u (.inl w))
      · exact (split (q t) i (r t) hq).elim (fun w => l (.inr w)) (fun w => u (.inr w))

theorem combined : (panel good obs a f r).Exact ↔
    ∀ x y, good x → ¬good y → obs x=obs y →
      ¬ allowed (2*f) (fun t => 2*r t) (fun z => a x z≠a y z) := by
  rw [Review.Model.criterion]
  simp only [cover];rfl
theorem threshold : (panel good obs a f r).Exact ↔
    ∀ x y, good x → ¬good y → obs x=obs y → ∀ p : List I, p.length≤2*f →
     ∃ t, ∀ q : List I, q.length≤2*r t →
       ∃ i, a x (t,i)≠a y (t,i) ∧ i∉p ∧ i∉q := by
  classical
  rw [combined]
  constructor
  · intro h x y g b e p k
    apply Classical.byContradiction
    intro bad
    have w (t : T) : ∃ q : List I, q.length≤2*r t ∧
       ∀ i, a x (t,i)≠a y (t,i) → i∈p ∨ i∈q := by
      apply Classical.byContradiction
      intro z;apply bad;refine ⟨t,?_⟩
      intro q l
      apply Classical.byContradiction
      intro u
      apply z;refine ⟨q,l,?_⟩
      intro i d
      by_cases m : i∈p
      · exact .inl m
      exact .inr (Classical.byContradiction (fun v => u ⟨i,d,m,v⟩))
    exact h _ _ g b e ⟨p,fun t => Classical.choose (w t),k,
      fun t => (Classical.choose_spec (w t)).1,fun t => (Classical.choose_spec (w t)).2⟩
  · rintro h x y g b e ⟨p,q,k,l,m⟩
    obtain ⟨t,u⟩ := h _ _ g b e p k
    obtain ⟨i,d,n,j⟩ := u (q t) (l t)
    exact (m _ _ d).elim n j
end Mixed
