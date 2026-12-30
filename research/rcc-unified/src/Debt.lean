import Revelation
namespace Reveal.Tree
variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem nonincrease (t : Tree I) {f n : I → Nat} (a : ∀ i,f i≤n i) :
    t.debt f≤t.debt n := by
  induction t with
  | tip i => exact a i
  | fork _ _ x y => exact Nat.add_le_add x y
  | tick _ k => exact Nat.sub_le_sub_right k 1

theorem lessDebt (t : Tree I) (n : I → Nat) (i) : t.debt (give i n)≤t.debt n :=
  nonincrease _ (by intro j;unfold give;split <;> omega)

theorem loss (t : Tree I) (n : I → Nat) (i) :
    t.debt n≤t.debt (give i n)+t.occ i := by
  induction t with
  | tip j => rw [debt,debt,occ];unfold give;split <;> omega
  | fork _ _ x y => rw [debt,debt,occ];omega
  | tick _ k => rw [debt,debt,occ];omega

theorem settle (t : Tree I) (n) (h : 0<t.debt n) :
    ∃ i,t.debt (give i n)<t.debt n := by
  induction t with
  | tip i => exact ⟨i,by rw [debt] at h; simp only [debt,give,if_pos];omega⟩
  | tick a ih =>
    rw [debt] at h
    obtain ⟨i,k⟩ := ih (by omega)
    exact ⟨i,by rw [debt,debt];omega⟩
  | fork a b x y =>
    rw [debt] at h
    by_cases e : 0<a.debt n
    · obtain ⟨i,k⟩ := x e
      exact ⟨i,by rw [debt,debt];have := lessDebt b n i;omega⟩
    obtain ⟨i,k⟩ := y (by omega)
    exact ⟨i,by rw [debt,debt];have := lessDebt a n i;omega⟩

-- The sufficient direction remains true for repeated tips.
theorem debtFree (t : Tree I) (n) (e : t.debt n=0) : t.wins n 0 := by
  induction t generalizing n with
  | tip _ => exact e
  | fork _ _ x y =>
    rw [debt] at e
    exact ⟨x _ (by omega),y _ (by omega)⟩
  | tick a ih =>
    rw [debt] at e
    rw [wins]
    by_cases z : 0<a.debt n
    · obtain ⟨i,u⟩ := settle a n z
      exact .inl ⟨i,ih _ (by omega)⟩
    have any (s : Tree I) : Nonempty I := by
      clear ih e z a
      induction s with
      | tip i => exact ⟨i⟩
      | tick _ y => exact y
      | fork _ _ x _ => exact x
    obtain ⟨i⟩ := any a
    exact .inl ⟨i,ih _ (by have := lessDebt a n i;omega)⟩

theorem exactSolo {t : Tree I} (e : simple t) (n) :
    t.wins n 0 ↔ t.debt n=0 := by
  refine ⟨?_,debtFree _ _⟩
  intro h
  induction t generalizing n with
  | tip _ => exact h
  | fork a b x y =>
    rw [wins] at h;rw [debt]
    have left : simple a := by intro i;have := e i;rw [occ] at this;omega
    have right : simple b := by intro i;have := e i;rw [occ] at this;omega
    rw [x left n h.1,y right n h.2]
  | tick a ih =>
    rw [wins] at h
    obtain ⟨i,u⟩ := h.resolve_right (fun z => Nat.lt_irrefl _ z.1)
    have b := ih e _ u
    have k := loss a n i
    have y : a.occ i≤1 := e i
    rw [debt];omega

omit [DecidableEq I] in
theorem zero (t : Tree I) : t.debt (fun _ => 0)=0 := by
  induction t <;> simp_all [debt]

theorem optimum {t : Tree I} (e : simple t) (B H : Nat) :
    t.wins (fun _ => B) H ↔
      B≤t.room ∧ (t.drop (min B H)).debt (fun _ => B-H)=0 := by
  have z : simple (t.drop (min B H)) := fun i => by rw [dropOcc];exact e i
  have temp : trim (min B H) (fun _ : I => B)=(fun _ => B-H) := by
    funext i;simp only [trim];omega
  constructor
  · intro w
    have k := duration t _ B H (fun _ => Nat.le_refl _) w
    refine ⟨k,?_⟩
    by_cases u : B≤H
    · rw [show B-H=0 by omega];exact zero _
    have a : min B H=H := by omega
    rw [←temp,←exactSolo z,←normalize _ _ _ (by omega),a]
    exact w
  rintro ⟨k,w⟩
  rw [←temp] at w
  apply t.more _ (min B H) H (Nat.min_le_right _ _)
  exact (normalize _ _ _ (by omega)).mpr (debtFree _ _ w)

-- Repeated identity can cause double counting in the lower bound.
theorem repeated :
    let t : Tree Bool := tick (fork (tip false) (tip false))
    t.wins (fun _ => 1) 0 ∧ t.debt (fun _ => 1)=1 ∧ ¬simple t := by
  exact ⟨.inl ⟨false,rfl,rfl⟩,rfl,fun h => (by decide : ¬2≤1) (h false)⟩
end Reveal.Tree
