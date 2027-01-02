import Critical
namespace Panel
open Arrow Arrow.Trains Arrow.Higher ReadGame
open scoped Classical
variable {I W Y : Type} [DecidableEq Y]
variable {n b h m : Nat}

theorem forkSize (C : System W I Y) (f : fork C) (s : List I) (ok : enough C s b h) :
    2*(2*b+h+1)≤s.length := by
  obtain ⟨x,y,z,a,d,g⟩ := f
  have bound (u : List I) : dist C x y u + dist C x z u ≤ u.length := by
    induction u with
    | nil => simp [dist]
    | cons i t ih =>
      rw [dist,dist,List.length_cons]
      unfold miss
      rcases g i with e|e <;> simp only [e, ↓reduceIte] <;> split <;> omega
  have := bound s
  have := ok x y a
  have := ok x z d
  omega

-- A block needs no special base geometry if its displacement is 1.
def line : (d : Nat) → 2*d≤n → List (Fin n)
  | 0,_ => []
  | j+1,w => ⟨2*j,by omega⟩ :: ⟨2*j+1,by omega⟩ :: line j (by omega)

theorem insideLine {d : Nat} (w : 2*d≤n) (i : Fin n) (a : i ∈ line d w) : i.val<2*d := by
  induction d with
  | zero => simp [line] at a
  | succ j ih =>
    rw [line,List.mem_cons,List.mem_cons] at a
    rcases a with rfl|rfl|e
    · simp <;> omega
    · simp <;> omega
    have := ih _ e
    omega

theorem plain {d : Nat} (w : 2*d≤n) :
    (line d w).Nodup ∧ (line d w).length=2*d := by
  induction d with
  | zero => simp [line]
  | succ j ih =>
    have r : 2*j≤n := by omega
    obtain ⟨nd,l⟩ := ih r
    rw [line,List.nodup_cons,List.nodup_cons,List.mem_cons,List.length_cons,List.length_cons,l]
    refine ⟨⟨?_,?_,nd⟩,by omega⟩
    · rintro (u|u)
      · have e := congrArg Fin.val u
        simp only at e;omega
      have := insideLine r _ u
      simp only at this;omega
    intro e
    have := insideLine r _ e
    simp only at this;omega

theorem nearPair (g : 3≤n) (x y : World n) (ne : (channel n).value x≠(channel n).value y)
    (i j : Fin n) (a : j.val=i.val+1) :
    (channel n).read i x≠(channel n).read i y ∨
    (channel n).read j x≠(channel n).read j y := by
  let S := fun t => t=i.val ∨ t=j.val
  have valid : ∀ t, S t → t<n := by
    rintro _ (rfl|rfl) <;> exact Fin.isLt _
  have good : solves n S := by
    apply (coalitionIff g valid ⟨_,Or.inl rfl⟩).mpr
    rintro ⟨p,h,_,q⟩
    have d := q i.val j.val (.inl rfl) (.inr rfl)
    rw [a,Nat.add_sub_cancel_left,Nat.mul_one] at d
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  by_cases l : (channel n).read i x=(channel n).read i y
  · right
    intro r
    have e : view n S x.2.val x.1=view n S y.2.val y.1 := by
      funext j'
      rcases j' with ⟨a',rfl|rfl⟩
      · exact l
      exact r
    obtain ⟨f,k⟩ := good
    exact ne ((k _ _ x.2.property).symm.trans ((congrArg f e).trans (k _ _ y.2.property)))
  exact .inl l

theorem lineGap (g : 3≤n) {d : Nat} (w : 2*d≤n)
    (x y : World n) (ne : (channel n).value x≠(channel n).value y) :
    d≤dist (channel n) x y (line d w) := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have e := nearPair g x y ne ⟨2*j,by omega⟩ ⟨2*j+1,by omega⟩ rfl
    have := ih (by omega)
    rw [line,dist,dist]
    rcases e with f|f <;> rw [miss,miss] <;> simp only [if_neg f] <;> omega

theorem finCap (s : List (Fin n)) (nd : s.Nodup) : s.length≤n := by
  have fit (a t : List (Fin n)) (h : a.Nodup) (p : ∀ i ∈ a, i ∈ t) : a.length≤t.length := by
    induction a generalizing t with
    | nil => exact Nat.zero_le _
    | cons i a ih =>
      rw [List.nodup_cons] at h
      have e := p i (by simp)
      have l := ih (t.erase i) h.2 (by
        intro j b
        have ne : j≠i := by rintro rfl;exact h.1 b
        exact (List.mem_erase_of_ne ne).mpr (p j (by simp [b])))
      rw [List.length_erase_of_mem e] at l
      have := List.length_pos_of_mem e
      rw [List.length_cons];omega
  have u := fit s (block (fun i : Fin n => i)) nd
    (fun i _ => (member ..).mpr ⟨i,rfl⟩)
  rwa [size] at u

-- Joint budget frontier for freely placed distinct sensors.
theorem economic (g : 3≤n) (four : 4∣n) (b h m installed : Nat) :
    (∃ s : List (Fin n), s.Nodup ∧ s.length≤installed ∧ can (channel n) s b h m) ↔
      2*(2*b+h+1)≤min installed n ∧ 3*b+2+h≤m := by
  constructor
  · rintro ⟨s,u,l,w⟩
    obtain ⟨d,r⟩ := (frontier g four s b h m).mp w
    have e := forkSize _ (ringFork g four) _ d
    have j := finCap s u
    exact ⟨by omega,r⟩
  rintro ⟨a,c⟩
  have l : 2*(2*b+h+1)≤n := by omega
  obtain ⟨u,y⟩ := plain l
  exact ⟨_,u,by omega,(frontier g four _ b h m).mpr ⟨fun x z k => lineGap g l x z k,c⟩⟩
end Panel
