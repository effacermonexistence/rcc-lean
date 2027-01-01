import Lift
namespace IS
open IW
variable {r b : Nat}

-- Binary: one shared tag, plus a separate b-spoke star per question.
abbrev Star (r b : Nat) := Option (Fin r × Fin b)
def yes (q : Fin r) : Star r b → Bool
  | none => true
  | some (i,_) => decide (q=i)

def two (hr : 0<r) (b : Nat) : Tile r b (Star r b) Bool where
  veto x := x.map Prod.snd
  read x q := yes q x
  fatal q := by
    refine ⟨true,?_⟩
    intro a
    cases a with
    | none => exact ⟨none,rfl,rfl⟩
    | some j => exact ⟨some (q,j),by simp [yes],rfl⟩
  delete t := by
    cases t with
    | none =>
      refine ⟨⟨0,hr⟩,fun _ => none,?_⟩
      intro u ne
      cases u <;> simp_all
    | some x =>
      obtain ⟨q,j⟩ := x
      refine ⟨q,fun z => if z then some j else none,?_⟩
      rintro (_|⟨i,k⟩) ne
      · simp [yes]
      by_cases same : q=i
      · subst i
        have neq : j≠k := fun e => ne (by rw [e])
        simp [yes,neq]
      simp [yes,same]
  flag := id
  bit := id
  decodes _ := rfl

-- With a third symbol the hard cohorts can be disjoint. On a
-- mismatch, the additional signal only says whether the veto is none.
abbrev Group (r b : Nat) := Fin r × Command b
def three (r : Nat) (hb : 0<b) : Tile r b (Group r b) (Option Bool) where
  veto := Prod.snd
  read x q := if q=x.1 then none else some x.2.isNone
  fatal q := ⟨none,fun a => ⟨(q,a),by simp,rfl⟩⟩
  delete t := by
    obtain ⟨q,j⟩ := t
    refine ⟨q,fun z => Option.elim z j (Tile.pick hb),?_⟩
    rintro ⟨i,k⟩ ne
    by_cases same : q=i
    · subst i
      have diff : j≠k := fun e => ne (by rw [e])
      simpa using diff
    cases k <;> simp [same,Tile.pick]
  flag v := some v
  bit z := z.getD false
  decodes _ := rfl

def size2 (b r d : Nat) := (b*r+1)*r^d
def size3 (b r d : Nat) := (b+1)*r^(d+1)
def starAt (hr : 0<r) (i : Fin (b*r+1)) : Star r b :=
  Fin.cases none (fun j => some (headQ hr j,tailQ hr j)) i

theorem starCount (hr : 0<r) (b : Nat) :
    (∀ i j : Fin (b*r+1), starAt hr i=starAt hr j → i=j) ∧
      ∀ x : Star r b, ∃ i, starAt hr i=x := by
  constructor
  · intro i j
    induction i using Fin.cases with
    | zero => induction j using Fin.cases <;> simp [starAt]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [starAt]
      | succ j =>
        intro eq
        simp only [starAt,Fin.cases_succ,Option.some.injEq,Prod.mk.injEq] at eq
        exact congrArg Fin.succ ((rebuild hr i).symm.trans (by rw [eq.1,eq.2,rebuild]))
  rintro (_|⟨q,j⟩)
  · exact ⟨0,rfl⟩
  exact ⟨(slot q j).succ,by simp [starAt,(slotParts hr q j).1,(slotParts hr q j).2]⟩

def groupAt (hr : 0<r) (i : Fin ((b+1)*r)) : Group r b :=
  (headQ hr i,TwoReply.tag (tailQ hr i))

theorem groupCount (hr : 0<r) (b : Nat) :
    (∀ i j : Fin ((b+1)*r), groupAt hr i=groupAt hr j → i=j) ∧
      ∀ x : Group r b, ∃ i, groupAt hr i=x := by
  constructor
  · intro i j eq
    simp only [groupAt,Prod.mk.injEq] at eq
    have k := (TwoReply.tagBij b).1 _ _ eq.2
    exact (rebuild hr i).symm.trans (by rw [eq.1,k,rebuild])
  rintro ⟨q,k⟩
  obtain ⟨j,e⟩ := (TwoReply.tagBij b).2 k
  exact ⟨slot q j,by simp only [groupAt,(slotParts hr q j).1,(slotParts hr q j).2,e]⟩

def minimum {W Q O A : Type} (g : Lab W Q O A) (d h : Nat) :=
  small g d h ∧ ∀ n, small g d n → h≤n

theorem sharpTwo (hr : 0<r) (hb : 0<b) (d : Nat) :
    minimum (two hr b).sys (d+1) (size2 b r d) := by
  refine ⟨binaryBound hr (two hr b).fixed (two hr b).cap d,?_⟩
  intro n bad
  exact (two hr b).force hr hb d (starAt hr) (starCount hr b).1 (starCount hr b).2 bad

theorem sharpThree (hr : 0<r) (hb : 0<b) (d : Nat) :
    minimum (three r hb).sys (d+1) (size3 b r d) := by
  refine ⟨broad hr (three r hb).cap (d+1),?_⟩
  intro n bad
  unfold size3
  rw [Nat.pow_succ,Nat.mul_comm (r^d),←Nat.mul_assoc]
  exact (three r hb).force hr hb d (groupAt hr) (groupCount hr b).1 (groupCount hr b).2 bad

theorem gap (b r d : Nat) :
    size3 b r d + r^d = size2 b r d + r^(d+1) := by
  unfold size3 size2
  rw [Nat.pow_succ,Nat.mul_comm (r^d),←Nat.mul_assoc,Nat.succ_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem inherited (r d : Nat) :
    size2 1 r d = (r+1)*r^d ∧ size3 1 r d = 2*r^(d+1) := by
  simp [size2,size3]
end IS
