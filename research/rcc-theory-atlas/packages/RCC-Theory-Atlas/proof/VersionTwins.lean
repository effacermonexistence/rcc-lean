import VersionRead
namespace VersionTwins
open ReadCut SampleClock Meter Calibrated VersionRead

theorem sameWord (i j : Mode) (n : Nat) (h : n<depth i j) :
    ∃ w, timed i.c n true w ∧ timed j.c n false w ∧
         (mixes i j=false → some true ∉ w) := by
  let c := cross i j
  let w := clash c n
  have x : timed c n true w := attainable _ _ h true
  have y : timed c n false w := attainable _ _ h false
  have mx : w.count (some true) ≤ mask i j := by
    obtain ⟨p,q,_,_,k⟩ := y.2.2
    have l := congrArg (List.count (some true)) (List.take_append_drop (p+q) w)
    rw [List.count_append] at l
    rw [←l]
    exact k
  have e : w.count none ≤ min i.c.e j.c.e := x.2.1
  refine ⟨w,⟨x.1,by omega,x.2.2⟩,⟨x.1,by omega,0,0,Nat.zero_le _,Nat.zero_le _,?_⟩,?_⟩
  · simp [errors]
    unfold mask at mx
    split at mx <;> omega
  intro no
  simp [mask,no] at mx
  exact List.count_eq_zero.mp mx

def band (i : Mode) (r y : Nat) (v : Bool) :=
  ∃ b, b≤r+i.drift ∧ r≤b+i.drift ∧ y=level i.gain v+b

theorem constantSeries (i : Mode) (r y : Nat) (v : Bool) (k : band i r y v) (n : Nat) :
    data i v r (List.replicate n (some y)) := by
  refine ⟨List.replicate n (some v),?_,?_⟩
  · rw [List.length_replicate];exact constantWord _ _ _
  obtain ⟨b,h,g,rfl⟩ := k
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact .report v b h g ih

theorem commonReading (i j : Mode) (n : Nat) (bad : ¬gap i j) :
    ∃ r s, s.length=n ∧ data i true r s ∧ data j false r s := by
  let r := i.drift+j.drift
  let y := max r (r+i.gain-i.drift)
  unfold gap at bad
  have a : band i r y true := by
    refine ⟨y-i.gain,?_,?_,?_⟩ <;> simp only [y,r,level,if_true] <;> omega
  have b : band j r y false := by
    refine ⟨y,?_,?_,by simp [level]⟩ <;> unfold y r <;> omega
  exact ⟨r,List.replicate n (some y),List.length_replicate,
    constantSeries _ _ _ _ a n,constantSeries _ _ _ _ b n⟩

def pack (r y : Nat) (u : Option Bool) : Option Nat := u.map (fun v => if v then y else r)
theorem codeSeries (i : Mode) (r y : Nat) (w : Word)
    (a : some true ∈ w → band i r y true) :
    Series i.gain i.drift r w (w.map (pack r y)) := by
  induction w with
  | nil => exact .start
  | cons x xs ih =>
    have rest := ih (fun h => a (List.mem_cons_of_mem _ h))
    cases x with
    | none => exact .miss rest
    | some v =>
      cases v with
      | false =>
        simpa [level,pack] using Series.report false r (Nat.le_add_right ..) (Nat.le_add_right ..) rest
      | true =>
        obtain ⟨b,p,q,e⟩ := a (by simp)
        subst y;exact .report true b p q rest

theorem short (i j : Mode) (n : Nat) (h : n<depth i j) :
    ∃ r s, s.length=n ∧ data i true r s ∧ data j false r s := by
  obtain ⟨w,a,b,never⟩ := sameWord i j n h
  let r := i.drift+j.drift
  let y := max (r+i.gain-i.drift) (r+j.gain-j.drift)
  have together (m : some true ∈ w) :
      band i r y true ∧ band j r y true := by
    have eq : mixes i j = true := by
      cases k : mixes i j
      · exact False.elim (never k m)
      rfl
    have both := of_decide_eq_true eq
    constructor
    · refine ⟨y-i.gain,?_,?_,?_⟩ <;> simp only [y,r,level,if_true] <;> omega
    refine ⟨y-j.gain,?_,?_,?_⟩ <;> simp only [y,r,level,if_true] <;> omega
  have l : (w.map (pack r y)).length=n := by rw [List.length_map,a.1]
  exact ⟨r,w.map (pack r y),l,
    ⟨w,by rw [l];exact a,codeSeries i r y w (fun m => (together m).1)⟩,
    ⟨w,by rw [l];exact b,codeSeries j r y w (fun m => (together m).2)⟩⟩

theorem exactOverlap (i j : Mode) (n : Nat) :
    (∃ r s, s.length=n ∧ data i true r s ∧ data j false r s) ↔
      ¬gap i j ∨ n<depth i j := by
  constructor
  · rintro ⟨r,s,rfl,a,b⟩
    by_cases g : gap i j
    · exact Or.inr (clashBound (xs:=[i]) (by simp) g (posOK _ _ _ a) (negOK _ _ _ _ b))
    exact Or.inl g
  rintro (h|h)
  · exact commonReading _ _ _ h
  exact short _ _ _ h
end VersionTwins
