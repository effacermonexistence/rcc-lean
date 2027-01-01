import SplitLab
namespace VersionRead
open ReadCut SampleClock Meter Calibrated

-- One public label can represent many versions. A version is fixed
-- during one passive read window. No version ID or wall time is read.
structure Mode where
  c : Budget
  gain : Nat
  drift : Nat
  slow : Nat
  extra : Nat
  deriving Repr
def tick (i : Mode) := i.slow+1
def charge (i : Mode) (v : Bool) (n : Nat) :=
  tick i*n + (if v then 0 else i.extra)
def data (i : Mode) (v : Bool) (r : Nat) (s : Raw) :=
  history i.c s.length i.gain i.drift r v s
def gap (i j : Mode) := i.drift+j.drift<i.gain
def mixes (i j : Mode) : Bool :=
  decide (i.gain ≤ j.gain+i.drift+j.drift ∧ j.gain ≤ i.gain+i.drift+j.drift)
def mask (i j : Mode) := if mixes i j then j.c.b else 0
def cross (i j : Mode) : Budget :=
  ⟨i.c.drain,i.c.lag,i.c.a,mask i j,min i.c.e j.c.e⟩
def depth (i j : Mode) := cost (cross i j)
def price (i j : Mode) := max (charge i true (depth i j)) (charge j false (depth i j))
def pass (i j : Mode) (T : Nat) : Bool :=
  decide (i.drift+j.drift < i.gain ∧ price i j ≤ T)

theorem diagonal (i : Mode) :
    depth i i=cost i.c ∧ price i i=tick i*cost i.c+i.extra := by
  have e : mixes i i=true := by unfold mixes;apply decide_eq_true;omega
  have k : depth i i=cost i.c := by simp [depth,cost,cross,mask,e,start]
  exact ⟨k,by simp [price,k,charge]⟩

theorem chargeMono (i : Mode) (v : Bool) (m n : Nat) (b : m≤n) :
    charge i v m ≤ charge i v n :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _

-- Count reports consistent with i's *positive* band, not just readings
-- above a threshold. This matters if two positive bands are disjoint.
def hit (i : Mode) (r y : Nat) : Bool :=
  decide (i.gain+r ≤ y+i.drift ∧ y ≤ i.gain+r+i.drift)
def marks (i : Mode) (r : Nat) (s : Raw) :=
  (s.map (fun y => y.map (hit i r))).count (some true)

theorem aligned {j : Mode} {r w s} (z : Series j.gain j.drift r w s) :
    w.length=s.length ∧ w.count none=s.count none := by
  induction z with
  | start => exact ⟨rfl,rfl⟩
  | miss _ ih => simp [List.count_cons,ih]
  | report _ _ _ _ _ ih => simp [List.count_cons,ih]

theorem positive {i : Mode} {r w s} (z : Series i.gain i.drift r w s) :
    w.count (some true) ≤ marks i r s := by
  unfold marks
  induction z with
  | start => exact Nat.le_refl _
  | miss _ ih => simpa [List.count_cons] using ih
  | report v k a b _ ih =>
    cases v
    · simp [List.count_cons,level];omega
    have h : hit i r (i.gain+k)=true := by unfold hit;apply decide_eq_true;omega
    simpa [level,List.count_cons,h] using ih

theorem negative (i : Mode) {j : Mode} {r w s} (z : Series j.gain j.drift r w s)
    (away : gap i j) :
    marks i r s ≤ (if mixes i j then w.count (some true) else 0) := by
  unfold marks
  unfold gap at away
  induction z with
  | start => simp
  | miss _ ih => simpa [List.count_cons] using ih
  | report v k a b _ ih =>
    cases v
    · have h : hit i r k=false := by unfold hit;apply decide_eq_false;omega
      simpa [List.count_cons,level,h] using ih
    by_cases m : mixes i j=true
    · simp [List.count_cons,m,level] at ih ⊢;split <;> omega
    have h : hit i r (j.gain+k)=false := by
      unfold hit
      apply decide_eq_false
      intro w
      apply m
      unfold mixes;apply decide_eq_true;omega
    simpa [List.count_cons,m,level,h] using ih

def pos (i : Mode) (r : Nat) (s : Raw) : Bool :=
  decide (s.count none ≤ i.c.e ∧
          s.length ≤ start i.c + i.c.a + marks i r s + s.count none)
def neg (xs : List Mode) (j : Mode) (r : Nat) (s : Raw) : Bool :=
  decide (s.count none ≤ j.c.e) &&
  xs.all (fun i => decide (i.gain ≤ i.drift+j.drift ∨ marks i r s ≤ mask i j))

theorem posOK (i : Mode) (r : Nat) (s : Raw) (h : data i true r s) : pos i r s=true := by
  obtain ⟨w,t,z⟩ := h
  have u := (included _ _ _ _ t).2.2.1 rfl
  have y := partition (w.drop (start i.c))
  rw [List.length_drop] at y
  have a := fewer w (some true) 0 (start i.c) (Nat.zero_le _)
  have b := fewer w none 0 (start i.c) (Nat.zero_le _)
  rw [List.drop_zero] at a b
  have v := positive (i:=i) z
  have k := (aligned (j:=i) z).2
  have l := t.1
  have e := t.2.1
  unfold pos;apply decide_eq_true;omega

theorem negOK (xs : List Mode) (j : Mode) (r : Nat) (s : Raw) (h : data j false r s) :
    neg xs j r s=true := by
  obtain ⟨w,t,z⟩ := h
  refine Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
  · rw [←(aligned (j:=j) z).2];exact t.2.1
  intro i _
  apply decide_eq_true
  by_cases q : gap i j
  · right
    have m := negative i (j:=j) z q
    obtain ⟨p,q',_,_,v⟩ := t.2.2
    have l := congrArg (List.count (some true)) (List.take_append_drop (p+q') w)
    rw [List.count_append] at l
    have b : w.count (some true) ≤ j.c.b := l ▸ v
    unfold mask
    split at m <;> simp_all only [if_true,if_false] <;> omega
  left;exact Nat.le_of_not_gt q

theorem clashBound {i j : Mode} {xs : List Mode} {r : Nat} {s : Raw}
    (mem : i∈xs) (g : gap i j) (a : pos i r s=true) (b : neg xs j r s=true) :
    s.length < depth i j := by
  have u := of_decide_eq_true a
  have x := (Bool.and_eq_true ..).mp b
  have e := of_decide_eq_true x.1
  have t := (of_decide_eq_true (List.all_eq_true.mp x.2 i mem)).resolve_left (Nat.not_le_of_gt g)
  change s.length < start i.c + i.c.a + mask i j + min i.c.e j.c.e + 1
  omega
end VersionRead
