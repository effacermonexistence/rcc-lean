import VersionTwins
namespace UniformWindow
open Meter VersionRead VersionTwins

-- At each prefix the decoder either waits (none), suppresses (some false)
-- or recommends sending (some true). Decisions are latched once outside
-- the reader. All legal finite prefixes are subject to soundness.
abbrev Reader := Nat → Raw → Option Bool
def Sound (xs : List Mode) (f : Reader) :=
  ∀ i, i∈xs → ∀ v r s, data i v r s → ∀ b, f r s=some b → b=(!v)
def Progress (xs : List Mode) (T : Nat) (f : Reader) :=
  ∀ i, i∈xs → ∀ v, ∃ n, charge i v n≤T ∧
    ∀ r s, s.length=n → data i v r s → f r s=some (!v)
def Works (xs : List Mode) (T : Nat) := ∃ f, Sound xs f ∧ Progress xs T f

def accepts (xs : List Mode) (T : Nat) :=
  xs.all (fun i => xs.all (fun j => pass i j T))
theorem allPairs (xs : List Mode) (T : Nat) :
    accepts xs T=true ↔ ∀ i, i∈xs → ∀ j, j∈xs → gap i j ∧ price i j ≤ T := by
  simp [accepts,List.all_eq_true,pass,gap]

-- Each test overapproximates its outcome. Intersection need not certify
-- ambiguity of the particular trace. Rejection of one side is sound.
def paid (xs : List Mode) (r : Nat) (s : Raw) := xs.any (fun i => pos i r s)
def lost (xs : List Mode) (r : Nat) (s : Raw) := xs.any (fun j => neg xs j r s)
def decideAt (xs : List Mode) (r : Nat) (s : Raw) : Option Bool :=
  if paid xs r s=lost xs r s then none else some (lost xs r s)

theorem sound (xs : List Mode) : Sound xs (decideAt xs) := by
  intro i m v r s h b e
  cases v
  · have ok : lost xs r s=true := List.any_eq_true.mpr ⟨i,m,negOK xs i r s h⟩
    cases a : paid xs r s <;> simp [decideAt,a,ok] at e <;> simp [e]
  have ok : paid xs r s=true := List.any_eq_true.mpr ⟨i,m,posOK i r s h⟩
  cases a : lost xs r s <;> simp [decideAt,a,ok] at e <;> simp [e]

def peak (f : Mode → Nat) : List Mode → Nat
  | [] => 0
  | i::xs => max (f i) (peak f xs)
theorem bounded (f : Mode → Nat) (xs : List Mode) (i : Mode) (m : i∈xs) :
    f i ≤ peak f xs := by
  induction xs with
  | nil => contradiction
  | cons j ys ih =>
    rw [peak]
    rcases List.mem_cons.mp m with rfl|u
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih u) (Nat.le_max_right ..)
theorem attained (f : Mode → Nat) (xs : List Mode) (i : Mode) (m : i∈xs) :
    ∃ j, j∈xs ∧ peak f xs=f j := by
  induction xs generalizing i with
  | nil => contradiction
  | cons j ys ih =>
    rw [peak]
    by_cases h : peak f ys ≤ f j
    · exact ⟨j,by simp,Nat.max_eq_left h⟩
    have ne : ∃ k, k∈ys := by
      cases ys with
      | nil => simp [peak] at h
      | cons k _ => exact ⟨k,by simp⟩
    obtain ⟨k,mem⟩ := ne
    have g := ih k mem
    obtain ⟨z,p,q⟩ := g
    exact ⟨z,List.mem_cons_of_mem _ p,(Nat.max_eq_right (by omega)).trans q⟩

theorem forward (xs : List Mode) (T : Nat) (ok : accepts xs T=true) :
    Progress xs T (decideAt xs) := by
  have pairs := (allPairs ..).mp ok
  intro i m v
  cases v
  · let n := peak (fun j => depth j i) xs
    obtain ⟨j,t,u⟩ := attained (fun j => depth j i) xs i m
    change n=depth j i at u
    refine ⟨n,?_,?_⟩
    · rw [u];exact Nat.le_trans (Nat.le_max_right ..) (pairs j t i m).2
    intro r s l e
    have b := negOK xs i r s e
    have y : lost xs r s=true := List.any_eq_true.mpr ⟨i,m,b⟩
    have a : paid xs r s=false := by
      apply Bool.eq_false_iff.mpr
      intro c
      obtain ⟨z,k,g⟩ := List.any_eq_true.mp c
      have bad := clashBound k (pairs z k i m).1 g b
      rw [l] at bad
      exact Nat.not_le_of_gt bad (bounded (fun x => depth x i) xs z k)
    simp [decideAt,a,y]
  let n := peak (depth i) xs
  obtain ⟨j,t,u⟩ := attained (depth i) xs i m
  change n=depth i j at u
  refine ⟨n,?_,?_⟩
  · rw [u];exact Nat.le_trans (Nat.le_max_left ..) (pairs i m j t).2
  intro r s l e
  have a := posOK i r s e
  have y : paid xs r s=true := List.any_eq_true.mpr ⟨i,m,a⟩
  have b : lost xs r s=false := by
    apply Bool.eq_false_iff.mpr
    intro c
    obtain ⟨z,k,g⟩ := List.any_eq_true.mp c
    have bad := clashBound m (pairs i m z k).1 a g
    rw [l] at bad
    exact Nat.not_le_of_gt bad (bounded (depth i) xs z k)
  simp [decideAt,b,y]

theorem reverse (xs : List Mode) (T : Nat) (h : Works xs T) : accepts xs T=true := by
  obtain ⟨f,u,v⟩ := h
  apply (allPairs ..).mpr
  intro i a j b
  obtain ⟨n,p,t⟩ := v i a true
  obtain ⟨k,q,z⟩ := v j b false
  have e : ¬(¬gap i j ∨ n<depth i j) := by
    intro bad
    obtain ⟨r,s,l,x,y⟩ := (exactOverlap ..).mpr bad
    exact Bool.false_ne_true (u j b false r s y _ (t r s l x))
  have g : ¬k<depth i j := by
    intro bad
    obtain ⟨r,s,l,x,y⟩ := short _ _ _ bad
    exact Bool.noConfusion (u i a true r s x _ (z r s l y))
  have l : depth i j ≤ n := Nat.le_of_not_gt (fun h => e (.inr h))
  have j1 := Nat.le_trans (chargeMono i true _ _ l) p
  have j2 := Nat.le_trans (chargeMono j false _ _ (Nat.le_of_not_gt g)) q
  exact ⟨Classical.byContradiction (fun h => e (.inl h)),Nat.max_le.mpr ⟨j1,j2⟩⟩

theorem universal (xs : List Mode) (T : Nat) :
    Works xs T ↔ accepts xs T=true :=
  ⟨reverse xs T,fun h => ⟨decideAt xs,sound xs,forward xs T h⟩⟩
end UniformWindow
