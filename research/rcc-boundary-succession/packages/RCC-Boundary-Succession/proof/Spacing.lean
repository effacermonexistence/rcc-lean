import Tape
namespace Arrow
variable {n a b x y : Nat}

structure Split (n a b : Nat) : Prop where
  positive : 0<a
  negative : 0<b
  shortA : 2*a≤n
  shortB : 2*b≤n
  distinct : a+b<n

def gap (n u : Nat) := min u (n-u)
def matched (n a b : Nat) := gap n (a+b)
def cleanCut (n a b : Nat) := min (max a b) (matched n a b)
def cut (n a b k : Nat) := if k=0 then cleanCut n a b else matched n a b
def floorD (n a b k t : Nat) := 2*k + if n≤t+cut n a b k then 1 else 0

def pos (n a x : Nat) : Pair := (lamp n x,lamp n (add n x a))
def neg (n b y : Nat) : Pair := (lamp n (add n y b),lamp n y)
def jointCost (n a b k t x y : Nat) :=
  cost k t x (add n y b) + cost k t (add n x a) y

theorem arith (g : Split n a b) :
    0<matched n a b ∧ matched n a b<n ∧ 0<cleanCut n a b ∧ cleanCut n a b<n := by
  obtain ⟨_,_,_,_,_⟩ := g
  unfold cleanCut matched gap
  omega

theorem joint {k t : Nat} (u : t<n) (hx : x<n) (hy : y<n) :
    distance (k*n+t) (pos n a x) (neg n b y)=jointCost n a b k t x y := by
  have h (x y) : add n x y<n := Nat.mod_lt _ (by omega)
  rw [decompose]
  unfold jointCost pos neg
  dsimp only
  rw [window hx (h y b) k t u,window (h x a) hy k t u]

theorem stepCases (hx : x<n) (ha : a<n) :
    add n x a=x+a ∨ add n x a+n=x+a := by
  unfold add
  by_cases k : x+a<n
  · exact Or.inl (Nat.mod_eq_of_lt k)
  right
  rw [Nat.mod_eq_sub_mod (by omega : x+a≥n),Nat.mod_eq_of_lt (by omega : x+a-n<n)]
  omega

theorem wrap (hx : x<n) (ha : a<n) (ap : 0<a) :
    add n x a≠x ∧ ∀ t, n≤t+gap n a → 1≤seen x t+seen (add n x a) t := by
  have d := stepCases hx ha
  have y : add n x a<n := Nat.mod_lt _ (by omega)
  refine ⟨by omega,?_⟩
  intro t h
  unfold gap at h
  unfold seen
  split <;> split <;> omega

theorem hidden (g : Split n a b) (k t : Nat) (hx : x<n) (hy : y<n)
    (left : x≠add n y b) (right : add n x a≠y) :
    floorD n a b k t ≤ jointCost n a b k t x y := by
  rw [jointCost,cost,if_neg left,cost,if_neg right,floorD]
  by_cases e : k=0
  · rw [cut,if_pos e]
    split
    · have f := g.distinct
      obtain ⟨_,i⟩ := wrap hx (by omega : a<n) g.positive
      obtain ⟨_,j⟩ := wrap hy (by omega : b<n) g.negative
      have u := g.shortA
      have v := g.shortB
      unfold cleanCut at *
      by_cases z : a≤b
      · have := j t (by unfold gap;omega);omega
      have := i t (by unfold gap;omega);omega
    omega
  split <;> omega

theorem lower (g : Split n a b) (k t : Nat) (hx : x<n) (hy : y<n) :
    floorD n a b k t ≤ jointCost n a b k t x y := by
  have l : cut n a b k≤gap n (a+b) := by
    unfold cut cleanCut matched
    split <;> omega
  have f := g.positive
  have u (j : Nat) : add n (add n j b) a=add n j (a+b) := by
    unfold add
    rw [Nat.mod_add_mod,show j+b+a=j+(a+b) by omega]
  have v (j : Nat) : add n (add n j a) b=add n j (a+b) := by
    unfold add
    rw [Nat.mod_add_mod,Nat.add_assoc]
  by_cases p : x=add n y b
  · obtain ⟨diff,yes⟩ := wrap hy g.distinct (by omega)
    rw [jointCost,p,u,cost,if_pos rfl,cost,if_neg diff,floorD]
    split
    · have := yes t (by omega);omega
    omega
  by_cases q : add n x a=y
  · obtain ⟨diff,yes⟩ := wrap hx g.distinct (by omega)
    rw [jointCost,←q,v,cost,if_neg (Ne.symm diff),cost,if_pos rfl,floorD]
    split
    · have := yes t (by omega);omega
    omega
  exact hidden g k t hx hy p q

-- An aligned channel makes its entire contribution zero. Choose the
-- other two pulses at the ends of the shortest circular gap.
theorem align (g : Split n a b) (k t : Nat) (ht : t<n) :
    ∃ x y, x<n ∧ y<n ∧ jointCost n a b k t x y ≤
      2*k + if n≤t+matched n a b then 1 else 0 := by
  have p := g.positive
  have q := g.distinct
  have aux (j : Nat) (hj : j<n) :
      jointCost n a b k t (add n j b) j =
      2*k+seen (add n j (a+b)) t+seen j t := by
    have d := (wrap hj q (by omega)).1
    rw [jointCost,show add n (add n j b) a=add n j (a+b) by
      unfold add;rw [Nat.mod_add_mod,show j+b+a=j+(a+b) by omega],
      cost,if_pos rfl,cost,if_neg d,Nat.zero_add]
  have h (j : Nat) : add n j b<n := Nat.mod_lt _ (by omega)
  by_cases e : n≤t+matched n a b
  · have lt : t<n := ht
    refine ⟨_,_,h t,lt,?_⟩
    rw [aux t lt,if_pos e]
    unfold seen
    split <;> split <;> omega
  rw [if_neg e]
  unfold matched gap at e
  by_cases s : 2*(a+b)≤n
  · have ht : t<n := ht
    refine ⟨_,_,h t,ht,?_⟩
    rw [aux t ht,add,Nat.mod_eq_of_lt (by omega : t+(a+b)<n)]
    unfold seen
    split <;> split <;> omega
  let j := t+(n-(a+b))
  have lt : j<n := by unfold j;omega
  have back : add n j (a+b)=t := by
    unfold add
    rw [show j+(a+b)=t+n by unfold j;omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : t<n)]
  refine ⟨_,_,h j,lt,?_⟩
  rw [aux j lt,back]
  have le : t≤j := by unfold j;omega
  unfold seen
  split <;> split <;> omega

theorem tight (g : Split n a b) (k t : Nat) (ht : t<n) :
    ∃ x y, x<n ∧ y<n ∧ jointCost n a b k t x y=floorD n a b k t := by
  by_cases hide : k=0 ∧ t+max a b<n
  · obtain ⟨r,s⟩ := hide
    refine ⟨t,t,ht,ht,?_⟩
    apply Nat.le_antisymm _ (lower g k t ht ht)
    rw [jointCost,r,add,add,Nat.mod_eq_of_lt (by omega : t+b<n),Nat.mod_eq_of_lt (by omega : t+a<n)]
    simp [cost,seen,Nat.ne_of_gt g.positive,Nat.ne_of_gt g.negative,show ¬t+a<t by omega,show ¬t+b<t by omega]
  obtain ⟨x,y,hx,hy,d⟩ := align g k t ht
  refine ⟨x,y,hx,hy,Nat.le_antisymm (Nat.le_trans d ?_) (lower g _ _ hx hy)⟩
  unfold floorD cut cleanCut
  split <;> split <;> first | omega | (split <;> omega)
end Arrow
