import ESource
namespace Challenge.Limits
/- Fixed observed counts. Accepted: s safe, b bad, r unlabeled.
   Declined: d safe, e bad, u unlabeled. x,y missing safe counts.
   Units are cases, NOT population probabilities. -/
theorem exactCounts (s b d r u bad gain den : Nat) :
    (∃ x y : Nat, x≤r ∧ y≤u ∧ bad=b+(r-x) ∧ gain=s+x ∧ den=gain+d+y) ↔
    b≤bad ∧ bad≤b+r ∧ bad+gain=b+r+s ∧ gain+d≤den ∧ den≤gain+d+u := by
  constructor
  · rintro ⟨x,y,a,c,p,q,t⟩; omega
  · intro h;exact ⟨gain-s,den-(gain+d),by omega⟩
theorem extreme (s b d r u : Nat) :
    (∃ x y : Nat, x≤r ∧ y≤u ∧ b+r=b+(r-x) ∧ s=s+x ∧ s+d+u=s+x+d+y) ∧
    (∃ x y : Nat, x≤r ∧ y≤u ∧ b=b+(r-x) ∧ s+r=s+x ∧ s+r+d=s+x+d+y) :=
  ⟨⟨0,u,by omega⟩,⟨r,0,by omega⟩⟩

/- Intersection of two equal-marginal failure events is unconstrained
   within exactly these limits, as an integer four-cell table. -/
theorem twoRisks (n p j : Nat) :
    (∃ both left right neither : Nat,
      both+left+right+neither=n ∧ both+left=p ∧ both+right=p ∧ both+left+right=j)
      ↔ p≤j ∧ j≤2*p ∧ j≤n := by
  constructor
  · rintro ⟨a,b,c,d,h⟩;omega
  · intro h;exact ⟨2*p-j,j-p,j-p,n-j,by omega⟩
theorem opposite (k : Nat) (p : 0<k) : ∃ j j', j ≠ j' ∧
    (k≤j ∧ j≤2*k ∧ j≤2*k) ∧ (k≤j' ∧ j'≤2*k ∧ j'≤2*k) :=
  ⟨k,2*k,by omega⟩
/- A finite record doesn't constrain subsequent errors. -/
def extension (past : Nat → Bool) (N : Nat) (b : Bool) (i : Nat) :=
  if i<N then past i else b
theorem shift (past : Nat → Bool) (N : Nat) :
    ∃ a b : Nat → Bool, (∀ i,i<N → a i=past i ∧ b i=past i) ∧
      ∀ i,N≤i → a i=false ∧ b i=true :=
  ⟨extension past N false,extension past N true,
    fun i l => by simp [extension,l],fun i l => by simp [extension,Nat.not_lt_of_le l]⟩
/- Retaining a fixed view while goals vary. -/
def closedGoals {W V Y : Type} (v : W → V) (a : Nat → W → Y) :=
    ∃ f : Nat → V → Y, ∀ n w, f n (v w)=a n w
theorem allTasks {W V Y : Type} [Inhabited Y] (v : W → V) (a : Nat → W → Y) :
    closedGoals v a ↔ ∀ n x y, v x=v y → a n x=a n y := by
  constructor
  · rintro ⟨f,g⟩ n x y h;rw [←g n x,←g n y,h]
  · intro p
    have g (n) : RCC14.Cert.Exact v (a n) := (RCC14.Cert.criterion _ _).mpr (p n)
    exact ⟨fun n => Classical.choose (g n),fun n => Classical.choose_spec (g n)⟩
theorem changeTarget : ¬closedGoals (fun _ : Bool => ()) (fun _ => id) ∧
    closedGoals (fun _ : Bool => ()) (fun _ _ => false) := by
  refine ⟨fun h => ?_,⟨fun _ _ => false,fun _ _ => rfl⟩⟩
  exact Bool.noConfusion ((allTasks _ _).mp h 0 true false rfl)

/- Variable price of one exponent bit. At cut m, low checking work
   pays for the deficit from normalized conditional-risk mass. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n
theorem charge (m b k D : Nat) (cap : b≤D) :
    m*b ≤ k*b+D*(if k<m then 2^(m-k) else 0) := by
  split
  · rename_i h
    have v := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=m-k))) cap
    rw [Nat.mul_comm D,show m*b=(k+(m-k))*b by rw [Nat.add_sub_cancel' (Nat.le_of_lt h)],
      Nat.add_mul];omega
  · rename_i h
    rw [Nat.mul_zero,Nat.add_zero];exact Nat.mul_le_mul_right _ (Nat.le_of_not_lt h)
theorem learningCut (n m D R : Nat) (b k : Nat → Nat)
    (cap : ∀ i, b i≤D)
    (risk : total (fun i => if k i<m then 2^(m-k i) else 0) n ≤ R) :
    m*total b n ≤ total (fun i => k i*b i) n + D*R := by
  have p (t) : m*total b t ≤ total (fun i => k i*b i) t +
      D*total (fun i => if k i<m then 2^(m-k i) else 0) t := by
    induction t with
    | zero => simp [total]
    | succ t ih =>
      simp only [total,Nat.mul_add]
      have v := charge m _ (k t) D (cap t)
      omega
  exact Nat.le_trans (p n) (Nat.add_le_add_left (Nat.mul_le_mul_left D risk) _)
theorem learningUpper (n m : Nat) (b k : Nat → Nat) (low : ∀ i, i<n → k i ≤ m) :
    total (fun i => k i*b i) n ≤ m*total b n := by
  induction n with
  | zero => simp [total]
  | succ t ih =>
    simp only [total,Nat.mul_add]
    exact Nat.add_le_add (ih (fun i e => low i (by omega)))
      (Nat.mul_le_mul_right _ (low t (by omega)))

end Challenge.Limits

#print axioms Challenge.Limits.exactCounts
#print axioms Challenge.Limits.extreme
#print axioms Challenge.Limits.twoRisks
#print axioms Challenge.Limits.opposite
#print axioms Challenge.Limits.shift
#print axioms Challenge.Limits.allTasks
#print axioms Challenge.Limits.changeTarget
#print axioms Challenge.Limits.charge
#print axioms Challenge.Limits.learningCut
#print axioms Challenge.Limits.learningUpper
