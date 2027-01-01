import Spacing
namespace Arrow
abbrev Menu := Nat → Prop
variable {n a b : Nat}

-- Menus need not be the same. No regime label is supplied to decoder.
def plus (n : Nat) (A : Menu) (p : Pair) := ∃ a x, A a ∧ x<n ∧ p=pos n a x
def minus (n : Nat) (B : Menu) (p : Pair) := ∃ b y, B b ∧ y<n ∧ p=neg n b y
def named (s : Nat) : Menu := fun a => a=s

def possible (n : Nat) (A B : Menu) (L e h : Nat) :=
  selects (plus n A) (minus n B) L e h

-- The common transcript may contain e incorrect entries per candidate
-- and h shared marked holes. L counts ticks, hence 2L entries.
theorem pairwise (A B : Menu) (ok : ∀ a b, A a → B b → Split n a b)
    (k t e h : Nat) (ht : t<n) :
    possible n A B (k*n+t) e h ↔
    ∀ a b, A a → B b → 2*e+h<floorD n a b k t := by
  unfold possible
  rw [correctIff]
  constructor
  · intro win a b m j
    obtain ⟨x,y,hx,hy,u⟩ := tight (ok a b m j) k t ht
    have f := win _ _ ⟨a,x,m,hx,rfl⟩ ⟨b,y,j,hy,rfl⟩
    rw [joint ht hx hy,u] at f
    exact f
  rintro win _ _ ⟨a,x,m,hx,rfl⟩ ⟨b,y,j,hy,rfl⟩
  rw [joint ht hx hy]
  exact Nat.lt_of_lt_of_le (win a b m j) (lower (ok a b m j) k t hx hy)

def limit (n a b u : Nat) :=
  (u/2+1)*n - (if u%2=0 then cut n a b (u/2) else 0)

theorem threshold (g : Split n a b) (k t u : Nat) (ht : t<n) :
    u<floorD n a b k t ↔ limit n a b u≤k*n+t := by
  unfold limit floorD
  have cap (j) : cut n a b j<n := by
    have h := arith g
    unfold cut;split <;> omega
  rcases Nat.lt_trichotomy k (u/2) with l|eq|h
  · have f := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul] at f
    have := cap (u/2)
    rw [Nat.add_mul (u/2),Nat.one_mul]
    split <;> split <;> omega
  · rw [eq,Nat.add_mul (u/2),Nat.one_mul]
    split <;> split <;> omega
  have f : (u/2+1)*n≤k*n := Nat.mul_le_mul_right n h
  split <;> split <;> omega

theorem deadlineIff (A B : Menu) (hn : 0<n) (ok : ∀ a b, A a → B b → Split n a b)
    (L e h : Nat) :
    possible n A B L e h ↔ ∀ a b, A a → B b → limit n a b (2*e+h)≤L := by
  have eq := pairwise A B ok (L/n) (L%n) e h (Nat.mod_lt _ hn)
  have d : L/n*n+L%n=L := by rw [Nat.mul_comm,Nat.div_add_mod]
  constructor
  · intro p a b m j
    have w := eq.mp (d.symm ▸ p)
    rw [←d]
    exact (threshold (ok _ _ m j) _ _ _ (Nat.mod_lt _ hn)).mp (w _ _ m j)
  intro p
  rw [←d]
  apply eq.mpr
  intro a b m j
  exact (threshold (ok _ _ m j) _ _ _ (Nat.mod_lt _ hn)).mpr
    (Nat.le_trans (p _ _ m j) (Nat.le_of_eq d.symm))

theorem synced (g : Split n a a) (L e h : Nat) :
    possible n (named a) (named a) L e h ↔ limit n a a (2*e+h)≤L := by
  have z := g.distinct
  rw [deadlineIff _ _ (by omega : 0<n) (by rintro _ _ rfl rfl;exact g)]
  exact ⟨fun p => p a a rfl rfl,by rintro p _ _ rfl rfl;exact p⟩

theorem errors (n a b e : Nat) :
    limit n a b (2*e)=(e+1)*n-cut n a b e := by
  unfold limit
  rw [show 2*e/2=e by omega,if_pos (by omega : 2*e%2=0)]

theorem oddErrors (n a b k : Nat) :
    limit n a b (2*k+1)=(k+1)*n := by
  unfold limit
  rw [show (2*k+1)/2=k by omega,if_neg (by omega : (2*k+1)%2≠0),Nat.sub_zero]

def genuine (n s L e h : Nat) :=
  selects (fun p => ∃ a, a<n ∧ p=pair n s (forward n a))
          (fun p => ∃ b, b<n ∧ p=pair n s (backward n s b)) L e h

theorem sensorBridge {s : Nat} (hn : 3≤n) (hs : s<n) (L e h : Nat) :
    genuine n s L e h ↔ possible n (named s) (named s) L e h := by
  have posEq : (fun p => ∃ a, a<n ∧ p=pair n s (forward n a)) = plus n (named s) := by
    funext p
    apply propext
    constructor
    · rintro ⟨a,l,rfl⟩
      exact ⟨s,a,rfl,l,(traces hn hs a a l l).1⟩
    rintro ⟨_,a,rfl,l,rfl⟩
    exact ⟨a,l,(traces hn hs a a l l).1.symm⟩
  have negEq : (fun p => ∃ b, b<n ∧ p=pair n s (backward n s b)) = minus n (named s) := by
    funext p
    apply propext
    constructor
    · rintro ⟨b,l,rfl⟩
      exact ⟨s,b,rfl,l,(traces hn hs b b l l).2⟩
    rintro ⟨_,b,rfl,l,rfl⟩
    exact ⟨b,l,(traces hn hs b b l l).2.symm⟩
  unfold genuine possible
  rw [posEq,negEq]

theorem dynamicsIff (hn : 3≤n) (g : Split n a a) (L e h : Nat) :
    genuine n a L e h ↔ limit n a a (2*e+h)≤L := by
  have := g.distinct
  rw [sensorBridge hn (by omega),synced g]
end Arrow
