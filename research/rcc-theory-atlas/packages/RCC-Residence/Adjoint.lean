import Std

/- A separate extension of the two-layer switching question.
   Numerator matrices on the nonnegative cone. A common denominator
   m > 0 per step corresponds to s = m*m per squared norm. -/
namespace Residence
abbrev V := Nat × Nat
structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def tr (A : Mat) : Mat := ⟨A.a,A.c,A.b,A.d⟩
def dot (x y : V) := x.1*y.1 + x.2*y.2
def E (x : V) := dot x x
def op (A : Mat) (x : V) : V :=
  (A.a*x.1+A.b*x.2,A.c*x.1+A.d*x.2)
def hold (A : Mat) : Nat → V → V
  | 0, x => x
  | n+1, x => op A (hold A n x)

theorem compose (A : Mat) (n j : Nat) (x : V) :
    hold A (n+j) x = hold A j (hold A n x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,hold,ih];rfl

theorem adj (A : Mat) (x y : V) :
    dot (op A x) y = dot x (op (tr A) y) := by
  simp only [dot,tr,op,Nat.mul_add,Nat.add_mul];ac_rfl

theorem adjBlock (A : Mat) (x y : V) (n : Nat) :
    dot (hold A n x) y = dot x (hold (tr A) n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [hold,adj,ih]
    exact congrArg (dot x) ((compose (tr A) 1 n y).symm.trans
      (by rw [Nat.add_comm]))

theorem pairIneq (x y : Nat) : x*y+y*x ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm];omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm];omega

theorem schwarz (x y : V) : dot x y * dot x y ≤ E x * E y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [E,dot]
  calc
    _ = a*c*(a*c)+(a*d*(b*c)+b*c*(a*d))+b*d*(b*d) := by
      simp only [Nat.mul_add,Nat.add_mul];ac_rfl
    _ ≤ a*c*(a*c)+(a*d*(a*d)+b*c*(b*c))+b*d*(b*d) :=
      Nat.add_le_add_right (Nat.add_le_add_left (pairIneq _ _) _) _
    _ = _ := by simp only [Nat.mul_add,Nat.add_mul];ac_rfl

theorem rebound (A : Mat) (x : V) (n : Nat) :
    E (hold A n x) * E (hold A n x) ≤ E x * E (hold (tr A) n (hold A n x)) := by
  have h := schwarz x (hold (tr A) n (hold A n x))
  rw [←adjBlock] at h
  exact h

def budget (A : Mat) := E (A.a,A.b)+E (A.c,A.d)
theorem operatorBound (A : Mat) (x : V) : E (op A x) ≤ budget A * E x := by
  rw [budget,Nat.add_mul]
  exact Nat.add_le_add (schwarz (A.a,A.b) x) (schwarz (A.c,A.d) x)
def cap : List Mat → Nat
  | [] => 1
  | A::L => budget A+cap L

theorem capPos (L : List Mat) : 0<cap L := by
  induction L with
  | nil => decide
  | cons A L ih => rw [cap];omega
theorem capAll (L : List Mat) (A : Mat) (a : A∈L) : budget A ≤ cap L := by
  induction L with
  | nil => simp at a
  | cons B L ih =>
    rw [cap]
    rcases List.mem_cons.mp a with h|h
    · subst B;omega
    have := ih h;omega

inductive Reach (L : List Mat) (k : Nat) : V → Nat → V → Prop where
  | init (x) : Reach L k x 0 x
  | add {x y t} (prev : Reach L k x t y) (A : Mat) (mem : A∈L) (n : Nat) (h : k≤n) :
      Reach L k x (t+n) (hold A n y)

def Safe (L : List Mat) (s k : Nat) :=
  ∃ C : Nat, ∀ x t y, Reach L k x t y → ∀ A ∈ L, ∀ n,
    E (hold A n y) ≤ C*s^(t+n)*E x

def Window (L : List Mat) (s k : Nat) :=
  ∀ A ∈ L, ∀ n, k≤n → n<k+k → ∀ x, E (hold A n x) ≤ s^n * E x

theorem long {L : List Mat} {s k : Nat} (hk : 0<k) (good : Window L s k)
    (A : Mat) (a : A∈L) (n : Nat) (h : k≤n) (x : V) :
    E (hold A n x) ≤ s^n * E x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases small : n<k+k
    · exact good _ a _ h small x
    have p := good _ a k (by omega) (by omega) x
    have q := ih (n-k) (by omega) (by omega) (hold A k x)
    have r : k+(n-k)=n := by omega
    rw [←compose,r] at q
    refine Nat.le_trans q (Nat.le_trans (Nat.mul_le_mul_left _ p) ?_)
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm (n-k),r];exact Nat.le_refl _

theorem bounded {L : List Mat} {s k : Nat} (hk : 0<k) (hs : 0<s)
    (good : Window L s k) : Safe L s k := by
  refine ⟨cap L ^ k,?_⟩
  intro x t y r A a n
  have prev : E y ≤ s^t*E x := by
    induction r with
    | init => simp
    | add p B b j h ih =>
      apply Nat.le_trans (long hk good B b j h _)
      rw [Nat.pow_add,Nat.mul_comm (s^_) (s^j),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih
  rw [Nat.pow_add,Nat.mul_comm (s^t),←Nat.mul_assoc, Nat.mul_assoc _ (s^t)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ prev)
  by_cases j : k≤n
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (long hk good _ a _ j y)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (capPos L)))
  have q : E (hold A n y) ≤ cap L^n * E y := by
    clear j
    induction n with
    | zero => simp [hold]
    | succ n ih =>
      rw [hold,Nat.pow_succ,Nat.mul_comm (cap L^n),Nat.mul_assoc]
      exact Nat.le_trans (operatorBound ..) (Nat.mul_le_mul (capAll _ _ a) ih)
  exact Nat.le_trans q (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.pow_le_pow_right (capPos L) (by omega : n≤k))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs))))

def Closed (L : List Mat) := ∀ A∈L, tr A∈L

-- One excessive amplification propagates: the energy ratio on
-- switching to the transpose cannot be smaller.
theorem carry (A : Mat) (x : V) (n p b : Nat) (pos : 0<E x)
    (h : p*E x ≤ b*E (hold A n x)) :
    p*E (hold A n x) ≤ b*E (hold (tr A) n (hold A n x)) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = p*E x*E (hold A n x) := by ac_rfl
    _ ≤ b*E (hold A n x)*E (hold A n x) := Nat.mul_le_mul_right _ h
    _ = b*(E (hold A n x)*E (hold A n x)) := Nat.mul_assoc ..
    _ ≤ b*(E x*E (hold (tr A) n (hold A n x))) := Nat.mul_le_mul_left _ (rebound ..)
    _ = _ := by ac_rfl

theorem propagation {L : List Mat} {k : Nat} (hc : Closed L) (A : Mat) (a : A∈L)
    (x : V) (n p b : Nat) (hn : k≤n) (pos : 0<E x) (hp : 0<p)
    (h : p*E x ≤ b*E (hold A n x)) (j : Nat) :
    ∃ y, Reach L k x (j*n) y ∧ 0<E y ∧ p^j*E x ≤ b^j*E y ∧
      ∃ B∈L, p*E y ≤ b*E (hold B n y) := by
  induction j with
  | zero => exact ⟨x,by simpa using (Reach.init (L:=L) (k:=k) x),pos,by simp,A,a,h⟩
  | succ j ih =>
    obtain ⟨z,path,ez,above,B,bm,more⟩ := ih
    have nz : 0<E (hold B n z) := by
      have nz' := Nat.lt_of_lt_of_le (Nat.mul_pos hp ez) more
      apply Nat.lt_of_not_ge;intro q
      rw [show E (hold B n z)=0 by omega,Nat.mul_zero] at nz'
      omega
    rw [Nat.succ_mul]
    refine ⟨_,.add path B bm _ hn,nz,?_,tr B,hc B bm,carry B z n p b ez more⟩
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = p*(p^j*E x) := by ac_rfl
      _ ≤ p*(b^j*E z) := Nat.mul_le_mul_left _ above
      _ = b^j*(p*E z) := by ac_rfl
      _ ≤ b^j*(b*E (hold B n z)) := Nat.mul_le_mul_left _ more
      _ = _ := by ac_rfl

theorem overtake (p b C : Nat) (h : b<p) (hb : 0<b) :
    ∃ j, C*b^j < p^j := by
  have boost (n : Nat) : (b+n)*b^n ≤ b*p^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = ((b+n)*b^n + b^n)*b := by
          rw [Nat.pow_succ,←Nat.mul_assoc,show b+(n+1)=b+n+1 by omega,Nat.succ_mul]
        _ ≤ (b*p^n+p^n)*b := Nat.mul_le_mul_right _
          (Nat.add_le_add ih (Nat.pow_le_pow_left (Nat.le_of_lt h) _))
        _ = b*((b+1)*p^n) := by rw [Nat.succ_mul,Nat.mul_comm b (_+_)]
        _ ≤ b*(p*p^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
        _ = _ := by rw [Nat.pow_succ];ac_rfl
  refine ⟨b*C,?_⟩
  apply Nat.lt_of_mul_lt_mul_left
  refine Nat.lt_of_lt_of_le ?_ (boost (b*C))
  rw [←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hb)

theorem necessary {L : List Mat} {s k : Nat} (hc : Closed L) (hs : 0<s)
    (ok : Safe L s k) : Window L s k := by
  obtain ⟨C,f⟩ := ok
  intro A a n hn _ x
  apply Nat.le_of_not_gt
  intro big
  have pos : 0<E x := by
    have r := f x 0 x (.init x) A a n
    apply Nat.lt_of_not_ge;intro z
    rw [show E x=0 by omega,Nat.mul_zero] at r
    omega
  let p := E (hold A n x)
  let b := E x
  obtain ⟨j,lt⟩ := overtake p (s^n*b) C big (Nat.mul_pos (Nat.pow_pos hs) pos)
  obtain ⟨y,path,_,gain,_⟩ := propagation (k:=k) hc A a x n p b hn pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) big) (by unfold p b;rw [Nat.mul_comm];exact Nat.le_refl _) j
  have e : E y ≤ C*s^(j*n)*E x := f _ _ _ path A a 0
  have v : p^j*E x ≤ C*(s^n*b)^j*E x := by
    refine Nat.le_trans gain (Nat.le_trans (Nat.mul_le_mul_left _ e) ?_)
    rw [Nat.mul_comm j n,Nat.pow_mul,Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos) v

theorem finiteWindowIff {L : List Mat} {s k : Nat} (hc : Closed L) (hk : 0<k) (hs : 0<s) :
    Safe L s k ↔ Window L s k :=
  ⟨necessary hc hs, bounded hk hs⟩

theorem quadratic (l r c : Nat) :
    (∀ x y : Nat, c*x*y+c*x*y ≤ l*x*x+r*y*y) ↔ c*c ≤ l*r := by
  constructor
  · intro h
    by_cases pos : 0<l
    · have p := h c l
      rw [show l*c*c=c*c*l by ac_rfl] at p
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [Nat.mul_comm l r];omega
    have z : l=0 := by omega
    have p := h (r+1) 1
    simp only [z,Nat.zero_mul,Nat.zero_add,Nat.mul_one] at p
    have : c=0 := by
      by_cases v : c=0
      · exact v
      have : r+1 ≤ c*(r+1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    simp [this]
  intro h x y
  by_cases pos : 0<l
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (l*x)*(c*y)+(c*y)*(l*x) := by rw [Nat.mul_add];ac_rfl
      _ ≤ (l*x)*(l*x)+(c*y)*(c*y) := pairIneq _ _
      _ = (l*x)*(l*x)+c*c*(y*y) := by ac_rfl
      _ ≤ (l*x)*(l*x)+l*r*(y*y) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
      _ = _ := by rw [Nat.mul_add l];ac_rfl
  rw [show l=0 by omega,Nat.zero_mul] at h
  have : c=0 := by
    by_cases v : c=0
    · exact v
    have : 0<c*c := Nat.mul_pos (by omega) (by omega)
    omega
  simp [this]

def mix (u v : V) (x y : Nat) : V := (u.1*x+v.1*y,u.2*x+v.2*y)
def col (A : Mat) (n : Nat) := hold A n (1,0)
def other (A : Mat) (n : Nat) := hold A n (0,1)

theorem byColumn (A : Mat) (n x y : Nat) :
    hold A n (x,y) = mix (col A n) (other A n) x y := by
  unfold col other
  induction n with
  | zero => simp [hold,mix]
  | succ n ih =>
    simp only [hold,ih]
    apply Prod.ext <;> simp only [mix,op,Nat.mul_add,Nat.add_mul] <;> ac_rfl

theorem splitEnergy (u v : V) (x y : Nat) :
    E (mix u v x y) = (E u*x*x+E v*y*y)+(dot u v*x*y+dot u v*x*y) := by
  simp only [mix,E,dot,Nat.add_mul,Nat.mul_add]
  ac_rfl

def Gram (A : Mat) (n h : Nat) :=
  let u := col A n
  let v := other A n
  E u ≤ h ∧ E v ≤ h ∧ dot u v*dot u v ≤ (h-E u)*(h-E v)

theorem compareGram (A : Mat) (n h : Nat)
    (a : E (col A n) ≤ h) (b : E (other A n) ≤ h) (x y : Nat) :
    E (hold A n (x,y)) ≤ h*E (x,y) ↔
    let c := dot (col A n) (other A n)
    c*x*y+c*x*y ≤ (h-E (col A n))*x*x+(h-E (other A n))*y*y := by
  have parts (s t : Nat) (u : s≤h) : s*t*t+(h-s)*t*t=h*(t*t) := by
    rw [←Nat.add_mul,←Nat.add_mul,Nat.add_sub_of_le u,Nat.mul_assoc]
  have e : h*E (x,y) =
      (E (col A n)*x*x+E (other A n)*y*y) +
      ((h-E (col A n))*x*x+(h-E (other A n))*y*y) := by
    change h*(x*x+y*y)=_
    rw [Nat.mul_add,←parts _ x a,←parts _ y b]
    ac_rfl
  rw [e,byColumn,splitEnergy]
  exact Nat.add_le_add_iff_left

theorem gramIff (A : Mat) (n h : Nat) :
    (∀ x, E (hold A n x) ≤ h*E x) ↔ Gram A n h := by
  constructor
  · intro f
    have a : E (col A n) ≤ h := by simpa [col,E,dot] using f (1,0)
    have b : E (other A n) ≤ h := by simpa [other,E,dot] using f (0,1)
    exact ⟨a,b,(quadratic ..).mp (fun x y => (compareGram A n h a b x y).mp (f _))⟩
  rintro ⟨a,b,c⟩ ⟨x,y⟩
  exact (compareGram A n h a b x y).mpr ((quadratic ..).mpr c x y)

def checkBlock (A : Mat) (n h : Nat) : Bool :=
  let u := col A n
  let v := other A n
  decide (E u ≤ h ∧ E v ≤ h ∧ dot u v*dot u v ≤ (h-E u)*(h-E v))

def check (L : List Mat) (s k : Nat) : Bool :=
  L.all fun A => (List.range k).all fun i => checkBlock A (k+i) (s^(k+i))

theorem eliminate (L : List Mat) (s k : Nat) :
    check L s k = true ↔ Window L s k := by
  simp only [check,List.all_eq_true,List.mem_range,checkBlock]
  constructor
  · intro f A a n hn u
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    have r := of_decide_eq_true (f A a i (by omega))
    exact (gramIff ..).mpr r
  intro f A a i h
  exact decide_eq_true ((gramIff ..).mp (f A a (k+i) (by omega) (by omega)))

theorem decision {L : List Mat} {s k : Nat} (hc : Closed L) (hk : 0<k) (hs : 0<s) :
    Safe L s k ↔ check L s k = true :=
  (finiteWindowIff hc hk hs).trans (eliminate L s k).symm

def model : List Mat := [⟨2,3,1,2⟩,⟨2,1,3,2⟩]
theorem paired : Closed model := by
  intro A h
  simp only [model,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide

theorem checks : check model 16 1=false ∧ check model 16 2=false ∧ check model 16 3=true := by
  decide +kernel

theorem selected :
    ¬Safe model 16 1 ∧ ¬Safe model 16 2 ∧ Safe model 16 3 := by
  rw [decision paired (by decide) (by decide),decision paired (by decide) (by decide),
    decision paired (by decide) (by decide)]
  decide +kernel

-- Remove transposition closure: the one permitted map can have
-- a large transient even though every length-two product is zero.
def burst : Mat := ⟨0,2,0,0⟩
theorem nullPair (x : V) (n : Nat) : hold burst (n+2) x=(0,0) := by
  rw [hold,hold]
  simp [op,burst]

theorem mergeBurst (x y : V) (t : Nat) (h : Reach [burst] 1 x t y) :
    y=hold burst t x := by
  induction h with
  | init => rfl
  | add _ A h _ _ ih =>
    rw [List.mem_singleton.mp h,ih,compose]

theorem missingTranspose :
    ¬Closed [burst] ∧ Safe [burst] 1 1 ∧ check [burst] 1 1=false := by
  refine ⟨fun h => (by decide : tr burst ∉ [burst]) (h burst (by simp)),?_,by decide +kernel⟩
  refine ⟨4,?_⟩
  intro x t y h A a n
  rw [List.mem_singleton.mp a,mergeBurst _ _ _ h,←compose,Nat.one_pow,Nat.mul_one]
  cases t+n with
  | zero => change E x≤4*E x;omega
  | succ i =>
    cases i with
    | zero =>
      change E (op burst x)≤4*E x
      exact operatorBound burst x
    | succ j =>
      rw [nullPair];exact Nat.zero_le _

theorem equalityMatters :
    Safe [⟨1,0,0,1⟩] 1 1 := by
  apply bounded (by decide) (by decide)
  exact (eliminate ..).mp (by decide +kernel)

-- Checking exactly k is insufficient: two-step identity after scaling,
-- but all odd lengths still have an expanding direction.
def swap : Mat := ⟨0,4,1,0⟩
def parity := [swap,tr swap]

theorem overlooked : checkBlock swap 2 16=true ∧ checkBlock (tr swap) 2 16=true ∧
    checkBlock swap 3 64=false ∧ check parity 4 2=false := by decide +kernel

theorem evenHold (n : Nat) :
    hold swap (2*n) (0,1)=(0,4^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,compose,ih]
    simp [hold,op,swap,Nat.pow_succ,Nat.mul_comm]

theorem oddExcess (n : Nat) :
    4^(2*n+1) * E (0,1) < E (hold swap (2*n+1) (0,1)) := by
  rw [hold,evenHold]
  change 4^(2*n+1) * 1 < E (op swap (0,4^n))
  rw [Nat.pow_succ,Nat.mul_comm 2 n,Nat.pow_mul]
  simp only [E,dot,op,swap,Nat.zero_mul,Nat.one_mul,Nat.mul_one,
    Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.pow_two]
  rw [show 4*4^n*(4*4^n)=4^n*4^n*16 by
        rw [show 16=4*4 by decide];ac_rfl]
  have p : 0 < 4^n*4^n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  omega

theorem noFiniteResidence (k : Nat) (hk : 0<k) : ¬Safe parity 4 k := by
  intro h
  have c : Closed parity := by
    intro A ha
    simp only [parity,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> decide
  have p := long hk (necessary c (by decide) h) swap (by simp [parity]) (2*k+1) (by omega) (0,1)
  exact Nat.not_le_of_gt (oddExcess k) p
end Residence
