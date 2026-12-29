module
public import Std
@[expose] public section
namespace Wire
set_option maxHeartbeats 3000000
def slots (u R C T : Nat) := (u*R + u - C) / (T+u)

-- P is the scaled prefix count (N * P_a), F the scaled accumulated charge,
-- H = N*K - 1, D the wire population, q the inverse remaining slack.
structure Budget (q H P F D u : Nat) : Prop where
  qpos : 0 < q
  ppos : 0 < P
  dpos : 0 < D
  upos : 0 < u
  saved : q*(H*D) + D ≤ q*(P*u+F)

theorem initial (N K : Nat) (n : 0<N) (k : 0<K) :
    Budget 1 (N*K-1) N 0 1 K := by
  have h := Nat.mul_pos n k
  exact ⟨by decide,n,by decide,k,by simp;omega⟩

theorem nextBudget {q H P F D u R C T : Nat}
    (h : Budget q H P F D u) (r : 0<R)
    (wide : u ≤ T) (cut : (q+1)*q*P*u*u ≤ T*D)
    (charge : F*R+P*(C+T) ≤ H*(D*R)) :
    let v := slots u R C T
    (0 < v ∧ v ≤ R ∧ T*v+C ≤ u*(R+1-v)) ∧
    Budget (q+1) H (P*T) (F*R+P*(C+T)) (D*R) v := by
  have uq := h.upos
  have pq := h.ppos
  have qq := h.qpos
  have big : u ≤ T := wide
  have dr := Nat.mul_pos h.dpos r
  have scaled : q*(H*(D*R))+D*R ≤ q*(P*(u*R)+F*R) := by
    simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right R h.saved
  have strict : C+T < u*R := by
    have z := Nat.mul_le_mul_left q charge
    rw [Nat.mul_add] at z
    rw [Nat.mul_add q (P*(u*R))] at scaled
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
      (show q*(P*(C+T)) < q*(P*(u*R)) by omega))
  let v := slots u R C T
  have bpos : 0<T+u := by omega
  have vpos : 1 ≤ v := (Nat.le_div_iff_mul_le bpos).mpr (by simp;omega)
  have lb : (T+u)*v ≤ u*R+u-C := Nat.mul_div_le _ _
  have ub : u*R+u-C < (T+u)*(v+1) := by
    have x := Nat.div_add_mod (u*R+u-C) (T+u)
    have y := Nat.mod_lt (u*R+u-C) bpos
    change (T+u)*v + _ = _ at x
    rw [Nat.mul_succ];omega
  rw [Nat.add_mul] at lb
  have tv : T*v ≤ u*R := by
    have : u ≤ u*v := Nat.le_mul_of_pos_right u vpos
    omega
  have vr := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right v big) tv) uq
  have waste : (q+1)*q*(P*(u*v)) ≤ D*R := by
    have a := Nat.le_trans (Nat.mul_le_mul_right v cut) (show T*D*v ≤ D*(u*R) by
      rw [Nat.mul_comm T D, Nat.mul_assoc];exact Nat.mul_le_mul_left D tv)
    have b : u*((q+1)*q*(P*(u*v))) ≤ u*(D*R) := by
      simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using a
    exact Nat.le_of_mul_le_mul_left b uq
  refine ⟨⟨vpos,vr,?_⟩, ⟨by omega,Nat.mul_pos pq (by omega),dr,vpos,?_⟩⟩
  · change T*v+C ≤ u*(R+1-v)
    rw [Nat.mul_sub,Nat.mul_succ];omega
  · have small : u*R ≤ T*v+(C+T)+u*v := by
      rw [Nat.mul_succ,Nat.add_mul] at ub
      omega
    have a := Nat.mul_le_mul_left ((q+1)*q) (Nat.add_le_add_right (Nat.mul_le_mul_left P small) (F*R))
    rw [Nat.mul_add P _ (u*v), Nat.mul_add P _ (C+T), ← Nat.mul_assoc P T v] at a
    have rearr : (q+1)*q*(P*(u*R)+F*R) ≤
        (q+1)*q*(P*T*v+(F*R+P*(C+T))) + (q+1)*q*(P*(u*v)) := by
      rw [← Nat.mul_add]
      simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using a
    change (q+1)*(H*(D*R))+D*R ≤ (q+1)*(P*T*v+(F*R+P*(C+T)))
    apply Nat.le_of_mul_le_mul_left _ qq
    have sc := Nat.mul_le_mul_left (q+1) scaled
    rw [Nat.mul_add, ← Nat.mul_assoc (q+1) q, Nat.succ_mul q (D*R), ← Nat.mul_assoc (q+1) q] at sc
    rw [Nat.mul_add,← Nat.mul_assoc q (q+1),← Nat.mul_assoc q (q+1),Nat.mul_comm q (q+1)]
    omega

abbrev Grid := Nat × Nat  -- suffix count, cells per deadline prefix
def cost (T : Nat) : List Grid → Nat
 | [] => 0
 | (f,r)::l => ((T-1)/f+1)*r + cost T l
def pad (x : Nat) : List Grid → Nat
 | [] => 0
 | (f,r)::l => x/f*r + pad x l

theorem monoDiv {x y : Nat} (d : Nat) (h : x ≤ y) : x/d ≤ y/d := by
  by_cases p : d=0
  · simp [p]
  exact (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (Nat.le_trans (Nat.div_mul_le_self x d) h)

theorem padMono {x y : Nat} (l : List Grid) (h : x ≤ y) : pad x l ≤ pad y l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons g l ih => exact Nat.add_le_add (Nat.mul_le_mul_right _ (monoDiv g.1 h)) ih

theorem padBound {T x : Nat} (l : List Grid) (h : x < T) : pad x l ≤ cost T l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons g l ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_trans (monoDiv g.1
      (show x ≤ T-1 by omega)) (Nat.le_succ _))) ih

theorem gap {x y f r : Nat} (l : List Grid) (mem : (f,r) ∈ l)
    (h : x ≤ y) (diff : x/f < y/f) : pad x l + r ≤ pad y l := by
  induction l with
  | nil => simp at mem
  | cons g l ih =>
    obtain ⟨a,b⟩ := g
    rcases List.mem_cons.mp mem with eq | m
    · cases eq
      have a1 := Nat.mul_le_mul_right r diff
      rw [Nat.succ_mul] at a1
      have a2 := padMono l h
      simp only [pad];omega
    · have z := Nat.mul_le_mul_right b (monoDiv a h)
      have z' := ih m
      simp only [pad];omega

-- Closed address formula: a virtual row of width w expands into R cells.
structure Box where
  u : Nat
  v : Nat
  T : Nat
  R : Nat
  l : List Grid
  vp : 0<v
  vr : v ≤ R
  fits : T*v + cost T l ≤ u*(R+1-v)

namespace Box
variable (b : Box)
def width := b.R+1-b.v
def pos (x : Nat) := x*b.v+pad x b.l
def parent (x : Nat) := b.pos x / b.width
def localCell (x z : Nat) := b.pos x % b.width + z
def cell (x z : Nat) := b.parent x*b.R + b.localCell x z

theorem parentBound {x : Nat} (h : x<b.T) : b.parent x < b.u := by
  have v := b.vp
  have w : 0<b.width := by unfold width; have := b.vr;omega
  apply (Nat.div_lt_iff_lt_mul w).mpr
  have p := Nat.mul_lt_mul_of_pos_right h v
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le p (padBound b.l h)) b.fits

theorem localBound (x : Nat) {z : Nat} (hz : z<b.v) : b.localCell x z < b.R := by
  have := b.vr
  have m := Nat.mod_lt (b.pos x) (show 0<b.width by unfold width;omega)
  unfold localCell
  unfold width at *
  omega

theorem expand (x z : Nat) :
    b.cell x z = b.pos x + z + b.parent x*(b.R-b.width) := by
  have v := b.vp
  have w : b.width ≤ b.R := by unfold width;omega
  have d : b.pos x % b.width + b.parent x*b.width = b.pos x := by
    rw [parent,Nat.mul_comm];exact Nat.mod_add_div _ _
  unfold cell localCell
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (b.parent x) w
  omega

theorem sep {x y z : Nat} (h : x<y) (hz : z<b.v) (z' r : Nat)
    (g : pad x b.l + r ≤ pad y b.l) : b.cell x z + r < b.cell y z' := by
  have m := Nat.mul_le_mul_right b.v h
  rw [Nat.succ_mul] at m
  have p : b.pos x ≤ b.pos y := by unfold pos;omega
  have u := Nat.mul_le_mul_right (b.R-b.width) (monoDiv b.width p)
  rw [expand,expand]
  unfold parent
  unfold pos at *
  omega

theorem inject {x y z z' : Nat} (hz : z<b.v) (hz' : z'<b.v)
    (e : b.cell x z = b.cell y z') : x=y ∧ z=z' := by
  rcases Nat.lt_trichotomy x y with h|h|h
  · have := b.sep h hz z' 0 (padMono _ (by omega));omega
  · subst y; unfold cell localCell at e;omega
  · have := b.sep h hz' z 0 (padMono _ (by omega));omega

theorem deadline {x y z z' f r : Nat} (hz : z<b.v) (hz' : z'<b.v)
    (m : (f,r) ∈ b.l) (rp : 0<r) (e : b.cell x z / r = b.cell y z' / r) :
    x/f=y/f := by
  have a := Nat.div_add_mod (b.cell x z) r
  have c := Nat.div_add_mod (b.cell y z') r
  rw [e] at a
  have d := Nat.mod_lt (b.cell x z) rp
  have j := Nat.mod_lt (b.cell y z') rp
  rcases Nat.lt_trichotomy (x/f) (y/f) with h|h|h
  · have xy : x<y := Nat.lt_of_not_ge (fun l => Nat.not_le_of_gt h (monoDiv f l))
    have := b.sep xy hz z' r (gap _ m (by omega) h);omega
  · exact h
  · have xy : y<x := Nat.lt_of_not_ge (fun l => Nat.not_le_of_gt h (monoDiv f l))
    have := b.sep xy hz' z r (gap _ m (by omega) h);omega
end Box

-- Product counts for the source and for the wire, in any positive radix.
structure Span where
  n : Nat → Nat → Nat
  pos : ∀ i j, 0 < n i j
  one : ∀ i, n i i = 1
  chain : ∀ i j k, i ≤ j → j ≤ k → n i k = n i j * n j k

structure System where
  t : Span
  r : Span
  N : Nat
  K : Nat
  np : 0 < N
  kp : 0 < K
  -- A computable upper bound on a search, independent of convergence.
  fuel : Nat → Nat → Nat
  large : ∀ a m, m ≤ t.n a (a+1+fuel a m)

namespace System
variable (s : System)
def P (i : Nat) := s.N * s.t.n 0 i
def D (i : Nat) := s.r.n 0 i
def H := s.N*s.K-1
def F : Nat → Nat
  | 0 => 0
  | i+1 => F i * s.r.n i (i+1) + s.P (i+1)
def reserve := ∀ i, s.F i ≤ s.H * s.D i

def grids (a b : Nat) : Nat → List Grid
  | 0 => []
  | i+1 => (s.t.n (a+i+1) b,s.r.n (a+i+1) b) :: grids a b i

theorem gridMem (a b i k : Nat) (l : a<i) (h : i≤a+k) :
    (s.t.n i b,s.r.n i b) ∈ s.grids a b k := by
  revert h
  
  induction k with
  | zero => omega
  | succ k ih =>
    intro h'
    rw [grids,List.mem_cons]
    by_cases e : i=a+k+1
    · exact Or.inl (by rw [e])
    · exact Or.inr (ih (by omega))

theorem count {a i b : Nat} (l : a≤i) (h : i≤b) :
    (s.t.n a b-1)/s.t.n i b + 1 = s.t.n a i := by
  have p := s.t.pos i b
  have q := s.t.pos a i
  rw [s.t.chain a i b l h]
  have d := Nat.mul_pos q p
  have e : s.t.n a i-1+1 = s.t.n a i := by omega
  have y : (s.t.n a i*s.t.n i b-1)/s.t.n i b = s.t.n a i-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,Nat.one_mul];omega
    · rw [e];omega
  rw [y,e]

theorem account (a b k : Nat) (h : a+k≤b) :
    s.F (a+k)*s.r.n (a+k) b =
      s.F a*s.r.n a b + s.P a * cost (s.t.n a b) (s.grids a b k) := by
  induction k with
  | zero => simp [grids,cost]
  | succ k ih =>
    have idp : s.P (a+k+1) = s.P a * s.t.n a (a+k+1) := by
      unfold P
      rw [s.t.chain 0 a (a+k+1) (by omega) (by omega),Nat.mul_assoc]
    rw [← Nat.add_assoc, F,Nat.add_mul,Nat.mul_assoc,
        ← s.r.chain (a+k) (a+k+1) b (by omega) h,ih (by omega),
        grids,cost,s.count (a:=a) (i:=a+k+1) (by omega) h,idp,Nat.mul_add]
    rw [Nat.mul_assoc (s.P a)]
    omega

theorem blockCharge (cap : s.reserve) (a k : Nat) :
    let b := a+k+1
    s.F a*s.r.n a b + s.P a*(cost (s.t.n a b) (s.grids a b k)+s.t.n a b)
      ≤ s.H*(s.D a*s.r.n a b) := by
  dsimp
  have h := cap (a+k+1)
  have d : s.D (a+k+1) = s.D a*s.r.n a (a+k+1) := s.r.chain _ _ _ (by omega) (by omega)
  have p : s.P (a+k+1) = s.P a*s.t.n a (a+k+1) := by
    unfold P;rw [s.t.chain 0 a (a+k+1) (by omega) (by omega),Nat.mul_assoc]
  rw [F,s.account a (a+k+1) k (by omega),d,p] at h
  rw [Nat.mul_add,← Nat.add_assoc]
  exact h

def seek (f : Nat → Nat) (target i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => if target ≤ f i then i else seek f target (i+1) k

theorem found (f : Nat → Nat) (m i k : Nat) (h : m ≤ f (i+k)) :
    m ≤ f (seek f m i k) := by
  induction k generalizing i with
  | zero => exact h
  | succ k ih =>
    rw [seek];split
    · assumption
    · apply ih; rw [show i+1+k = i+k.succ by omega];exact h

structure State (s : System) where
  q : Nat
  a : Nat
  u : Nat
  inv : Budget q s.H (s.P a) (s.F a) (s.D a) u

def seed : State s := ⟨1,0,s.K,by simpa [H,P,F,D,Span.one] using initial s.N s.K s.np s.kp⟩
variable {s} (x : State s)
def target := max x.u (((x.q+1)*x.q*s.P x.a*x.u*x.u)/s.D x.a+1)
def len := seek (fun k => s.t.n x.a (x.a+k+1)) (target x) 0 (s.fuel x.a (target x))
def stop := x.a+len x+1
def T := s.t.n x.a (stop x)
def R := s.r.n x.a (stop x)
def levels := s.grids x.a (stop x) (len x)
def v := slots x.u (R x) (cost (T x) (levels x)) (T x)

theorem step (cap : s.reserve) :
    (0<v x ∧ v x ≤ R x ∧ T x*v x+cost (T x) (levels x) ≤ x.u*(R x+1-v x)) ∧
    Budget (x.q+1) s.H (s.P (stop x)) (s.F (stop x)) (s.D (stop x)) (v x) := by
  have big : target x ≤ T x := by
    unfold T stop len
    apply found (fun k => s.t.n x.a (x.a+k+1))
    simp only [Nat.zero_add]
    rw [Nat.add_right_comm]
    exact s.large _ _
  have wide := Nat.le_trans (Nat.le_max_left _ _) big
  have enough := Nat.le_trans (Nat.le_max_right _ _) big
  have cut := (Nat.div_lt_iff_lt_mul x.inv.dpos).mp enough
  have r := nextBudget x.inv (s.r.pos x.a (stop x)) wide (Nat.le_of_lt cut)
    (s.blockCharge cap x.a (len x))
  refine ⟨r.1,?_⟩
  have e : x.a ≤ stop x := by unfold stop;omega
  have p : s.P (stop x) = s.P x.a * T x := by
    unfold P T;rw [s.t.chain 0 x.a (stop x) (by omega) e,Nat.mul_assoc]
  have d : s.D (stop x) = s.D x.a * R x := s.r.chain _ _ _ (by omega) e
  have f : s.F (stop x) = s.F x.a*R x + s.P x.a*(cost (T x) (levels x)+T x) := by
    unfold stop
    rw [F,s.account x.a (x.a+len x+1) (len x) (by omega),Nat.mul_add,← Nat.add_assoc]
    change _ + s.P (stop x) = _
    rw [p];rfl
  rw [p,d,f]
  exact r.2

def box (cap : s.reserve) : Box :=
  ⟨x.u,v x,T x,R x,levels x,(step x cap).1.1,(step x cap).1.2.1,(step x cap).1.2.2⟩

def advance (cap : s.reserve) : State s :=
  ⟨x.q+1,stop x,v x,(step x cap).2⟩

variable (s) (cap : s.reserve)
def state : Nat → State s
  | 0 => seed s
  | j+1 => advance (state j) cap

def B (j : Nat) := box (s.state cap j) cap
def cut (j : Nat) := (s.state cap j).a

theorem forward (j : Nat) : s.cut cap j < s.cut cap (j+1) := by
  simp [cut,state,advance,stop];omega

theorem cofinal (j : Nat) : j ≤ s.cut cap j := by
  induction j with
  | zero => omega
  | succ j ih => have := s.forward cap j;omega

def Valid (path : Nat → Nat) := ∀ j, path j < (s.B cap j).T
def carry (path : Nat → Nat) (j : Nat) := (s.B cap j).parent (path j)
def packet (path : Nat → Nat) (j : Nat) :=
  (s.B cap j).localCell (path j) (s.carry cap path (j+1))

theorem carryOK {path : Nat → Nat} (ok : s.Valid cap path) (j : Nat) :
    s.carry cap path j < (s.B cap j).u := (s.B cap j).parentBound (ok j)

theorem chainOK {path : Nat → Nat} (ok : s.Valid cap path) (j : Nat) :
    s.carry cap path (j+1) < (s.B cap j).v := s.carryOK cap ok (j+1)

theorem wireBounds {path : Nat → Nat} (ok : s.Valid cap path) :
    s.carry cap path 0 < s.K ∧ ∀ j, s.packet cap path j < s.r.n (s.cut cap j) (s.cut cap (j+1)) :=
  ⟨s.carryOK cap ok 0,fun j => (s.B cap j).localBound _ (s.chainOK cap ok j)⟩

theorem finiteUse (p p' : Nat → Nat) (j : Nat) (e : p j=p' j) (e' : p (j+1)=p' (j+1)) :
    s.carry cap p j = s.carry cap p' j ∧ s.packet cap p j = s.packet cap p' j := by
  simp only [carry,packet,e,e',and_self]

-- Deterministic finite enumeration. The returned pair is a matching
-- full cell, NOT a prediction of the unseen portion.
def scan (check : Nat → Nat → Bool) : Nat → Option (Nat × Nat)
  | 0 => none
  | n+1 => if check n 0 then some (n,0) else scan check n

def findCell (test : Nat → Nat → Bool) (v : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | n+1 => match scan (fun z _ => test n z) v with
    | some (z,_) => some (n,z)
    | none => findCell test v n

theorem scanOk (f : Nat → Nat → Bool) (n : Nat) :
    ((∀ i, i<n → f i 0 = false) ∧ scan f n = none) ∨
    ∃ i, i<n ∧ f i 0 = true ∧ scan f n = some (i,0) := by
  induction n with
  | zero => left; simp [scan]
  | succ n ih =>
    rw [scan];split
    · right; exact ⟨n,by omega,by assumption,rfl⟩
    · rename_i neg
      rcases ih with ⟨h,e⟩ | ⟨i,l,m,t⟩
      · left;refine ⟨?_,e⟩;intro i a
        by_cases k : i=n
        · subst i; simpa using neg
        · exact h i (by omega)
      · exact Or.inr ⟨i,by omega,m,t⟩

theorem findOk (f : Nat → Nat → Bool) (v n : Nat) :
    (∀ i z, i<n → z<v → f i z = false) ∨
    ∃ i z, i<n ∧ z<v ∧ f i z = true ∧ findCell f v n = some (i,z) := by
  induction n with
  | zero => left;simp
  | succ n ih =>
    rcases scanOk (fun z _ => f n z) v with ⟨h,e⟩ | ⟨z,l,m,t⟩
    · rcases ih with g | ⟨i,z,a,b,c,d⟩
      · left; intro i z a b
        by_cases k : i=n
        · subst i;exact h z b
        · exact g i z (by omega) b
      · right;exact ⟨i,z,by omega,b,c,by rw [findCell,e];exact d⟩
    · right; exact ⟨n,z,by omega,l,m,by rw [findCell,t]⟩

def readAt (b : Box) (r address : Nat) :=
  findCell (fun i z => decide (b.cell i z / r = address)) b.v b.T

theorem readOk (b : Box) {i z : Nat} (a : i<b.T) (h : z<b.v) (r : Nat) :
    ∃ y w, w<b.v ∧ b.cell y w / r = b.cell i z / r ∧
      readAt b r (b.cell i z / r) = some (y,w) := by
  rcases findOk (fun y w => decide (b.cell y w/r=b.cell i z/r)) b.v b.T with bad|⟨y,w,_,l,m,e⟩
  · have := bad i z a h;simp at this
  · exact ⟨y,w,l,of_decide_eq_true m,e⟩

def obs (path : Nat → Nat) (j i : Nat) :=
  (s.carry cap path j*(s.B cap j).R + s.packet cap path j) / s.r.n i (s.cut cap (j+1))

theorem decoded {path : Nat → Nat} (ok : s.Valid cap path) (j : Nat) :
    readAt (s.B cap j) 1
      (s.carry cap path j * (s.B cap j).R + s.packet cap path j) =
        some (path j,s.carry cap path (j+1)) := by
  let b := s.B cap j
  have h := s.chainOK cap ok j
  obtain ⟨y,w,l,m,e⟩ := readOk b (ok j) h 1
  simp only [Nat.div_one] at m e
  obtain ⟨rfl',rfl''⟩ := b.inject l h m
  rw [rfl',rfl''] at e
  exact e

theorem onTime {path : Nat → Nat} (ok : s.Valid cap path) (j i : Nat)
    (lo : s.cut cap j < i) (hi : i < s.cut cap (j+1)) :
    let endpt := s.cut cap (j+1)
    ∃ y w, readAt (s.B cap j) (s.r.n i endpt) (s.obs cap path j i) = some (y,w)
      ∧ y / s.t.n i endpt = path j / s.t.n i endpt := by
  let b := s.B cap j
  let c := s.cut cap (j+1)
  have h := s.chainOK cap ok j
  obtain ⟨y,w,l,m,e⟩ := readOk b (ok j) h (s.r.n i c)
  have mem : (s.t.n i c,s.r.n i c) ∈ b.l := by
    apply s.gridMem (s.cut cap j) c i (len (s.state cap j)) lo
    change i < stop (s.state cap j) at hi
    unfold stop at hi
    unfold cut;omega
  exact ⟨y,w,e,b.deadline l h mem (s.r.pos _ _) m⟩

theorem observable (path : Nat → Nat) (j i : Nat)
    (lo : s.cut cap j ≤ i) (hi : i ≤ s.cut cap (j+1)) :
    s.obs cap path j i =
    s.carry cap path j*s.r.n (s.cut cap j) i +
      s.packet cap path j / s.r.n i (s.cut cap (j+1)) := by
  unfold obs
  have eq : (s.B cap j).R = s.r.n (s.cut cap j) i*s.r.n i (s.cut cap (j+1)) :=
    s.r.chain _ _ _ lo hi
  rw [eq,← Nat.mul_assoc,Nat.add_comm,Nat.add_mul_div_right _ _ (s.r.pos _ _),Nat.add_comm]

theorem covers (n : Nat) : ∃ j, j≤n ∧ s.cut cap j ≤ n ∧ n < s.cut cap (j+1) := by
  induction n with
  | zero => exact ⟨0,by decide,Nat.le_refl _,s.forward cap 0⟩
  | succ n ih =>
    obtain ⟨j,a,b,c⟩ := ih
    by_cases d : n+1 < s.cut cap (j+1)
    · exact ⟨j,by omega,by omega,d⟩
    · have := s.forward cap (j+1)
      exact ⟨j+1,by omega,by omega,by omega⟩

end System

def span (r : Nat) (rp : 0<r) (f : Nat → Nat) (mono : ∀ i j, i≤j → f i ≤ f j) : Span where
  n i j := r^(f j-f i)
  pos := fun i j => Nat.pow_pos rp
  one := fun i => by simp
  chain := by
    intro i j k h l
    have := mono i j h
    have := mono j k l
    rw [← Nat.pow_add];congr 1;omega

def tri : Nat → Nat
  | 0 => 0
  | i+1 => if 3*3^tri i ≤ 2^(i+1) then tri i+1 else tri i

theorem band (i : Nat) : 3^tri i ≤ 2^i ∧ 2^i < 3*3^tri i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tri];split
    · rw [Nat.pow_succ 3];rw [Nat.pow_succ 2] at *;omega
    · rw [Nat.pow_succ 2] at *;omega

theorem monoTri (i j : Nat) (h : i≤j) : tri i ≤ tri j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [tri];split <;> omega

def binaryTernary (d : Nat → Nat) (md : ∀ i j, i≤j → d i ≤ d j)
    (N K : Nat) (np : 0<N) (kp : 0<K) : System where
  t := span 3 (by decide) tri monoTri
  r := span 2 (by decide) d md
  N := N
  K := K
  np := np
  kp := kp
  fuel _ m := 3*m
  large := by
    intro a m
    let b := a+1+3*m
    change m ≤ 3^(tri b-tri a)
    have h : a≤b := by unfold b;omega
    have l : 3*m*3^tri a ≤ 2^b := by
      rw [show b = (3*m+1)+a by unfold b;omega,Nat.pow_add]
      exact Nat.mul_le_mul (by have : 3*m+1 < 2^(3*m+1) := Nat.lt_two_pow_self;omega) (band a).1
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<3) : 0<3^tri a)
    rw [Nat.mul_assoc 3 (3^(tri b-tri a)) (3^tri a),Nat.pow_sub_mul_pow 3 (monoTri a b h)]
    exact Nat.le_trans l (Nat.le_of_lt (band b).2)

#print axioms nextBudget
#print axioms System.step
#print axioms System.finiteUse
#print axioms System.wireBounds
#print axioms System.onTime
#print axioms System.decoded
#print axioms System.observable
#print axioms System.covers
#print axioms binaryTernary
end Wire

namespace Wire.System
variable (s : System) (cap : s.reserve)

-- Decoder memory formed from the preamble and the actual wire alone.
def replay (pre : Nat) (wire : Nat → Nat) : Nat → Nat
  | 0 => pre
  | j+1 =>
    let b := s.B cap j
    let addr := replay pre wire j*b.R + wire j
    match readAt b 1 addr with
    | none => 0
    | some (_,z) => z

def decode (pre : Nat) (wire : Nat → Nat) (j i : Nat) :=
  let r := s.r.n i (s.cut cap (j+1))
  let addr := s.replay cap pre wire j * s.r.n (s.cut cap j) i + wire j/r
  match readAt (s.B cap j) r addr with
  | none => 0
  | some (y,_) => y/s.t.n i (s.cut cap (j+1))

theorem replays {p : Nat → Nat} (ok : s.Valid cap p) (j : Nat) :
    s.replay cap (s.carry cap p 0) (s.packet cap p) j = s.carry cap p j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [replay,ih,s.decoded cap ok j]

theorem recover {p : Nat → Nat} (ok : s.Valid cap p) (j i : Nat)
    (lo : s.cut cap j < i) (hi : i ≤ s.cut cap (j+1)) :
    s.decode cap (s.carry cap p 0) (s.packet cap p) j i =
      p j / s.t.n i (s.cut cap (j+1)) := by
  unfold decode
  simp only [s.replays cap ok,← s.observable cap p j i (Nat.le_of_lt lo) hi]
  rcases Nat.eq_or_lt_of_le hi with e|lt
  · subst i
    simp only [obs,s.r.one,Nat.div_one,s.decoded cap ok j]
  · obtain ⟨y,w,e,h⟩ := s.onTime cap ok j i lo lt
    simp only [e];exact h

theorem selector {p : Nat → Nat} (ok : s.Valid cap p) :
    (s.carry cap p 0 < s.K) ∧
    (∀ j, s.packet cap p j < s.r.n (s.cut cap j) (s.cut cap (j+1))) ∧
    (∀ n, ∃ j, j ≤ n ∧ s.cut cap j ≤ n ∧ n < s.cut cap (j+1) ∧
      s.decode cap (s.carry cap p 0) (s.packet cap p) j (n+1) =
      p j / s.t.n (n+1) (s.cut cap (j+1))) := by
  refine ⟨(s.wireBounds cap ok).1,(s.wireBounds cap ok).2,?_⟩
  intro n
  obtain ⟨j,a,b,c⟩ := s.covers cap n
  exact ⟨j,a,b,c,s.recover cap ok j _ (by omega) c⟩
#print axioms selector
end Wire.System

namespace Wire
def demo := binaryTernary (fun i => 2*i) (by intros;omega) 1 2 (by decide) (by decide)
theorem demoBound (i : Nat) : demo.F i + 2^i ≤ demo.D i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : demo.P (i+1) ≤ 2^(i+1) := by
      simpa [System.P,demo,binaryTernary,span,show tri 0=0 by rfl] using (band (i+1)).1
    have r : demo.r.n i (i+1) = 4 := by
      change 2^(2*(i+1)-2*i)=4
      rw [show 2*(i+1)-2*i=2 by omega]
    have d : demo.D (i+1)=demo.D i*4 := by
      unfold System.D
      rw [demo.r.chain 0 i (i+1) (by omega) (by omega),r]
    rw [System.F,r,d]
    rw [Nat.pow_succ] at h ⊢
    omega
theorem demoCap : demo.reserve := by
  intro i
  rw [show demo.H=1 by decide,Nat.one_mul]
  exact Nat.le_trans (Nat.le_add_right _ _) (demoBound i)

def sample (j : Nat) := if j=0 then 7 else 0
#eval (demo.cut demoCap 1, demo.carry demoCap sample 0, demo.packet demoCap sample 0)
#eval (List.range (demo.cut demoCap 1)).map (fun n =>
  demo.decode demoCap (demo.carry demoCap sample 0) (demo.packet demoCap sample) 0 (n+1))
#print axioms demoCap
end Wire

namespace Wire.System
-- Intermediate packet prefixes are consistent when later bits arrive.
theorem splitPrefix (s : System) (i j b code : Nat) (h : i ≤ j) (g : j ≤ b) :
    code / s.r.n j b / s.r.n i j = code / s.r.n i b := by
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm,s.r.chain i j b h g]

-- Explicit finite sum with common denominator D(b).
def mass (s : System) (b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => mass s b i + s.P (i+1)*s.r.n (i+1) b

theorem massEq (s : System) (b n : Nat) (h : n≤b) :
    s.mass b n = s.F n*s.r.n n b := by
  induction n with
  | zero => simp [mass,F]
  | succ n ih =>
    rw [mass,ih (by omega),F,Nat.add_mul,Nat.mul_assoc,
       ← s.r.chain n (n+1) b (by omega) h]

theorem reserveIff (s : System) :
    s.reserve ↔ ∀ b, s.mass b b + s.D b ≤ s.N*s.K*s.D b := by
  have m : ∀ b, s.mass b b = s.F b := by
    intro b
    rw [s.massEq b b (by omega), s.r.one,Nat.mul_one]
  have k := Nat.mul_pos s.np s.kp
  constructor
  · intro h b
    have g := h b
    have t := Nat.mul_le_mul_right (s.D b) (show 1 ≤ s.N*s.K by omega)
    unfold H at g
    rw [Nat.sub_mul,Nat.one_mul] at g
    rw [m];simp only [Nat.one_mul] at t;omega
  · intro h b
    have g := h b
    rw [m] at g
    unfold H;rw [Nat.sub_mul,Nat.one_mul];omega
#print axioms splitPrefix
#print axioms reserveIff
end Wire.System
