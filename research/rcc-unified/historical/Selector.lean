import Block
namespace Challenge.Selector
open Challenge.Cuts Challenge.Block
open RCC16 (Stream Mono)
open RCC17 (Path)
open RCC18.Time (inc)
open RCC18.Raw (Sent radix recordAt Timely)

/- Explicit primitive-recursive search bounds, not efficient bounds. -/
def findHole (d : Stream) (k s : Nat) : Nat → Nat
 | 0 => s
 | n+1 => if RCC14.Deadline.oddFan (s+n+1) * slots d k (s+n+1+1)
      < W d (s+n+1) (s+n+1+1)*slots d k (s+n+1) then s+n+1 else findHole d k s n
def low (d : Stream) (k i : Nat) := i+3*(2^d i*k)
def hole (d : Stream) (k a : Nat) :=
  let s := low d k a
  findHole d k s (3*slots d k s)
def cut (d : Stream) (k : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => low d k (hole d k (cut d k n)+1)
def H (d k n) := hole d k (cut d k n)
variable {d : Stream} {k s n i : Nat}

theorem found (p : ∃ j, s≤j ∧ j≤s+n ∧ gap d k j) :
    s≤findHole d k s n ∧ gap d k (findHole d k s n) := by
  induction n with
  | zero =>
    obtain ⟨j,l,h,e⟩ := p
    rw [show j=s by omega] at e;exact ⟨Nat.le_refl _,e⟩
  | succ n ih =>
    rw [findHole]
    split
    · rename_i h; exact ⟨by omega,h⟩
    · rename_i h
      obtain ⟨j,l,r,e⟩ := p
      have nn : j≠s+n+1 := by intro q;rw [q] at e;exact h e
      exact ih ⟨j,l,by omega,e⟩

def Ready (d : Stream) (k : Nat) :=
  Mono d ∧ d 0=0 ∧ ∀ i, 0<slots d k i
theorem cuts (v : Ready d k) (n : Nat) :
    Cut d k (cut d k n) (H d k n) (cut d k (n+1)) := by
  let s := low d k (cut d k n)
  obtain ⟨h,l,p,e⟩ := spare v.1 v.2.2 s
  have c : s ≤ H d k n ∧ gap d k (H d k n) :=
    found (n:=3*slots d k s) ⟨h,l,by omega,e⟩
  have w := c.1
  unfold s low at w
  have t : cut d k (n+1) = low d k (H d k n+1) := rfl
  rw [t];unfold low
  exact ⟨by omega,by omega,narrow v.1 v.2.1 _ _ (by omega),c.2,narrow v.1 v.2.1 _ _ (by omega)⟩
theorem advance (v : Ready d k) (n : Nat) : cut d k n<cut d k (n+1) :=
  Nat.lt_of_le_of_lt (cuts v n).left (cuts v n).right
theorem order (v : Ready d k) (n m : Nat) (le : n≤m) : cut d k n≤cut d k m := by
  induction m with
  | zero => simp [show n=0 by omega]
  | succ j ih =>
    by_cases e : n=j+1
    · exact Nat.le_of_eq (congrArg _ e)
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (advance v j))
def owner (d : Stream) (k i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if cut d k (n+1)≤i then n+1 else owner d k i n
theorem assigned (v : Ready d k) (i : Nat) :
    cut d k (owner d k i i)≤i ∧ i<cut d k (owner d k i i+1) := by
  have p (m : Nat) (le : i<cut d k (m+1)) :
      cut d k (owner d k i m)≤i ∧ i<cut d k (owner d k i m+1) := by
    induction m with
    | zero => exact ⟨Nat.zero_le _,le⟩
    | succ j ih =>
      rw [owner];split
      · rename_i h;exact ⟨h,le⟩
      · exact ih (by omega)
  have lt (m : Nat) : m≤cut d k m := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ j ih => have := advance v j;omega
  exact p _ (lt (i+1))
theorem which (v : Ready d k) (l : cut d k n≤i) (u : i<cut d k (n+1)) :
    owner d k i i=n := by
  have t := assigned v i
  rcases Nat.lt_trichotomy (owner d k i i) n with e|e|e
  · exact False.elim (Nat.not_le_of_lt t.2 (Nat.le_trans (order v _ _ e) l))
  · exact e
  · exact False.elim (Nat.not_le_of_lt u (Nat.le_trans (order v _ _ e) t.1))

def base (d k n x) := start d k (cut d k n) (H d k n) (cut d k (n+1)) x
def chunk (d k n) := W d (cut d k n) (cut d k (n+1))
def incoming (d k n x) := base d k n x / chunk d k n - A d k x (cut d k n)
def atBlock (d k n x) := base d k n x + incoming d k (n+1) x
theorem port (v : Ready d k) (n : Nat) (x : Path) :
    incoming d k n x < slots d k (cut d k n) ∧
    base d k n x / chunk d k n=A d k x (cut d k n)+incoming d k n x := by
  have p : box (base d k n x) (slots d k (cut d k (n+1))) (base d k n x) :=
    ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (v.2.2 _)⟩
  have q := received v.1 (cuts v n) p (cuts v n).left
  change box _ _ (base d k n x / chunk d k n) at q
  unfold box at q
  unfold incoming;omega
theorem fits (v : Ready d k) (n : Nat) (x : Path) :
    box (base d k n x) (slots d k (cut d k (n+1))) (atBlock d k n x) :=
  ⟨Nat.le_add_right ..,Nat.add_lt_add_left (port v (n+1) x).1 _⟩
theorem bridge (v : Ready d k) (n : Nat) (x : Path) :
    atBlock d k n x/chunk d k n = A d k x (cut d k n) + incoming d k n x :=
  (fixed v.1 (cuts v n) (fits v n x)).trans (port v n x).2
theorem sameA {x y : Path} (p : matchAt x y n) : A d k x n=A d k y n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [A,A,p _ (Nat.lt_succ_self _),ih (fun i h => p i (by omega))]
theorem sameBase (v : Ready d k) (n : Nat) {x y : Path}
    (p : matchAt x y (cut d k (n+1))) : base d k n x=base d k n y := by
  have h := (cuts v n).right
  have a : A d k x (H d k n)=A d k y (H d k n) := sameA (fun i l => p i (by omega))
  unfold base start mark peak
  rw [a,sameA (d:=d) (k:=k) p]

def initTag (v : Ready d k) (x : Path) : Fin k := ⟨incoming d k 0 x,(port v 0 x).1⟩
def wire (d : Stream) (k : Nat) (x : Path) : Sent (inc d) :=
  fun i => ⟨(atBlock d k (owner d k i i) x / W d (i+1) (cut d k (owner d k i i+1))) %
    radix (inc d) i, Nat.mod_lt _ (RCC18.Raw.radixPos ..)⟩

theorem digit {x y : Path} (v : Ready d k) (l : cut d k n≤i) (u : i<cut d k (n+1))
    (eq : atBlock d k n x / W d i (cut d k (n+1)) = atBlock d k n y / W d i (cut d k (n+1)))
    (p : wire d k x i = wire d k y i) :
    atBlock d k n x / W d (i+1) (cut d k (n+1)) =
      atBlock d k n y / W d (i+1) (cut d k (n+1)) := by
  have m := congrArg Fin.val p
  unfold wire at m
  dsimp only at m
  rw [which v l u] at m
  rw [compose v.1 (Nat.le_succ i) u,compose v.1 (Nat.le_succ i) u] at eq
  let r := radix (inc d) i
  let X := atBlock d k n x / W d (i+1) (cut d k (n+1))
  let Y := atBlock d k n y / W d (i+1) (cut d k (n+1))
  change X % r = Y % r at m
  change X / r = Y / r at eq
  exact (Nat.mod_add_div X r).symm.trans (by rw [m,eq,Nat.mod_add_div])

theorem localBase (v : Ready d k) (n : Nat) {x y : Path}
    (e : atBlock d k n x=atBlock d k n y) :
    A d k x (cut d k (n+1)) + incoming d k (n+1) x =
      A d k y (cut d k (n+1)) + incoming d k (n+1) y := by
  have f := timely v.1 (cuts v n) (fits v n x) (fits v n y) (Nat.le_refl _) (by rw [e])
  unfold atBlock at e
  rw [sameBase v n f] at e
  rw [sameA (d:=d) (k:=k) f,Nat.add_left_cancel e]

theorem segment {x y : Path} (v : Ready d k) (l : cut d k n≤i) (u : i≤cut d k (n+1))
    (e : A d k x (cut d k n)+incoming d k n x=A d k y (cut d k n)+incoming d k n y)
    (eq : ∀ j,j<i → wire d k x j=wire d k y j) :
    atBlock d k n x / W d i (cut d k (n+1)) =
      atBlock d k n y / W d i (cut d k (n+1)) := by
  induction i with
  | zero =>
    have t := (bridge v n x).trans (e.trans (bridge v n y).symm)
    unfold chunk at t
    rwa [show cut d k n=0 by omega] at t
  | succ i ih =>
    by_cases a : cut d k n=i+1
    · have t := (bridge v n x).trans (e.trans (bridge v n y).symm)
      unfold chunk at t
      rwa [a] at t
    exact digit v (by omega) u (ih (by omega) (by omega) (fun j h => eq j (by omega)))
      (eq i (Nat.lt_succ_self _))

theorem chain {x y : Path} (v : Ready d k) (n : Nat) (z : initTag v x=initTag v y)
    (eq : ∀ j, j<cut d k n → wire d k x j = wire d k y j) :
    A d k x (cut d k n)+incoming d k n x=A d k y (cut d k n)+incoming d k n y := by
  induction n with
  | zero => exact congrArg (fun t => 0+t) (congrArg Fin.val z)
  | succ n ih =>
    have lt := advance v n
    have e := ih (fun j p => eq j (by omega))
    have f := segment v (Nat.le_of_lt lt) (Nat.le_refl _) e eq
    simp only [W,Nat.sub_self,Nat.pow_zero,Nat.div_one] at f
    exact localBase v n f

theorem exactK (v : Ready d k) (N : Nat) :
    Timely id (initTag v) (wire d k) N := by
  intro i _ x y eq
  let n := owner d k i i
  have a : cut d k n≤i ∧ i<cut d k (n+1) := assigned v i
  have z : initTag v x=initTag v y := congrArg Prod.fst eq
  have m : ∀ j,j<i+1 → wire d k x j=wire d k y j :=
    fun j l => congrFun (congrArg Prod.snd eq) ⟨j,l⟩
  have g := chain v n z (fun j l => m j (by omega))
  have e := segment v (by omega) a.2 g m
  exact timely v.1 (cuts v n) (fits v n x) (fits v n y) a.2 e i (Nat.lt_succ_self _)

theorem localPort (v : Ready d k) (n : Nat) {x y : Path}
    (f : matchAt x y (cut d k (n+1))) : incoming d k n x=incoming d k n y := by
  unfold incoming
  have t : matchAt x y (cut d k n) :=
    fun i p => f i (Nat.lt_trans p (advance v n))
  rw [sameBase v n f,sameA (d:=d) (k:=k) t]
theorem modulus (v : Ready d k) (i : Nat) {x y : Path}
    (m : matchAt x y (cut d k (owner d k i i + 2))) : wire d k x i=wire d k y i := by
  let n := owner d k i i
  have s : matchAt x y (cut d k (n+1)) := fun j p => m j (Nat.lt_trans p (advance v (n+1)))
  have e : atBlock d k n x=atBlock d k n y := by
    unfold atBlock;rw [sameBase v n s,localPort v (n+1) m]
  apply Fin.ext; simp only [wire]
  unfold n at e;rw [e]


theorem fromReleased (md : Mono d) (z : d 0=0)
    (u : RCC18.Raw.Delivery id (id : Path → Path) (inc d) 1 k (fun _ => True)) :
    Ready d k :=
  ⟨md,z,((RCC18.Raw.packetCost _ _ (fun x => ⟨x,rfl⟩) _ _ _).mp u).2⟩

theorem selector (md : Mono d) (z : d 0=0)
    (u : RCC18.Raw.Delivery id (id : Path → Path) (inc d) 1 k (fun _ => True)) :
    ∃ e : Path → Fin k, (∀ N, Timely id e (wire d k) N) ∧
       (∀ x y, matchAt x y (cut d k 1) → e x=e y) ∧
       ∀ i x y, matchAt x y (cut d k (owner d k i i+2)) → wire d k x i=wire d k y i := by
  have r := fromReleased md z u
  exact ⟨initTag r,exactK r,fun _ _ t => Fin.ext (localPort r 0 t),fun i _ _ => modulus r i⟩

end Challenge.Selector

#print axioms Challenge.Selector.found
#print axioms Challenge.Selector.cuts
#print axioms Challenge.Selector.advance
#print axioms Challenge.Selector.order
#print axioms Challenge.Selector.assigned
#print axioms Challenge.Selector.which
#print axioms Challenge.Selector.port
#print axioms Challenge.Selector.fits
#print axioms Challenge.Selector.bridge
#print axioms Challenge.Selector.sameA
#print axioms Challenge.Selector.sameBase
#print axioms Challenge.Selector.digit
#print axioms Challenge.Selector.localBase
#print axioms Challenge.Selector.segment
#print axioms Challenge.Selector.chain
#print axioms Challenge.Selector.exactK
#print axioms Challenge.Selector.localPort
#print axioms Challenge.Selector.modulus
#print axioms Challenge.Selector.fromReleased
#print axioms Challenge.Selector.selector
