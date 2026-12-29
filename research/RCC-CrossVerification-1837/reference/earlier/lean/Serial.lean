/-
Standalone Lean 4.19. No imports beyond the implicit prelude.
Exact lower cuts against history-dependent invalidation. Time is wall time,
not rounds. Only durable transitions earn reward. See ../FEEDBACK.md.
-/
namespace Challenge.Serial

structure Config where
  m : Nat       -- speculative slots, after reserving checkpoint and checker space
  c : Nat       -- clean batches guaranteed immediately after failure
  a : Nat       -- proposal work per rewrite
  b : Nat       -- verification and promotion work per inspected rewrite
  h : Nat       -- batch overhead
  r : Nat       -- rollback work
  g : Nat       -- reclamation work per discarded slot
  capacity : 0 < m
  proposer : 0 < a
  verifier : 0 < b

def unitTime (d : Config) := d.a + d.b
def clean (d : Config) (k : Nat) := d.h + unitTime d * k
def rewind (d : Config) (k j : Nat) :=
  d.h + d.a*k + d.b*(j+1) + d.r + d.g*(k-j)
def repair (d : Config) (z : Nat) := d.c*d.h + unitTime d*z
def limit (d : Config) := d.c*d.m
def worst (d : Config) (k : Nat) := rewind d k 0 + repair d (limit d)

-- A contingent plan: its recovery choice can depend on the first bad index.
-- The z clean rewrites in c recovery batches are pooled; all are guaranteed.
structure Plan (d : Config) where
  k : Nat
  pos : 0 < k
  fits : k ≤ d.m
  recover : Nat → Nat
  minSize : ∀ j, d.c ≤ recover j
  maxSize : ∀ j, recover j ≤ limit d

structure Block where
  width : Nat
  position : Nat
  recovered : Nat
  ticks : Nat
  gain : Nat

abbrev Strategy (d : Config) := List Block → Plan d
abbrev Attack (d : Config) := List Block → Plan d → Nat

variable {d : Config}

def resolve (x : Plan d) (j : Nat) : Block :=
  if j < x.k then
    ⟨x.k,j,x.recover j,rewind d x.k j + repair d (x.recover j),j+x.recover j⟩
  else
    ⟨x.k,x.k,0,clean d x.k,x.k⟩

def next (s : Strategy d) (e : Attack d) (l : List Block) : Block :=
  resolve (s l) (e l (s l))

def history (s : Strategy d) (e : Attack d) : Nat → List Block
  | 0 => []
  | i+1 =>
    let past := history s e i
    next s e past :: past

def play (s : Strategy d) (e : Attack d) (i : Nat) :=
  next s e (history s e i)

def cap (d : Config) :=
  clean d d.m + (d.h + d.a*d.m + d.b*d.m + d.r + d.g*d.m) + repair d (limit d)

theorem duration (x : Plan d) (j : Nat) :
    0 < (resolve x j).ticks ∧ (resolve x j).ticks ≤ cap d := by
  have h₁ := x.pos
  have h₂ := x.fits
  have h₃ := d.proposer
  have h₄ : 0 < unitTime d := by unfold unitTime; omega
  unfold cap resolve
  split
  · rename_i lt
    have a := Nat.mul_le_mul_left d.a h₂
    have b := Nat.mul_le_mul_left d.b (show j+1 ≤ d.m by omega)
    have g := Nat.mul_le_mul_left d.g (show x.k-j ≤ d.m by omega)
    have z := Nat.mul_le_mul_left (unitTime d) (x.maxSize j)
    have t := Nat.mul_pos h₃ h₁
    simp only [rewind,repair]
    omega
  · have u := Nat.mul_le_mul_left (unitTime d) h₂
    have t := Nat.mul_pos h₄ h₁
    simp only [clean]
    omega

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

def time (w : Nat → Block) := total (fun i => (w i).ticks)
def gain (w : Nat → Block) := total (fun i => (w i).gain)

theorem span (w : Nat → Block) (D : Nat)
    (ok : ∀ i, 0 < (w i).ticks ∧ (w i).ticks ≤ D) (i : Nat) :
    i ≤ time w i ∧ time w i ≤ D*i := by
  induction i with
  | zero => simp [time,total]
  | succ i ih =>
    have := ok i
    unfold time at *
    rw [total,Nat.mul_succ]
    omega

-- Compute the actual completed-round index at wall tick t by advancing
-- exactly once when a round ends. No certificate for the future is needed.
def index (w : Nat → Block) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let i := index w t
    if time w (i+1) ≤ t+1 then i+1 else i

theorem align (w : Nat → Block) (ok : ∀ i, 0 < (w i).ticks) (t : Nat) :
    time w (index w t) ≤ t ∧ t < time w (index w t + 1) := by
  induction t with
  | zero =>
    change 0 ≤ 0 ∧ 0 < 0 + (w 0).ticks
    simpa using ok 0
  | succ t ih =>
    rw [index]
    split
    · rename_i hit
      refine ⟨hit,?_⟩
      have := ok (index w t + 1)
      have eq : time w (index w t+1+1) =
          time w (index w t+1) + (w (index w t+1)).ticks := rfl
      omega
    · omega

theorem endpoint (w : Nat → Block) (ok : ∀ i, 0 < (w i).ticks) (i : Nat) :
    index w (time w i) = i := by
  have inc (i j : Nat) (le : i ≤ j) : time w i ≤ time w j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  have a := align w ok (time w i)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro h
    have b := inc (i+1) _ h
    have c := ok i
    have f : time w (i+1) = time w i + (w i).ticks := rfl
    omega
  · apply Nat.le_of_not_lt
    intro h
    have := inc (index w (time w i)+1) _ h
    omega

def clock (w : Nat → Block) (t : Nat) := gain w (index w t)

-- Same rational liminf convention as RCC18.Resource.Sustains.
def Sustains (N : Nat → Nat) (p q : Nat) :=
  ∀ k : Nat, ∃ T : Nat, ∀ t, T ≤ t → p*t*k ≤ q*N t*k + t

def Wins (d : Config) (p q : Nat) :=
  ∃ s : Strategy d, ∀ e : Attack d, Sustains (clock (play s e)) p q

theorem nonnegative (w : Nat → Block) (D p q : Nat)
    (ok : ∀ i, 0 < (w i).ticks ∧ (w i).ticks ≤ D)
    (good : ∀ i, p*(w i).ticks ≤ q*(w i).gain) :
    Sustains (clock w) p q := by
  have aux (i : Nat) : p*time w i ≤ q*gain w i := by
    induction i with
    | zero => simp [time,gain,total]
    | succ i ih =>
      unfold time gain at *
      rw [total,total.eq_2 (fun j => (w j).gain),Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add ih (good i)
  refine fun k => ⟨p*D*k,fun t large => ?_⟩
  have h := (align w (fun i => (ok i).1) t).2
  have he : time w (index w t+1) = time w (index w t) + (w (index w t)).ticks := rfl
  have du := (ok (index w t)).2
  have b := Nat.mul_le_mul_left p (show t ≤ time w (index w t) + D by omega)
  rw [Nat.mul_add] at b
  have c := Nat.mul_le_mul_right k
    (Nat.le_trans b (Nat.add_le_add_right (aux (index w t)) (p*D)))
  rw [Nat.add_mul] at c
  unfold clock
  omega

theorem strictDefeat (w : Nat → Block) (D p q : Nat)
    (ok : ∀ i, 0 < (w i).ticks ∧ (w i).ticks ≤ D)
    (bad : ∀ i, q*(w i).gain < p*(w i).ticks) :
    ¬Sustains (clock w) p q := by
  have aux (i : Nat) : q*gain w i + i ≤ p*time w i := by
    induction i with
    | zero => simp [time,gain,total]
    | succ i ih =>
      have := bad i
      unfold time gain at *
      rw [total,total.eq_2 (fun j => (w j).ticks),Nat.mul_add,Nat.mul_add]
      omega
  intro yes
  obtain ⟨T,cut⟩ := yes (D+1)
  let i := T+1
  have h := span w D ok i
  have b := cut (time w i) (by unfold i at *;omega)
  rw [clock,endpoint w (fun j => (ok j).1)] at b
  have c := Nat.mul_le_mul_right (D+1) (aux i)
  rw [Nat.add_mul,Nat.mul_comm i (D+1),Nat.succ_mul] at c
  unfold i at *
  omega

-- Each clean or failed round must cover the target cut at the chosen width.
def Feasible (d : Config) (p q k : Nat) :=
  0 < k ∧ k ≤ d.m ∧ p * clean d k ≤ q*k ∧ p * worst d k ≤ q * limit d

def fullRepair (d : Config) (k : Nat) (pos : 0 < k) (fit : k ≤ d.m) : Plan d :=
  ⟨k,pos,fit,fun _ => limit d,fun _ => Nat.le_mul_of_pos_right _ d.capacity,
    fun _ => Nat.le_refl _⟩

theorem stationary (d : Config) (p q k : Nat) (ok : Feasible d p q k) :
    ∀ e : Attack d, Sustains (clock
      (play (fun _ => fullRepair d k ok.1 ok.2.1) e)) p q := by
  have pass := ok.2.2.1
  have fail := ok.2.2.2
  have slope : p * unitTime d ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ ok.1
    unfold clean at pass
    rw [Nat.mul_add,←Nat.mul_assoc] at pass
    omega
  have sv : p*d.b ≤ q := by
    apply Nat.le_trans _ slope
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have works (j : Nat) :
      let out := resolve (fullRepair d k ok.1 ok.2.1) j
      p*out.ticks ≤ q*out.gain := by
    simp only [resolve,fullRepair]
    split
    · have g := Nat.mul_le_mul_left d.g (Nat.sub_le k j)
      have x : rewind d k j + repair d (limit d) ≤ worst d k + d.b*j := by
        unfold worst rewind
        rw [Nat.mul_succ]
        simp only [Nat.sub_zero,Nat.zero_add,Nat.mul_one]
        omega
      have b := Nat.mul_le_mul_left p x
      rw [Nat.mul_add p (worst d k),←Nat.mul_assoc p d.b] at b
      change p * (rewind d k j + repair d (limit d)) ≤ q * (j + limit d)
      rw [Nat.mul_add q j]
      have := Nat.mul_le_mul_right j sv
      omega
    · exact pass
  intro e
  apply nonnegative _ (cap d)
  · intro i
    exact duration _ _
  · intro i
    exact works _

-- If even one recovery length could pass the first-ancestor failure cut,
-- extending it to the full c*m would also pass.
theorem extend (d : Config) (p q k z : Nat) (lo : 0 < k) (bound : z ≤ limit d)
    (h : p * (rewind d k 0 + repair d z) ≤ q*z) : p * worst d k ≤ q * limit d := by
  by_cases trivial : p = 0
  · simp [trivial]
  have pos : 0 < rewind d k 0 := by
    have := Nat.mul_pos d.proposer lo
    unfold rewind
    omega
  have nonzero : 0 < z := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero trivial)
      (show 0 < rewind d k 0 + repair d z by omega)
    apply Nat.pos_of_ne_zero; intro z0
    rw [z0] at h this; rw [Nat.mul_zero] at h
    omega
  have slope : p * unitTime d ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ nonzero
    unfold repair at h
    rw [Nat.mul_add p, Nat.mul_add p, ←Nat.mul_assoc p (unitTime d)] at h
    omega
  have a := Nat.mul_le_mul_right (limit d-z) slope
  rw [Nat.mul_assoc] at a
  have expand : worst d k =
      (rewind d k 0 + repair d z) + unitTime d * (limit d-z) := by
    unfold worst repair
    rw [Nat.add_assoc,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le bound]
  rw [expand,Nat.mul_add]
  have rhs := Nat.add_le_add h a
  rw [←Nat.mul_add q,Nat.add_sub_of_le bound] at rhs
  exact rhs

def foil (p q : Nat) : Attack d :=
  fun _ x => if p * clean d x.k ≤ q*x.k then 0 else x.k

theorem obstruction (d : Config) (p q : Nat) (no : ¬∃ k, Feasible d p q k)
    (s : Strategy d) : ¬Sustains (clock (play s (foil p q))) p q := by
  have bad (l : List Block) (x : Plan d) :
      q * (resolve x (foil p q l x)).gain < p * (resolve x (foil p q l x)).ticks := by
    unfold foil
    split
    · rename_i hc
      simp only [resolve,if_pos x.pos,Nat.zero_add]
      exact Nat.lt_of_not_le (fun h => no ⟨x.k,x.pos,x.fits,hc,
        extend d p q x.k (x.recover 0) x.pos (x.maxSize 0) h⟩)
    · rename_i hc
      simp only [resolve,if_neg (Nat.lt_irrefl x.k)]
      exact Nat.lt_of_not_le hc
  apply strictDefeat _ (cap d)
  · intro i
    exact duration _ _
  · intro i
    exact bad _ _

theorem sharp (d : Config) (p q : Nat) :
    Wins d p q ↔ ∃ k, Feasible d p q k := by
  constructor
  · rintro ⟨s,h⟩
    exact Classical.byContradiction (fun no => obstruction d p q no s (h (foil p q)))
  · rintro ⟨k,h⟩
    exact ⟨_,stationary d p q k h⟩


-- Exact inverse in speculative slots. It excludes storage for durable output.
def surcharge (d : Config) (k : Nat) :=
  d.h + d.b + d.r + d.c*d.h + (d.a+d.g)*k
def reserve (d : Config) (p q : Nat) := q-p*unitTime d
def roundup (n m : Nat) := (n+(m-1))/m
def firstWidth (d : Config) (p q : Nat) :=
  max 1 (roundup (p*d.h) (reserve d p q))
def minSlots (d : Config) (p q : Nat) :=
  let k := firstWidth d p q
  max k (roundup (p*surcharge d k) (reserve d p q*d.c))

theorem splitWorst (d : Config) (k : Nat) :
    worst d k = surcharge d k + unitTime d * limit d := by
  simp [worst,surcharge,rewind,repair,Nat.add_mul]
  omega

theorem necessary (d : Config) (p q : Nat) (pos : 0 < p) (ok : Wins d p q) :
    p * unitTime d < q ∧ 0 < d.c := by
  obtain ⟨k,_,_,_,h⟩ := (sharp _ _ _).mp ok
  rw [splitWorst,Nat.mul_add,←Nat.mul_assoc p (unitTime d)] at h
  have v := d.verifier
  have z := Nat.mul_pos pos (show 0 < surcharge d k by unfold surcharge;omega)
  constructor
  · apply Nat.lt_of_not_le
    intro b
    have := Nat.mul_le_mul_right (limit d) b
    omega
  · apply Nat.pos_of_ne_zero
    intro bad
    simp [limit,bad] at h
    omega

theorem splitCut (d : Config) (p q k : Nat) (slack : p * unitTime d < q) :
    Feasible d p q k ↔ 0 < k ∧ k ≤ d.m ∧
      p*d.h ≤ reserve d p q*k ∧ p*surcharge d k ≤ reserve d p q*d.c*d.m := by
  have aux (u n : Nat) : p*(u + unitTime d*n) ≤ q*n ↔ p*u ≤ reserve d p q*n := by
    have eq : p * unitTime d + reserve d p q = q := by unfold reserve;omega
    have y := congrArg (fun x => x*n) eq
    change (p * unitTime d + reserve d p q)*n=q*n at y
    rw [Nat.add_mul] at y
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  unfold Feasible clean
  rw [splitWorst,aux,aux,Nat.mul_assoc (reserve d p q) d.c d.m]
  rfl

theorem ceilCut (n m t : Nat) (pos : 0 < m) :
    roundup n m ≤ t ↔ n ≤ m*t := by
  unfold roundup
  rw [Nat.div_le_iff_le_mul pos,Nat.mul_comm m t]
  omega

theorem inverse (d : Config) (p q : Nat) (pos : 0 < p) :
    Wins d p q ↔ p * unitTime d < q ∧ 0 < d.c ∧ minSlots d p q ≤ d.m := by
  have aux (slack : p * unitTime d < q) (cool : 0 < d.c) :
      Wins d p q ↔ minSlots d p q ≤ d.m := by
    have z : 0 < reserve d p q := by unfold reserve;omega
    have width (w : Nat) : firstWidth d p q ≤ w ↔
        0 < w ∧ p*d.h ≤ reserve d p q*w := by
      unfold firstWidth
      rw [Nat.max_le,ceilCut _ _ _ z]
      omega
    unfold minSlots
    dsimp only
    rw [Nat.max_le,ceilCut _ _ _ (Nat.mul_pos z cool),sharp]
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨lo,hi,a,b⟩ := (splitCut _ _ _ k slack).mp h
      have fit := (width k).mpr ⟨lo,a⟩
      have mono : surcharge d (firstWidth d p q) ≤ surcharge d k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ fit) _
      exact ⟨Nat.le_trans fit hi,Nat.le_trans (Nat.mul_le_mul_left p mono) b⟩
    · rintro ⟨a,b⟩
      have u := (width _).mp (Nat.le_refl _)
      exact ⟨_,(splitCut _ _ _ _ slack).mpr ⟨u.1,a,u.2,b⟩⟩
  constructor
  · intro h
    have req := necessary _ _ _ pos h
    exact ⟨req.1,req.2,(aux req.1 req.2).mp h⟩
  · rintro ⟨a,b,c⟩
    exact (aux a b).mpr c

-- A non-vacuous finite certificate, including strict greater-than cuts.
def sample : Config := ⟨6,1,1,1,4,2,1,by decide,by decide,by decide⟩

theorem exampleRate (p q : Nat) : Wins sample p q ↔ 9*p ≤ 2*q := by
  rw [sharp]
  constructor
  · rintro ⟨k,lo,hi,a,b⟩
    change k ≤ 6 at hi
    have opts : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [worst,clean,rewind,repair,unitTime,limit,sample] at a b <;> omega
  · intro h
    refine ⟨2,by decide,by decide,?_,?_⟩ <;>
      simp [worst,clean,rewind,repair,unitTime,limit,sample] <;> omega

/- Safe, accelerating specialization. The generator need not be trusted:
   its unrestricted column selection is the sole operand of the trusted
   rewrite language. An expensive call is one application of f. Data
   representations are extensional. This is not a wall-clock cost model. -/

abbrev Primitive := Nat → Nat → Bool → Bool

def spec (f : Primitive) (c : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f c n (spec f c n)

structure Cache where
  high : Nat → Nat
  entries : Nat → Nat → Bool

def initial : Cache := ⟨fun _ => 0,fun _ _ => true⟩
def Valid (f : Primitive) (s : Cache) :=
  ∀ c n, n ≤ s.high c → s.entries c n = spec f c n

-- Each operation computes exactly the one new table entry from the previous one.
def install (f : Primitive) (s : Cache) (c : Nat) : Cache :=
  let n := s.high c
  let answer := f c n (s.entries c n)
  ⟨fun d => if d = c then n+1 else s.high d,
   fun d i => if d = c ∧ i = n+1 then answer else s.entries d i⟩

def check (f : Primitive) (s : Cache) (c n : Nat) (answer : Bool) : Prop :=
  (if n ≤ s.high c then s.entries c n else spec f c n) = answer

def expensive (s : Cache) (c n : Nat) := if n ≤ s.high c then 0 else n

-- Count primitive applications of the fallback, not memory accesses.
def replay (f : Primitive) (c : Nat) : Nat → Bool × Nat
  | 0 => (true,0)
  | n+1 =>
    let prior := replay f c n
    (f c n prior.1, prior.2+1)

def execute (f : Primitive) (s : Cache) (c n : Nat) : Bool × Nat :=
  if n ≤ s.high c then (s.entries c n,0) else replay f c n

theorem accounting (f : Primitive) (s : Cache) (c n : Nat) (y : Bool) :
    ((execute f s c n).1 = y ↔ check f s c n y) ∧
    (execute f s c n).2 = expensive s c n := by
  have e : replay f c n = (spec f c n,n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [replay,spec,ih]
  unfold execute check expensive
  split <;> simp [e]

theorem preserve (f : Primitive) (s : Cache) (c : Nat) (v : Valid f s) :
    Valid f (install f s c) := by
  intro d n le
  simp only [install] at le ⊢
  split
  · next h =>
      rcases h with ⟨rfl,rfl⟩
      rw [spec,v _ _ (Nat.le_refl _)]
  · next h =>
      apply v
      split at le
      · next eq =>
          subst d
          omega
      · exact le

theorem improves (f : Primitive) (s : Cache) (c : Nat) :
    (∀ d n, expensive (install f s c) d n ≤ expensive s d n) ∧
    (∃ n, expensive (install f s c) c n = 0 ∧ 0 < expensive s c n) := by
  constructor
  · intro d n
    by_cases h : d=c
    · subst d
      simp [expensive,install]
      split <;> split <;> omega
    · simp [expensive,install,h]
  · exact ⟨s.high c + 1,by simp [expensive,install]; split <;> omega⟩

-- Any realized sequence, including choices depending on previous states.
def machine (f : Primitive) (choice : Nat → Nat) : Nat → Cache
  | 0 => initial
  | n+1 => install f (machine f choice n) (choice n)

theorem invariant (f : Primitive) (choice : Nat → Nat) (i : Nat) :
    Valid f (machine f choice i) := by
  induction i with
  | zero =>
    intro c n le
    change n ≤ 0 at le
    rw [Nat.eq_zero_of_le_zero le]
    rfl
  | succ i ih => exact preserve _ _ _ ih

theorem exactChecker (f : Primitive) (choice : Nat → Nat) (i c n : Nat) (y : Bool) :
    check f (machine f choice i) c n y ↔ spec f c n = y := by
  unfold check
  split
  · next h => rw [invariant f choice i c n h]
  · rfl

theorem allRewrites (f : Primitive) (choice : Nat → Nat) (i : Nat) :
    let now := machine f choice i
    let later := machine f choice (i+1)
    (∀ d n y, check f later d n y ↔ spec f d n = y) ∧
    (∀ d n, expensive later d n ≤ expensive now d n) ∧
    (∃ d n, expensive later d n = 0 ∧ 0 < expensive now d n) := by
  have inc := improves f (machine f choice i) (choice i)
  exact ⟨exactChecker f choice (i+1),inc.1,choice i,inc.2⟩

def accelerated (t : Nat) := t*t

theorem acceleration (t : Nat) :
    accelerated (t+1) = accelerated t + (2*t+1) := by
  unfold accelerated
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

theorem unbounded (p : Nat) : Sustains accelerated p 1 := by
  refine fun k => ⟨p,fun t ge => ?_⟩
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_right t ge))
    (Nat.le_add_right _ _)

-- Physical work cannot be hidden in that abstract clock when every
-- installation consumes a fixed positive shared-resource charge.
theorem noLinearWork (a b : Nat) : ¬∀ t, accelerated t ≤ b*t + a := by
  intro h
  let t := b+a+1
  have low := Nat.mul_le_mul_right t (show b+1 ≤ t by unfold t;omega)
  rw [Nat.succ_mul] at low
  have hi := h t
  unfold accelerated at hi
  unfold t at *
  omega

-- An externally supplied, unauthenticated cache bit is outside the grammar.
-- Even a single fabricated entry can invert a verdict.
def corrupt : Cache := ⟨fun _ => 1,fun _ _ => false⟩

theorem corrupted :
    ∃ f s c n y, check f s c n y ∧ spec f c n ≠ y := by
  exact ⟨fun _ _ _ => true,corrupt,0,1,false,rfl,by decide⟩


/- Complementary black-box obstruction. An audit observes an unrestricted
   replacement only through verdict queries. This is not white-box proof
   checking. A passing adaptive transcript determines only finitely many
   entries of the verdict table. -/
abbrev Program := Nat → Bool → Bool

def ideal (answer : Nat → Bool) : Program :=
  fun x y => decide (answer x = y)

inductive Audit where
  | verdict (pass : Bool)
  | probe (x : Nat) (y : Bool) (follow : Bool → Audit)

def observe (v : Program) : Audit → Bool
  | .verdict b => b
  | .probe x y k => observe v (k (v x y))

def FiniteAt (audit : Program → Bool) (v : Program) :=
  ∃ bound, ∀ w : Program, (∀ x y, x ≤ bound → w x y = v x y) → audit w = audit v

theorem finiteTrace (t : Audit) (v : Program) :
    FiniteAt (fun w => observe w t) v := by
  induction t with
  | verdict b => exact ⟨0,fun _ _ => rfl⟩
  | probe x y k ih =>
    obtain ⟨m,h⟩ := ih (v x y)
    refine ⟨max m x, fun w agrees => ?_⟩
    simp only [observe,agrees x y (Nat.le_max_right _ _)]
    exact h w (fun a b ha => agrees a b (Nat.le_trans ha (Nat.le_max_left _ _)))

-- The bad candidate retains all correct approvals, and inverts exactly
-- one rejection at a point beyond the accepting trace.
theorem undetected (answer : Nat → Bool) (audit : Program → Bool)
    (passes : audit (ideal answer) = true) (finite : FiniteAt audit (ideal answer)) :
    ∃ w : Program, audit w = true ∧
      (∀ x y, answer x = y → w x y = true) ∧
      (∃ x y, answer x ≠ y ∧ w x y = true) := by
  obtain ⟨bound,h⟩ := finite
  let w : Program := fun x y => if x=bound+1 then true else ideal answer x y
  refine ⟨w,?_,?_,bound+1,!(answer (bound+1)),?_,?_⟩
  · apply Eq.trans (h w ?_) passes
    intro x y le
    simp [w,show x ≠ bound+1 by omega]
  · intro x y eq
    simp [w,ideal,eq]
  · cases answer (bound+1) <;> decide
  · simp [w]

theorem impossibleAudit (answer : Nat → Bool) (t : Audit)
    (accepts : observe (ideal answer) t = true) :
    ¬(∀ w : Program, observe w t = true → ∀ x y, w x y = true → answer x = y) := by
  obtain ⟨w,h,_,x,y,wrong,bad⟩ := undetected answer (fun w => observe w t)
    accepts (finiteTrace t _)
  exact fun safe => wrong (safe w h x y bad)


-- Time reweighting on finite prefixes. Multiplying by a common denominator
-- permits any nonincreasing nonnegative rational weights on that prefix.
-- area w n sums the discrete weight of the first n permanent installations.
def area (w : Nat → Nat) := total w
def units (e : Nat → Block) (w : Nat → Nat) :=
  total (fun i => (e i).ticks * w (gain e i))
def Falling (w : Nat → Nat) := ∀ i j, i ≤ j → w j ≤ w i

theorem rectangle {w : Nat → Nat} (h : Falling w) (n x : Nat) :
    area w n + x*w (n+x) ≤ area w (n+x) ∧
    area w (n+x) ≤ area w n + x*w n := by
  induction x with
  | zero => simp
  | succ x ih =>
    have l := h n (n+x) (by omega)
    have u := h (n+x) (n+(x+1)) (by omega)
    have m := Nat.mul_le_mul_left x u
    have a : area w (n+(x+1)) = area w (n+x) + w (n+x) := rfl
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

theorem weightedUpper (e : Nat → Block) (w : Nat → Nat) (p q : Nat)
    (mono : Falling w) (loses : ∀ i, q*(e i).gain ≤ p*(e i).ticks) (n : Nat) :
    q * area w (gain e n) ≤ p * units e w n := by
  induction n with
  | zero => simp [area,gain,units,total]
  | succ i ih =>
    have da := Nat.mul_le_mul_left q (rectangle mono (gain e i) (e i).gain).2
    have du := Nat.mul_le_mul_right (w (gain e i)) (loses i)
    have a : gain e (i+1) = gain e i + (e i).gain := rfl
    have b : units e w (i+1) = units e w i + (e i).ticks * w (gain e i) := rfl
    rw [a,b,Nat.mul_add p,←Nat.mul_assoc p (e i).ticks]
    rw [Nat.mul_add,←Nat.mul_assoc q (e i).gain] at da
    omega

theorem weightedLower (e : Nat → Block) (w : Nat → Nat) (p q J : Nat)
    (mono : Falling w) (wins : ∀ i, p*(e i).ticks ≤ q*(e i).gain)
    (bounded : ∀ i, (e i).gain ≤ J) (n : Nat) :
    p * units e w n + q*(J*w (gain e n)) ≤
      q * area w (gain e n) + q*(J*w 0) := by
  induction n with
  | zero => simp [units,gain,area,total]
  | succ i ih =>
    let x := (e i).gain
    let t := gain e i
    have a : gain e (i+1) = t+x := rfl
    have b : units e w (i+1) = units e w i + (e i).ticks * w t := rfl
    have h := (rectangle mono t x).1
    have gap : J*w (t+x) + x*w t ≤ J*w t + x*w (t+x) := by
      have z := Nat.mul_le_mul_right (w t - w (t+x)) (show x ≤ J from bounded i)
      rw [Nat.mul_sub,Nat.mul_sub] at z
      have dec := mono t (t+x) (by omega)
      have := Nat.mul_le_mul_left J dec
      have := Nat.mul_le_mul_left x dec
      omega
    have da := Nat.mul_le_mul_left q (show
        area w t + x*w t + J*w (t+x) ≤ area w (t+x) + J*w t by omega)
    rw [Nat.mul_add,Nat.mul_add q (area w t),Nat.mul_add q (area w (t+x))] at da
    have du := Nat.mul_le_mul_right (w t) (wins i)
    rw [Nat.mul_assoc,Nat.mul_assoc] at du
    rw [a,b,Nat.mul_add p]
    unfold x t at *
    omega

end Challenge.Serial

#print axioms Challenge.Serial.duration
#print axioms Challenge.Serial.span
#print axioms Challenge.Serial.align
#print axioms Challenge.Serial.endpoint
#print axioms Challenge.Serial.nonnegative
#print axioms Challenge.Serial.strictDefeat
#print axioms Challenge.Serial.stationary
#print axioms Challenge.Serial.extend
#print axioms Challenge.Serial.obstruction
#print axioms Challenge.Serial.sharp
#print axioms Challenge.Serial.splitWorst
#print axioms Challenge.Serial.necessary
#print axioms Challenge.Serial.splitCut
#print axioms Challenge.Serial.ceilCut
#print axioms Challenge.Serial.inverse
#print axioms Challenge.Serial.exampleRate
#print axioms Challenge.Serial.accounting
#print axioms Challenge.Serial.preserve
#print axioms Challenge.Serial.improves
#print axioms Challenge.Serial.invariant
#print axioms Challenge.Serial.exactChecker
#print axioms Challenge.Serial.allRewrites
#print axioms Challenge.Serial.acceleration
#print axioms Challenge.Serial.unbounded
#print axioms Challenge.Serial.noLinearWork
#print axioms Challenge.Serial.corrupted
#print axioms Challenge.Serial.finiteTrace
#print axioms Challenge.Serial.undetected
#print axioms Challenge.Serial.impossibleAudit
#print axioms Challenge.Serial.rectangle
#print axioms Challenge.Serial.weightedUpper
#print axioms Challenge.Serial.weightedLower
