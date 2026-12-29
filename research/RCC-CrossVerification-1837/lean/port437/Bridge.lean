module
public import Independent
public import Transfer18
@[expose] public section

namespace Cross.Stream
open Wire (Span System tri)
open RCC14.Deadline (width oddFan)
open RCC18.Time (widthStep inc)
open RCC16 (Mono)
variable {s : System}
abbrev Digits (b : Span) := (i : Nat) → Fin (b.n i (i+1))

def pack {b : Span} (x : Digits b) (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if a≤i then pack x a i * b.n i (i+1) + (x i).val else 0

variable {b : Span} {a i j n : Nat}
theorem atStart (x : Digits b) (a : Nat) : pack x a a = 0 := by
  cases a with
  | zero => rfl
  | succ j => simp [pack, show ¬j+1≤j by omega]
theorem step (x : Digits b) (l : a≤i) :
    pack x a (i+1)=pack x a i*b.n i (i+1)+(x i).val := by
  rw [pack,if_pos l]
theorem bounded (x : Digits b) (l : a≤i) : pack x a i<b.n a i := by
  induction i with
  | zero => exact b.pos ..
  | succ i ih =>
    by_cases e : a=i+1
    · rw [e,atStart];exact b.pos ..
    have u : a≤i := by omega
    have h := Nat.mul_le_mul_right (b.n i (i+1)) (show pack x a i+1≤b.n a i from ih u)
    rw [Nat.succ_mul] at h
    rw [step x u,b.chain a i _ u (Nat.le_succ _)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (x i).isLt _) h
theorem dropLast (x : Digits b) (l : a≤i) :
    pack x a (i+1)/b.n i (i+1) = pack x a i := by
  rw [step x l,Nat.add_comm,Nat.add_mul_div_right _ _ (b.pos ..),Nat.div_eq_of_lt (x i).isLt,
    Nat.zero_add]
theorem prefixRank (x : Digits b) (l : a≤i) (u : i≤j) :
    pack x a j / b.n i j = pack x a i := by
  induction u with
  | refl => rw [b.one,Nat.div_one]
  | @step j le ih =>
    rw [b.chain i j _ le (Nat.le_succ _),Nat.mul_comm,←Nat.div_div_eq_div_mul,
      dropLast x (Nat.le_trans l le),ih]
theorem letter (x : Digits b) (l : a≤i) :
    pack x a (i+1) % b.n i (i+1) = (x i).val := by
  rw [step x l,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (x i).isLt]
def unpack (b : Span) (n code : Nat) : Digits b :=
  fun i => ⟨(code / b.n (i+1) n) % b.n i (i+1),Nat.mod_lt _ (b.pos ..)⟩
theorem onto (l : a≤i) (h : i≤n) (code : Nat) (u : code<b.n a n) :
    pack (unpack b n code) a i=code/b.n i n := by
  induction i with
  | zero => rw [show a=0 by omega] at u;exact (Nat.div_eq_of_lt u).symm
  | succ i ih =>
    by_cases e : a=i+1
    · rw [e] at u ⊢
      rw [atStart,Nat.div_eq_of_lt u]
    have p : a≤i := by omega
    rw [step _ p,ih p (by omega),b.chain i (i+1) n (by omega) h,Nat.mul_comm (b.n i (i+1)),
      ←Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div .. 
theorem completeRank (l : a≤n) (code : Nat) (u : code<b.n a n) :
    pack (unpack b n code) a n=code := by
  rw [onto l (Nat.le_refl _) code u,b.one,Nat.div_one]
theorem packLocal (x y : Digits b) (a n : Nat) (h : ∀ i, i<n → x i=y i) :
    pack x a n=pack y a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,ih (fun i t => h i (by omega)),h n (by omega)]

variable (s : System) (cap : s.reserve)
def owner : Nat → Nat
  | 0 => 0
  | t+1 => if t+1 < s.cut cap (owner t+1) then owner t else owner t+1
theorem owns (t : Nat) :
    owner s cap t ≤ t ∧ s.cut cap (owner s cap t)≤t ∧ t < s.cut cap (owner s cap t+1) := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _,s.forward cap 0⟩
  | succ t ih =>
    rw [owner];split
    · exact ⟨by omega,by omega,by assumption⟩
    · have := s.forward cap (owner s cap t+1)
      exact ⟨by omega,by omega,by omega⟩
theorem ordered (l : i≤j) : s.cut cap i≤s.cut cap j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (s.forward cap _))
theorem unique (l : s.cut cap j≤i) (u : i<s.cut cap (j+1)) : owner s cap i=j := by
  have h := owns s cap i
  rcases Nat.lt_trichotomy (owner s cap i) j with t|t|t
  · exact False.elim (Nat.not_le_of_lt h.2.2 (Nat.le_trans (ordered s cap t) l))
  · exact t
  · exact False.elim (Nat.not_le_of_lt u (Nat.le_trans (ordered s cap t) h.2.1))
def words (x : Digits s.t) (j : Nat) := pack x (s.cut cap j) (s.cut cap (j+1))
theorem valid (x : Digits s.t) : s.Valid cap (words s cap x) :=
  fun j => bounded x (Nat.le_of_lt (s.forward cap j))
def header (x : Digits s.t) : Fin s.K :=
  ⟨s.carry cap (words s cap x) 0,(s.wireBounds cap (valid s cap x)).1⟩
def send (x : Digits s.t) : Digits s.r :=
  fun i => let j := owner s cap i
           unpack s.r (s.cut cap (j+1)) (s.packet cap (words s cap x) j) i
theorem piece (x : Digits s.t) (j i : Nat) (l : s.cut cap j≤i) (r : i≤s.cut cap (j+1)) :
    pack (send s cap x) (s.cut cap j) i =
      s.packet cap (words s cap x) j / s.r.n i (s.cut cap (j+1)) := by
  let n := s.cut cap (j+1)
  let code := s.packet cap (words s cap x) j
  have u : code<s.r.n (s.cut cap j) n := (s.wireBounds cap (valid s cap x)).2 _
  rw [←onto l r code u]
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases t : s.cut cap j=i+1
    · rw [t,atStart,atStart]
    have h : s.cut cap j≤i := by omega
    have e : send s cap x i=unpack s.r n code i := by
      simp only [send,unique s cap h r];rfl
    rw [step _ h,step _ h,ih h (by omega),e]

def full (y : Digits s.r) (l : Nat) := pack y (s.cut cap l) (s.cut cap (l+1))
def partialRead (pre : Nat) (y : Digits s.r) (j i : Nat) :=
  let endpt := s.cut cap (j+1)
  let start := s.cut cap j
  let addr := s.replay cap pre (full s cap y) j * s.r.n start i + pack y start i
  match Wire.System.readAt (s.B cap j) (s.r.n i endpt) addr with
  | none => 0
  | some (z,_) => z / s.t.n i endpt

theorem whole (x : Digits s.t) :
    full s cap (send s cap x) = s.packet cap (words s cap x) := by
  funext j
  unfold full
  rw [piece s cap x j _ (Nat.le_of_lt (s.forward cap j)) (Nat.le_refl _),s.r.one,Nat.div_one]
theorem exactPartial (x : Digits s.t) (l : s.cut cap j<i) (h : i≤s.cut cap (j+1)) :
    partialRead s cap (header s cap x).val (send s cap x) j i = pack x (s.cut cap j) i := by
  have e := s.recover cap (valid s cap x) j i l h
  rw [show words s cap x j/s.t.n i (s.cut cap (j+1))=pack x (s.cut cap j) i from
    prefixRank x (Nat.le_of_lt l) h] at e
  simp only [partialRead,whole,piece s cap x j i (Nat.le_of_lt l) h]
  exact e

def receive (pre : Nat) (y : Digits s.r) (n : Nat) : Fin (s.t.n n (n+1)) :=
  ⟨partialRead s cap pre y (owner s cap n) (n+1) % s.t.n n (n+1),Nat.mod_lt _ (s.t.pos ..)⟩
theorem roundtrip (x : Digits s.t) :
    receive s cap (header s cap x).val (send s cap x) = x := by
  funext n
  have h := owns s cap n
  apply Fin.ext
  simp only [receive]
  rw [exactPartial s cap x (Nat.lt_succ_of_le h.2.1) h.2.2,letter x h.2.1]

theorem past (pre : Nat) (y z : Digits s.r) (j : Nat)
    (h : ∀ i,i<s.cut cap j → y i=z i) :
    s.replay cap pre (full s cap y) j=s.replay cap pre (full s cap z) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have q : full s cap y j=full s cap z j := packLocal y z _ _ h
    simp only [Wire.System.replay,ih (fun i l => h i (Nat.lt_trans l (s.forward cap j))),q]
theorem timely (pre : Nat) (y z : Digits s.r) (n : Nat) (e : ∀ i,i<n+1 → y i=z i) :
    receive s cap pre y n = receive s cap pre z n := by
  have h := (owns s cap n).2.1
  have p := past s cap pre y z (owner s cap n) (fun i l => e i (by omega))
  apply Fin.ext
  simp only [receive,partialRead,p,packLocal y z _ (n+1) e]
theorem query (x y : Digits s.t) (n : Nat)
    (e : ∀ i,i<s.cut cap (owner s cap n+2) → x i=y i) :
    send s cap x n = send s cap y n := by
  let j := owner s cap n
  have f : words s cap x (j+1)=words s cap y (j+1) := packLocal x y _ _ e
  have u : words s cap x j=words s cap y j :=
    packLocal x y _ _ (fun i h => e i (Nat.lt_trans h (s.forward cap (j+1))))
  have t := (s.finiteUse cap _ _ j u f).2
  unfold j at t
  simp only [send,t]
theorem headerQuery (x y : Digits s.t) (e : ∀ i,i<s.cut cap 1 → x i=y i) :
    header s cap x = header s cap y := by
  have f : words s cap x 0=words s cap y 0 := packLocal x y _ _ e
  apply Fin.ext
  simp only [header,Wire.System.carry,f]

theorem widthTri (n : Nat) : width n=3^tri n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [width,ih,tri];split
    · rw [Nat.pow_succ,Nat.mul_comm]
    · rfl
def src := Wire.span 3 (by decide) tri Wire.monoTri
theorem tree (n : Nat) : src.n 0 n=width n := by
  simp [src,Wire.span,show tri 0=0 by rfl,widthTri]
theorem fan (n : Nat) : src.n n (n+1)=oddFan n := by
  have p := src.chain 0 n (n+1) (Nat.zero_le _) (Nat.le_succ _)
  have m:=src.pos 0 n
  rw [tree] at m
  rw [tree,tree,widthStep] at p
  exact Nat.eq_of_mul_eq_mul_left m p.symm
def liftPath (x : RCC17.Path) : Digits src := fun n => Fin.cast (fan n).symm (x n)
def project (x : Digits src) : RCC17.Path := fun n => Fin.cast (fan n) (x n)
theorem pathEquiv (x : RCC17.Path) : project (liftPath x)=x := by
  funext i;apply Fin.ext;rfl
variable (d : Nat → Nat) (md : Mono d) (N K : Nat) (np : 0<N) (kp : 0<K)
abbrev machine := Wire.binaryTernary d md N K np kp
theorem toRCC (ok : (machine d md N K np kp).reserve) (h : Nat) :
    RCC18.Raw.Timely id
      (fun x : RCC17.Path => header (machine d md N K np kp) ok (liftPath x))
      (fun x : RCC17.Path => send (machine d md N K np kp) ok (liftPath x)) h := by
  intro i _ x y e
  let m := machine d md N K np kp
  have p : header m ok (liftPath x) = header m ok (liftPath y) := congrArg Prod.fst e
  have q := timely m ok (header m ok (liftPath x)).val
    (send m ok (liftPath x)) (send m ok (liftPath y)) i
    (fun j l => congrFun (congrArg Prod.snd e) ⟨j,l⟩)
  have u := congrFun (roundtrip m ok (liftPath x)) i
  have v := congrFun (roundtrip m ok (liftPath y)) i
  rw [u,p,v] at q
  have t : (liftPath x i).val=(liftPath y i).val := congrArg Fin.val q
  exact Fin.ext t

end Cross.Stream

#print axioms Cross.Stream.atStart
#print axioms Cross.Stream.step
#print axioms Cross.Stream.bounded
#print axioms Cross.Stream.dropLast
#print axioms Cross.Stream.prefixRank
#print axioms Cross.Stream.letter
#print axioms Cross.Stream.onto
#print axioms Cross.Stream.completeRank
#print axioms Cross.Stream.packLocal
#print axioms Cross.Stream.owns
#print axioms Cross.Stream.ordered
#print axioms Cross.Stream.unique
#print axioms Cross.Stream.valid
#print axioms Cross.Stream.piece
#print axioms Cross.Stream.whole
#print axioms Cross.Stream.exactPartial
#print axioms Cross.Stream.roundtrip
#print axioms Cross.Stream.past
#print axioms Cross.Stream.timely
#print axioms Cross.Stream.query
#print axioms Cross.Stream.headerQuery
#print axioms Cross.Stream.widthTri
#print axioms Cross.Stream.tree
#print axioms Cross.Stream.fan
#print axioms Cross.Stream.pathEquiv
#print axioms Cross.Stream.toRCC
