import EOriginCost
/- Adapted from the pinned v1.7.0 packet proof and v1.6.0 Schedule.
   Here g i counts the WHOLE number of delivered bits in interval i.
   No base bit is assumed. An empty interval has radix one.
   Prior proofs are preserved unchanged; compare sustainable/REDUCTIONS.md. -/
namespace RCC18.Raw
open RCC16 (Stream)
open RCC14.Deadline (oddFan)
open RCC17 (Path cell Full positive blank takePath Pack Covers packBound coverIff
  copies Hint lockHint hintIff oneHint commonChoice inversePath)
def radix (g : Stream) (t : Nat) := 2^(g t)
def need (g : Stream) (t : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (oddFan t*need g (t+1) n + (radix g t - 1))/radix g t
def Fits (g : Stream) (t : Nat) : Nat → Nat → Prop
  | 0,k => 1 ≤ k
  | n+1,k => ∃ v, oddFan t * v ≤ radix g t*k ∧ Fits g (t+1) n v

theorem radixPos (g i) : 0 < radix g i := Nat.two_pow_pos _
theorem least (g t n k) : Fits g t n k ↔ need g t n ≤ k := by
  induction n generalizing t k with
  | zero => exact Iff.rfl
  | succ n ih =>
    have rp := radixPos g t
    rw [Fits,need,Nat.div_le_iff_le_mul rp,Nat.mul_comm k]
    constructor
    · rintro ⟨j,p,h⟩
      have := Nat.mul_le_mul_left (oddFan t) ((ih _ _).mp h);omega
    · intro h;exact ⟨_,by omega,(ih _ _).mpr (Nat.le_refl _)⟩


def messages (g : Stream) (H : Nat) := need g 0 H
def w (g : Stream) (H i : Nat) := need g i (H-i)
theorem live (g : Stream) (H i : Nat) : 0<w g H i := by
  unfold w
  generalize H-i=n
  induction n generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have v := ih (i+1)
    have b : 0<oddFan i := by unfold oddFan;split <;> decide
    have h := Nat.mul_pos b v
    rw [need]
    exact (Nat.le_div_iff_mul_le (radixPos g i)).mpr (by have := radixPos g i;rw [Nat.one_mul];omega)
abbrev Sent (g : Stream) := (t : Nat) → Fin (radix g t)
variable {W X : Type}
def recordAt {g : Stream} {k : Nat} (e : W → Fin k) (s : W → Sent g) (t : Nat) (w : W) :=
  (e w,takePath s t w)

def Timely {g : Stream} {k : Nat} (a : W → Path) (e : W → Fin k)
    (s : W → Sent g) (h : Nat) :=
  ∀ t, t<h → ∀ x y, recordAt e s (t+1) x = recordAt e s (t+1) y → a x t = a y t





theorem nextRecord {g : Stream} {k : Nat} (e : W → Fin k) (s : W → Sent g)
    (t : Nat) (x y : W) :
    recordAt e s (t+1) x = recordAt e s (t+1) y ↔
    recordAt e s t x = recordAt e s t y ∧ s x t = s y t := by
  constructor
  · intro eq
    have q := congrArg Prod.snd eq
    exact ⟨Prod.ext (show e x = e y from congrArg (fun t => t.1) eq) (funext fun i => congrFun q ⟨i.val,by omega⟩),
      congrFun q ⟨t,by omega⟩⟩
  · rintro ⟨eq,j⟩
    refine Prod.ext (show e x = e y from congrArg (fun t => t.1) eq) (funext fun i => ?_)
    by_cases b : i.val=t
    · exact (show s x i.val = s y i.val by rw [b];exact j)
    · exact congrFun (congrArg Prod.snd eq) ⟨i.val,by omega⟩

theorem distinctRecords {a : W → Path} (rich : Full a) {g : Stream} {k : Nat}
    (e : W → Fin k) (s : W → Sent g) {H : Nat} (safe : Timely a e s H)
    (n t : Nat) (endBy : t+n ≤ H) (z : Path) :
    Pack (cell a z t) (recordAt e s t) (need g t n) := by
  classical
  induction n generalizing t z with
  | zero =>
    obtain ⟨w,h⟩ := rich z
    rw [need]
    exact ⟨fun _ => w,fun _ _ _ => congrFun h _,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let child (i : Fin (oddFan t)) : Path :=
      fun j => if h : t=j then h ▸ i else z j
    let q := need g (t+1) n
    have p (i : Fin (oddFan t)) := ih (t+1) (by omega) (child i)
    let f := fun i => Classical.choose (p i)
    have prior (i) (j : Fin q) : cell a z t (f i j) := by
      intro u lt
      rw [(Classical.choose_spec (p i)).1 j u (by omega)]
      simp [child,show t ≠ u by omega]
    have lab (i) (j : Fin q) : a (f i j) t = i := by
      rw [(Classical.choose_spec (p i)).1 j t (by omega)]
      simp [child]
    let m := need g t (n+1)
    have pos : 0<m := by
      have v := live g (t+(n+1)) t
      unfold w at v
      rw [Nat.add_sub_cancel_left] at v
      exact v
    apply Classical.byContradiction
    intro no
    have cov := (coverIff (cell a z t) (recordAt e s t) (m-1)).mpr
      (by rwa [Nat.sub_add_cancel pos])
    obtain ⟨c,hc⟩ := cov
    let b := fun i j => (c (f i j) (prior i j)).val
    let enc := fun i j => b i j * radix g t + (s (f i j) t).val
    have bounds (i j) : enc i j < (m-1)*radix g t := by
      have r := Nat.mul_le_mul_right (radix g t)
        (show b i j + 1 ≤ m-1 from (c _ (prior i j)).isLt)
      rw [Nat.succ_mul] at r
      unfold enc
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (s (f i j) t).isLt _) r
    have sp : RCC15.Tree.Space (n:=oddFan t) (fun _ => q) ((m-1)*radix g t) := by
      refine ⟨fun i j => ⟨enc i j,bounds i j⟩,?_⟩
      intro i l j u eq
      have E : enc i j = enc l u := congrArg Fin.val eq
      have lt (i j l u) (sm : b i j < b l u) : enc i j < enc l u := by
        have v := Nat.mul_le_mul_right (radix g t) (show b i j+1 ≤ b l u from sm)
        rw [Nat.succ_mul] at v
        unfold enc
        have := (s (f i j) t).isLt
        omega
      have same : b i j = b l u := by
        rcases Nat.lt_trichotomy (b i j) (b l u) with h|h|h
        · exact False.elim (Nat.ne_of_lt (lt i j l u h) E)
        · exact h
        · exact False.elim (Nat.ne_of_lt (lt l u i j h) E.symm)
      have base := hc _ _ (prior i j) (prior l u) (Fin.ext same)
      unfold enc at E
      rw [same] at E
      have nxt := (nextRecord e s t _ _).mpr ⟨base,Fin.ext (Nat.add_left_cancel E)⟩
      have sameI := safe t (by omega) _ _ nxt
      rw [lab,lab] at sameI
      subst l
      exact ⟨rfl,congrArg Fin.val ((Classical.choose_spec (p i)).2 j u nxt)⟩
    have low := (RCC15.Tree.spaceIff _ _).mp sp
    rw [copies,Nat.mul_comm (m-1)] at low
    have fit : Fits g t (n+1) (m-1) :=
      ⟨q,low,(least _ _ _ _).mpr (Nat.le_refl _)⟩
    have bad : m ≤ m-1 := (least _ _ _ _).mp fit
    omega

theorem wireLower {a : W → Path} (rich : Full a) {g : Stream} {k h : Nat}
    (e : W → Fin k) (s : W → Sent g) (safe : Timely a e s h) :
    messages g h ≤ k := by
  have d := distinctRecords rich e s safe h 0 (by omega) blank
  apply packBound d
  refine ⟨fun x _ => e x,?_⟩
  exact fun _ _ _ _ eq => Prod.ext eq (funext fun i => Fin.elim0 i)
def capacity (g : Stream) (k : Nat) : Nat → Nat
  | 0 => k
  | t+1 => radix g t * capacity g k t / oddFan t

theorem survive (g : Stream) (k h : Nat) :
    messages g h ≤ k ↔ 1 ≤ capacity g k h := by
  have eq (t n) : Fits g t n (capacity g k t) ↔ 1 ≤ capacity g k (t+n) := by
    induction n generalizing t with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [show t+n.succ = (t+1)+n by omega,←ih,Fits]
      constructor
      · rintro ⟨j,le,ok⟩
        apply (least _ _ _ _).mpr
        apply Nat.le_trans ((least _ _ _ _).mp ok)
        rw [capacity,Nat.le_div_iff_mul_le (positive _),Nat.mul_comm]
        exact le
      · intro ok
        exact ⟨_,by rw [capacity,Nat.mul_comm];exact Nat.div_mul_le_self _ _,ok⟩
  simpa [messages,least,capacity] using eq 0 h

def Supported (byTime : Nat → Prop) := ∀ i j, i≤j → byTime j → byTime i

theorem encoder (g : Stream) (k : Nat) (D : Nat → Prop)
    (start : D 0) (prior : Supported D) (ok : ∀ h, D h → messages g h ≤ k) :
    ∃ (e : Path → Fin k) (s : Path → Sent g), ∀ h, D h → Timely id e s h := by
  classical
  let slots := fun t => if D t then capacity g k t else 1
  have pos (t) : 0 < slots t := by
    dsimp [slots];split
    · exact (survive g k t).mp (ok _ (by assumption))
    · decide
  have splitSlots (i : Nat) (h : D (i+1)) :
      RCC15.Tree.Space (n:=oddFan i) (fun _ => slots (i+1)) (slots i*radix g i) := by
    apply (RCC15.Tree.spaceIff _ _).mpr
    rw [copies]
    simp only [slots,if_pos h,if_pos (prior i (i+1) (by omega) h)]
    rw [capacity,Nat.mul_comm (oddFan i),Nat.mul_comm (capacity g k i)]
    exact Nat.div_mul_le_self _ _
  let label (a : Path) (i : Nat) (y : Fin (slots (i+1))) :=
    if d : D (i+1) then (Classical.choose (splitSlots i d) (a i) y).val else 0
  have le (a i y) : label a i y < slots i*radix g i := by
    unfold label;split
    · exact Fin.isLt _
    · exact Nat.mul_pos (pos _) (radixPos g i)
  let back (a : Path) (i : Nat) (y : Fin (slots (i+1))) : Fin (slots i) :=
    ⟨label a i y / radix g i,(Nat.div_lt_iff_lt_mul (radixPos _ _)).mpr (le _ _ _)⟩
  let state (a : Path) := Classical.choose (inversePath pos (back a))
  let e (a : Path) : Fin k :=
    ⟨(state a 0).val,by simpa [slots,start,capacity] using (state a 0).isLt⟩
  let s (a : Path) : Sent g :=
    fun i => ⟨label a i (state a (i+1)) % radix g i,Nat.mod_lt _ (radixPos _ _)⟩
  have step (i : Nat) (d : D (i+1)) (a b : Path) (eq : state a i = state b i)
      (sym : s a i = s b i) :
      a i = b i ∧ state a (i+1) = state b (i+1) := by
    have div := congrArg Fin.val (((Classical.choose_spec (inversePath pos (back a))) i).trans
      (eq.trans ((Classical.choose_spec (inversePath pos (back b))) i).symm))
    have rem := congrArg Fin.val sym
    let x := label a i (state a (i+1))
    let y := label b i (state b (i+1))
    have dx : x / radix g i = y / radix g i := div
    have mx : x % radix g i = y % radix g i := rem
    have same : x=y := by
      exact (Nat.mod_add_div x (radix g i)).symm.trans
        (by rw [dx,mx,Nat.mod_add_div])
    dsimp [x,y,label] at same
    rw [dif_pos d,dif_pos d] at same
    have u := Classical.choose_spec (splitSlots i d) _ _ _ _ (Fin.ext same)
    exact ⟨u.1,Fin.ext u.2⟩
  refine ⟨e,s,?_⟩
  intro h dh i hi a b eq
  have run (j) (p : j ≤ i+1) : state a j = state b j := by
    induction j with
    | zero =>
      have eq0 : e a=e b := congrArg Prod.fst eq
      exact Fin.ext (show (e a).val = (e b).val from congrArg Fin.val eq0)
    | succ j ih =>
      exact (step j (prior _ _ (by omega) dh) _ _ (ih (by omega))
        (congrFun (congrArg Prod.snd eq) ⟨j,by omega⟩)).2
  exact (step i (prior _ _ hi dh) _ _ (run i (by omega))
    (congrFun (congrArg Prod.snd eq) ⟨i,by omega⟩)).1
def Delivery (v : W → X) (a : W → Path) (g : Stream) (m k : Nat) (D : Nat → Prop) :=
  ∃ (hint : W → Fin m) (build : X → Fin m → Fin k × Sent g),
    ∀ h, D h → Timely a (fun w => (build (v w) (hint w)).1)
                          (fun w => (build (v w) (hint w)).2) h

theorem condition (v : W → X) (a : W → Path) (g : Stream) (m k : Nat)
    (D : Nat → Prop) (rich : Full a) (start : D 0) (down : Supported D) :
    Delivery v a g m k D ↔
      (∀ h, D h → Hint v (takePath a h) m) ∧ (∀ h, D h → messages g h ≤ k) := by
  classical
  constructor
  · rintro ⟨b,f,h⟩
    refine ⟨?_,fun i d => wireLower rich _ _ (h i d)⟩
    intro i d
    refine ⟨b,?_⟩
    intro x y same sameB
    funext j
    exact h i d j j.isLt x y (by unfold recordAt takePath;dsimp only;rw [same,sameB])
  · rintro ⟨origin,transport⟩
    have hp : ∃ b : W → Fin m, ∀ x y, v x = v y → b x = b y →
        ∀ i, D (i+1) → a x i = a y i := by
      by_cases all : ∀ n, D n
      · obtain ⟨b,d⟩ := (lockHint v a m).mp (fun n => origin n (all n))
        exact ⟨b,fun x y e t i _ => congrFun (d x y e t) i⟩
      · have out : ∃ n, ¬ D n :=
          Classical.byContradiction (fun r => all fun i => Classical.byContradiction fun q => r ⟨i,q⟩)
        obtain ⟨n,p⟩ := out
        have last (l) (miss : ¬ D l) : ∃ u, D u ∧ ¬ D (u+1) := by
          induction l with
          | zero => exact False.elim (miss start)
          | succ i ih =>
            by_cases b : D i
            · exact ⟨i,b,miss⟩
            · exact ih b
        obtain ⟨u,d,stop⟩ := last n p
        obtain ⟨b,t⟩ := origin u d
        refine ⟨b,?_⟩
        intro x y eq eb i di
        have earlier : i<u := Nat.lt_of_not_ge (fun le => stop (down _ _ (by omega) di))
        exact congrFun (t x y eq eb) ⟨i,earlier⟩
    obtain ⟨b,hb⟩ := hp
    let rep (x : X) (z : Fin m) := if p : ∃ w, v w=x ∧ b w=z then a (Classical.choose p) else blank
    have correct (w i) (d : D (i+1)) : rep (v w) (b w) i = a w i := by
      have p : ∃ y, v y=v w ∧ b y=b w := ⟨w,rfl,rfl⟩
      unfold rep
      rw [dif_pos p]
      exact hb _ _ (Classical.choose_spec p).1 (Classical.choose_spec p).2 i d
    obtain ⟨e,s,t⟩ := encoder g k D start down transport
    refine ⟨b,fun x z => (e (rep x z),s (rep x z)),?_⟩
    intro h dh i hi x y eq
    rw [←correct x i (down _ _ hi dh),←correct y i (down _ _ hi dh)]
    exact t h dh i hi _ _ eq

theorem finiteLaw (v : W → X) (a : W → Path) (g : Stream) (m k H : Nat) (rich : Full a) :
    Delivery v a g m k (fun h => h≤H) ↔ Hint v (takePath a H) m ∧ messages g H ≤ k := by
  rw [condition v a g m k (fun h => h≤H) rich (Nat.zero_le H) (fun _ _ => Nat.le_trans)]
  constructor
  · exact fun h => ⟨h.1 H (Nat.le_refl _),h.2 H (Nat.le_refl _)⟩
  rintro ⟨⟨b,f⟩,ok⟩
  refine ⟨fun h le => ⟨b,fun x y u w => funext fun i =>
    congrFun (f _ _ u w) ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩⟩,?_⟩
  intro h le
  have cap : ∀ t, t≤H → 1 ≤ capacity g k t := by
    intro t p
    apply Classical.byContradiction
    intro neg
    have zero (i) (hi : t≤i) : capacity g k i = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      induction j with
      | zero => rw [Nat.add_zero];omega
      | succ j ih => rw [←Nat.add_assoc,capacity,ih (by omega)];simp
    have := (survive _ _ _).mp ok
    have := zero H p
    omega
  exact (survive _ _ _).mpr (cap h le)

theorem infiniteLaw (v : W → X) (a : W → Path) (g : Stream) (m k : Nat) (rich : Full a) :
    Delivery v a g m k (fun _ => True) ↔ Hint v a m ∧ ∀ h, messages g h ≤ k := by
  rw [condition _ _ _ _ _ _ rich trivial (fun _ _ _ _ => trivial),←lockHint v a m]
  simp only [forall_const]

theorem singleCode (v : W → X) (a : W → Path) (g : Stream) (m k : Nat) (rich : Full a) :
    (∀ h, Delivery v a g m k (fun n => n≤h)) ↔ Delivery v a g m k (fun _ => True) := by
  simp only [finiteLaw v a g m k _ rich,infiniteLaw v a g m k rich,←lockHint v a m]
  exact ⟨fun c => ⟨fun h => (c h).1,fun h => (c h).2⟩,fun c h => ⟨c.1 h,c.2 h⟩⟩

theorem packetCost (v : W → X) (a : W → Path) (rich : Full a) (g : Stream) (m k : Nat) :
    Delivery v a g m k (fun _ => True) ↔
    (∀ x, ¬ Pack (fun w => v w=x) a (m+1)) ∧ ∀ h, 1 ≤ capacity g k h := by
  simp only [infiniteLaw v a g m k rich,hintIff,survive]
end RCC18.Raw

#print axioms RCC18.Raw.radixPos
#print axioms RCC18.Raw.least
#print axioms RCC18.Raw.live
#print axioms RCC18.Raw.nextRecord
#print axioms RCC18.Raw.distinctRecords
#print axioms RCC18.Raw.wireLower
#print axioms RCC18.Raw.survive
#print axioms RCC18.Raw.encoder
#print axioms RCC18.Raw.condition
#print axioms RCC18.Raw.finiteLaw
#print axioms RCC18.Raw.infiniteLaw
#print axioms RCC18.Raw.singleCode
#print axioms RCC18.Raw.packetCost
