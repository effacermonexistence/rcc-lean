import Std

/- Hidden state may change. Decoder sees its own questions and emitted
   replies, never the next state. A dead query is not a free success. -/
namespace IW
abbrev Cell (W : Type) := W → Prop
def image {X W : Type} (f : X → W) : Cell W := fun w => ∃ i, f i=w
structure Lab (W Q O A : Type) where
  step : W → Q → O → W → Prop
  ok : W → A → Prop

inductive Plan (Q O A : Type) : Nat → Type
  | done (a : A) : Plan Q O A 0
  | ask {n : Nat} (q : Q) (b : O → Plan Q O A n) : Plan Q O A (n+1)

variable {W Q O A : Type}
def succeeds (g : Lab W Q O A) : {d : Nat} → Plan Q O A d → W → Prop
  | _, .done a, w => g.ok w a
  | _, .ask q b, w => (∃ z v, g.step w q z v) ∧
      ∀ z v, g.step w q z v → succeeds g (b z) v

def can (g : Lab W Q O A) (d : Nat) (C : Cell W) :=
  ∃ p : Plan Q O A d, ∀ w, C w → succeeds g p w

def post (g : Lab W Q O A) (C : Cell W) (q : Q) (z : O) : Cell W :=
  fun v => ∃ w, C w ∧ g.step w q z v

def live (g : Lab W Q O A) (C : Cell W) (q : Q) :=
  ∀ w, C w → ∃ z v, g.step w q z v

theorem weaken {g : Lab W Q O A} {d} {C D : Cell W}
    (incl : ∀ w, C w → D w) (ok : can g d D) : can g d C := by
  obtain ⟨p,h⟩ := ok
  exact ⟨p,fun w t => h _ (incl w t)⟩

theorem zero (g : Lab W Q O A) (C : Cell W) :
    can g 0 C ↔ ∃ a, ∀ w, C w → g.ok w a := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | done a => exact ⟨a,h⟩
  rintro ⟨a,h⟩
  exact ⟨.done a,h⟩

theorem split (g : Lab W Q O A) (d : Nat) (C : Cell W) :
    can g (d+1) C ↔ ∃ q, live g C q ∧ ∀ z, can g d (post g C q z) := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | ask q b =>
      refine ⟨q,fun w t => (h w t).1,fun z => ⟨b z,?_⟩⟩
      rintro v ⟨w,t,s⟩
      exact (h w t).2 z v s
  rintro ⟨q,h,k⟩
  refine ⟨.ask q (fun z => Classical.choose (k z)),fun w t => ⟨h w t,?_⟩⟩
  exact fun z v st => Classical.choose_spec (k z) v ⟨w,t,st⟩

-- A witness can reuse a world, so this measures "at most n" when
-- the terminal action space and question menu are nonempty.
def small (g : Lab W Q O A) (d n : Nat) :=
  ∀ C, ¬can g d C → ∃ f : Fin n → W, (∀ i, C (f i)) ∧ ¬can g d (image f)

theorem leafExact [Nonempty A] (g : Lab W Q O A) (target : W → A)
    (matchLaw : ∀ w a, g.ok w a ↔ a=target w) : small g 0 2 := by
  classical
  intro C bad
  have one : ∃ w, C w := by
    by_cases j : ∃ w, C w
    · exact j
    exact False.elim (bad ((zero ..).mpr ⟨Classical.choice inferInstance,
      fun w t => False.elim (j ⟨w,t⟩)⟩))
  obtain ⟨x,hx⟩ := one
  have two : ∃ y, C y ∧ target x ≠ target y := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine (zero ..).mpr ⟨target x,fun w t => (matchLaw ..).mpr ?_⟩
    exact Classical.byContradiction (fun e => no ⟨w,t,e⟩)
  obtain ⟨y,hy,ne⟩ := two
  let f := fun i : Fin 2 => if i.val=0 then x else y
  refine ⟨f,fun i => ?_,?_⟩
  · dsimp [f];split <;> assumption
  intro ok
  obtain ⟨a,r⟩ := (zero ..).mp ok
  exact ne (((matchLaw ..).mp (r x ⟨0,rfl⟩)).symm.trans ((matchLaw ..).mp (r y ⟨1,rfl⟩)))

theorem leafActions {h : Nat} (g : Lab W Q O (Fin h)) :
    small g 0 h := by
  classical
  intro C bad
  have misses (a : Fin h) : ∃ w, C w ∧ ¬g.ok w a := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact (zero ..).mpr ⟨a,fun w t => Classical.byContradiction (fun e => no ⟨w,t,e⟩)⟩
  let f := fun i => Classical.choose (misses i)
  have spec (i) : C (f i) ∧ ¬g.ok (f i) i := Classical.choose_spec (misses i)
  refine ⟨f,fun i => (spec i).1,?_⟩
  intro good
  obtain ⟨a,k⟩ := (zero ..).mp good
  exact (spec a).2 (k (f a) ⟨a,rfl⟩)

variable {r h : Nat}
def headQ (hr : 0<r) (i : Fin (h*r)) : Fin r := ⟨i.val%r,Nat.mod_lt _ hr⟩
def tailQ (hr : 0<r) (i : Fin (h*r)) : Fin h :=
  ⟨i.val/r,(Nat.div_lt_iff_lt_mul hr).mpr i.isLt⟩
def slot (q : Fin r) (j : Fin h) : Fin (h*r) :=
  ⟨r*j.val+q.val,by
    have t := Nat.mul_le_mul_right r j.isLt
    rw [Nat.succ_mul,Nat.mul_comm j.val r] at t
    omega⟩
theorem slotParts (hr : 0<r) (q : Fin r) (j : Fin h) :
    headQ hr (slot q j)=q ∧ tailQ hr (slot q j)=j := by
  simp [headQ,tailQ,slot,Nat.mul_add_mod,Nat.mul_add_div hr,
    Nat.mod_eq_of_lt q.isLt,Nat.div_eq_of_lt q.isLt]
theorem rebuild (hr : 0<r) (i : Fin (h*r)) :
    slot (headQ hr i) (tailQ hr i)=i := Fin.ext (Nat.div_add_mod _ _)

theorem perQuery {d n : Nat} {g : Lab W (Fin r) O A} (hn : 0<n) (sub : small g d n)
    {C : Cell W} (bad : ¬can g (d+1) C) (q : Fin r) :
    ∃ f : Fin n → W, (∀ i, C (f i)) ∧
      ∀ D : Cell W, (∀ i, D (f i)) → live g D q → (∀ z, can g d (post g D q z)) → False := by
  classical
  by_cases t : live g C q
  · have e : ∃ z, ¬can g d (post g C q z) := by
      apply Classical.byContradiction
      intro no
      exact bad ((split ..).mpr ⟨q,t,fun z => Classical.byContradiction (fun h => no ⟨z,h⟩)⟩)
    obtain ⟨z,b⟩ := e
    obtain ⟨f,mem,fail⟩ := sub _ b
    let old := fun i => Classical.choose (mem i)
    have h (i) : C (old i) ∧ g.step (old i) q z (f i) := Classical.choose_spec (mem i)
    refine ⟨old,fun i => (h i).1,?_⟩
    intro D incl _ all
    apply fail
    apply weaken _ (all z)
    rintro v ⟨i,rfl⟩
    exact ⟨_,incl i,(h i).2⟩
  have dead : ∃ w, C w ∧ ¬∃ z v, g.step w q z v := by
    apply Classical.byContradiction
    intro no
    exact t (fun w a => Classical.byContradiction (fun j => no ⟨w,a,j⟩))
  obtain ⟨x,u,v⟩ := dead
  refine ⟨fun _ => x,fun _ => u,?_⟩
  intro D incl alive _
  exact v (alive x (incl ⟨0,by omega⟩))

theorem iterate {g : Lab W (Fin r) O A} (hr : 0<r) (hh : 0<h)
    {offset : Nat} (base : small g offset h) (d : Nat) : small g (offset+d) (h*r^d) := by
  induction d with
  | zero => simpa using base
  | succ d ih =>
    intro C bad
    rw [Nat.pow_succ,←Nat.mul_assoc]
    let f := fun q => Classical.choose (perQuery (Nat.mul_pos hh (Nat.pow_pos hr)) ih bad q)
    let u := fun i => f (headQ (h:=h*r^d) hr i) (tailQ hr i)
    refine ⟨u,fun i => (Classical.choose_spec (perQuery (Nat.mul_pos hh (Nat.pow_pos hr)) ih bad _)).1 _,?_⟩
    intro ok
    obtain ⟨q,alive,follow⟩ := (split ..).mp ok
    apply (Classical.choose_spec (perQuery (Nat.mul_pos hh (Nat.pow_pos hr)) ih bad q)).2 (image u) _ alive follow
    intro j
    exact ⟨slot q j,by simp only [u,(slotParts hr q j).1,(slotParts hr q j).2];rfl⟩

theorem upper {g : Lab W (Fin r) O A} (hr : 0<r) (hh : 0<h)
    (base : small g 0 h) (d : Nat) : small g d (h*r^d) := by
  simpa only [Nat.zero_add] using iterate hr hh base d

end IW
