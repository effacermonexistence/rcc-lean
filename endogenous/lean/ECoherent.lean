import EWire
namespace RCC17
open RCC16
open RCC14.Deadline (oddFan)

theorem commonChoice {m : Nat} (p : Fin m → Nat → Prop)
    (down : ∀ i n h, n ≤ h → p i h → p i n)
    (each : ∀ h, ∃ i, p i h) : ∃ i, ∀ h, p i h := by
  classical
  apply Classical.byContradiction
  intro ne
  have bad (i : Fin m) : ∃ h, ¬ p i h := by
    apply Classical.byContradiction
    intro l
    exact ne ⟨i,fun h => Classical.byContradiction (fun k => l ⟨h,k⟩)⟩
  obtain ⟨b,hb⟩ := finBound (fun i => Classical.choose (bad i))
  obtain ⟨i,hi⟩ := each b
  exact Classical.choose_spec (bad i) (down i _ _ (hb i) hi)

variable {u : Nat → Nat}
def lasts (f : ∀ i, Fin (u (i+1)) → Fin (u i)) :
    (t : Nat) → Fin (u t) → Nat → Prop
  | _,_,0 => True
  | t,x,h+1 => ∃ y, f t y = x ∧ lasts f (t+1) y h

theorem inversePath (pos : ∀ i, 0<u i) (f : ∀ i, Fin (u (i+1)) → Fin (u i)) :
    ∃ s : ∀ t, Fin (u t), ∀ t, f t (s (t+1)) = s t := by
  classical
  have down (n h t) (x : Fin (u t)) (le : n ≤ h) :
      lasts f t x h → lasts f t x n := by
    induction n generalizing h t with
    | zero => exact fun _ => trivial
    | succ n ih =>
      cases h with
      | zero => omega
      | succ h =>
        rintro ⟨y,v,r⟩
        exact ⟨y,v,ih h _ _ (by omega) r⟩
  have finite (t h) : ∃ x, lasts f t x h := by
    induction h generalizing t with
    | zero => exact ⟨⟨0,pos _⟩,trivial⟩
    | succ h ih =>
      obtain ⟨y,r⟩ := ih (t+1)
      exact ⟨f t y,y,rfl,r⟩
  let G := fun t => {x : Fin (u t) // ∀ h, lasts f t x h}
  obtain ⟨v,e⟩ := commonChoice (lasts f 0) (fun i n h => down n h 0 i) (finite 0)
  have nxt (t) (x : G t) : ∃ y : G (t+1), f t y.val = x.val := by
    obtain ⟨y,p⟩ := commonChoice (fun y h => f t y = x.val ∧ lasts f (t+1) y h)
      (fun y n h le a => ⟨a.1,down n h _ _ le a.2⟩) (fun h => x.property (h+1))
    exact ⟨⟨y,fun h => (p h).2⟩,(p 0).1⟩
  let s : ∀ t, G t := Nat.rec (motive:=G) ⟨v,e⟩ (fun t x => Classical.choose (nxt t x))
  exact ⟨fun i => (s i).val,fun i => Classical.choose_spec (nxt i (s i))⟩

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
end RCC17

#print axioms RCC17.commonChoice
#print axioms RCC17.inversePath
#print axioms RCC17.survive
#print axioms RCC17.encoder
