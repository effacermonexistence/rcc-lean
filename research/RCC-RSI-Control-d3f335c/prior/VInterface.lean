import VWindow
namespace RCC18.Interface
open RCC17 (Path Full cell Pack Covers coverIff copies blank)
open RCC16 (Stream Mono)
open RCC14.Deadline (oddFan)
open RCC18.Time
open RCC18.Margin

variable {W X : Type}
def Valid (a : W → Path) (d : Stream) (state : Nat → W → X)
    (s : W → Raw.Sent (inc d)) :=
  ∀ t i j, state t i = state t j → s i t = s j t →
    a i t = a j t ∧ state (t+1) i = state (t+1) j

def Limit (a : W → Path) (state : Nat → W → X) (M : Nat) :=
  ∀ i z, Covers (cell a z i) (state i) M

theorem minimum (p : Nat → Prop) (m : Nat) (h : p m) :
    ∃ j, j ≤ m ∧ p j ∧ ∀ i, i<j → ¬ p i := by
  classical
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, i<n ∧ p i
    · obtain ⟨i,l,u⟩ := e
      obtain ⟨j,b,q,r⟩ := ih i l u
      exact ⟨j,by omega,q,r⟩
    · exact ⟨n,Nat.le_refl _,h,fun i l u => e ⟨i,l,u⟩⟩

theorem interfaceFlow {a : W → Path} (rich : Full a) {d : Stream}
    {state : Nat → W → X} {s : W → Raw.Sent (inc d)} (ok : Valid a d state s)
    {M : Nat} (bound : Limit a state M) : ∃ f, Flow d f M := by
  classical
  let p (i m : Nat) := ∃ z, Covers (cell a z i) (state i) m
  have least (i) := minimum (p i) M ⟨blank,bound i blank⟩
  let f := fun i => Classical.choose (least i)
  have pos (i) : 1≤f i := by
    obtain ⟨z,c,_⟩ := (Classical.choose_spec (least i)).2.1
    obtain ⟨w,r⟩ := rich z
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (c w (fun j _ => congrFun r j)).isLt
  have take (i z) : Pack (cell a z i) (state i) (f i) := by
    apply Classical.byContradiction
    intro h
    have v := pos i
    have c := (coverIff (cell a z i) (state i) (f i - 1)).mpr
      (by rwa [Nat.sub_add_cancel v])
    exact (Classical.choose_spec (least i)).2.2 (f i-1) (by change f i-1 < f i;omega) ⟨z,c⟩
  refine ⟨f,fun i => ⟨pos i,(Classical.choose_spec (least i)).1⟩,?_⟩
  intro t
  obtain ⟨z,c,hc⟩ := (Classical.choose_spec (least t)).2.1
  let child (i : Fin (oddFan t)) : Path :=
    fun j => if h : t=j then h ▸ i else z j
  have pack (i) := take (t+1) (child i)
  let w := fun i => Classical.choose (pack i)
  have prior (i j) : cell a z t (w i j) := by
    intro u lt
    rw [(Classical.choose_spec (pack i)).1 j u (by omega)]
    simp [child,show t ≠ u by omega]
  have lab (i j) : a (w i j) t = i := by
    rw [(Classical.choose_spec (pack i)).1 j t (by omega)]
    simp [child]
  let tag := fun i j => c (w i j) (prior i j)
  let r := Raw.radix (inc d) t
  let code := fun i j => (tag i j).val*r+(s (w i j) t).val
  have lt (i j m) (sm : (tag i j).val<m) : code i j < m*r := by
    have q := Nat.mul_le_mul_right r sm
    rw [Nat.succ_mul] at q
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (s (w i j) t).isLt _) q
  have sp : RCC15.Tree.Space (n:=oddFan t) (fun _ => f (t+1)) (f t*r) := by
    refine ⟨fun i j => ⟨_,lt i j _ (tag i j).isLt⟩,?_⟩
    intro i l j u eq
    have e : code i j=code l u := congrArg Fin.val eq
    have low (i j) : (tag i j).val*r ≤ code i j := Nat.le_add_right _ _
    have same : (tag i j).val=(tag l u).val := by
      rcases Nat.lt_trichotomy (tag i j).val (tag l u).val with v|v|v
      · have := lt i j _ v;have := low l u;omega
      · exact v
      · have := lt l u _ v;have := low i j;omega
    have a1 := hc _ _ (prior i j) (prior l u) (Fin.ext same)
    unfold code at e
    rw [same] at e
    obtain ⟨a2,a3⟩ := ok t _ _ a1 (Fin.ext (Nat.add_left_cancel e))
    rw [lab,lab] at a2
    subst l
    exact ⟨rfl,congrArg Fin.val ((Classical.choose_spec (pack i)).2 j u a3)⟩
  have le := (RCC15.Tree.spaceIff _ _).mp sp
  rw [copies,Nat.mul_comm (f t)] at le
  exact le

theorem memory {a : W → Path} (rich : Full a) {d : Stream} (mo : Mono d)
    {M : Nat} {state : Nat → W → Fin M} {s : W → Raw.Sent (inc d)}
    (ok : Valid a d state s) : Uniform d := by
  obtain ⟨_,h⟩ := interfaceFlow rich ok (M:=M) (fun i _ =>
    ⟨fun x _ => state i x, fun _ _ _ _ e => e⟩)
  exact forcesMargin mo h

def future (a : Path) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 3*future a t n + (a (t+n)).val

theorem tri (a : Path) (t : Nat) : (a t).val < 3 := by
  have u := (a t).isLt
  unfold oddFan at u;split at u <;> omega

theorem small (a : Path) (t n : Nat) : future a t n < 3^n := by
  induction n with
  | zero => simp [future]
  | succ n ih => rw [future,Nat.pow_succ];have := tri a (t+n);omega

theorem past (a b : Path) (t n : Nat)
    (p : ∀ i, i<t → a i=b i) (h : future a t n=future b t n) :
    ∀ i, i<t+n → a i=b i := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [future,future] at h
    have := tri a (t+n)
    have := tri b (t+n)
    intro i l
    by_cases u : i=t+n
    · subst i;exact Fin.ext (by omega)
    · exact ih (by omega) i (by omega)

theorem lookahead {a : W → Path} (rich : Full a) {d : Stream} (mo : Mono d)
    {state : Nat → W → X} {s : W → Raw.Sent (inc d)} (ok : Valid a d state s)
    (L : Nat) (locality : ∀ t i j, (∀ k, k<t+L → a i k = a j k) → state t i = state t j) :
    Uniform d := by
  have c : Limit a state (3^L) := by
    intro i z
    exact ⟨fun x _ => ⟨_,small (a x) i L⟩,fun x y hx hy e =>
      locality i x y (past _ _ _ _ (fun k h => (hx k h).trans (hy k h).symm) (congrArg Fin.val e))⟩
  obtain ⟨_,h⟩ := interfaceFlow rich ok c
  exact forcesMargin mo h
end RCC18.Interface

#print axioms RCC18.Interface.minimum
#print axioms RCC18.Interface.interfaceFlow
#print axioms RCC18.Interface.memory
#print axioms RCC18.Interface.tri
#print axioms RCC18.Interface.small
#print axioms RCC18.Interface.past
#print axioms RCC18.Interface.lookahead
