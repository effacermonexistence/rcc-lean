import VInterface
namespace RCC18.Block
open RCC17 (Path)
open RCC18.Time RCC18.Margin RCC18.Window RCC18.Interface
open RCC14.Deadline (oddFan)
open RCC16 (Stream Mono)

/- The time index is public. A state stores the rank of the remaining
   current block and the low bits received for the following block.
   The initial register is the preamble. -/
def rank (a : Path) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (a i).val + oddFan i * rank a (i+1) n

theorem rangeRank (a : Path) (i n : Nat) : rank a i n < paths i n := by
  induction n generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := Nat.mul_le_mul_left (oddFan i)
      (show rank a (i+1) n+1 ≤ paths (i+1) n from ih _)
    rw [Nat.mul_succ] at h
    rw [rank,paths]
    have := (a i).isLt;omega

theorem rankStep {a b : Path} {i n : Nat} (e : rank a i (n+1)=rank b i (n+1)) :
    a i=b i ∧ rank a (i+1) n=rank b (i+1) n := by
  rw [rank,rank] at e
  have h := congrArg (fun u => u%oddFan i) e
  dsimp only at h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (a i).isLt,Nat.mod_eq_of_lt (b i).isLt] at h
  rw [h] at e
  exact ⟨Fin.ext h,Nat.eq_of_mul_eq_mul_left (RCC17.positive _) (Nat.add_left_cancel e)⟩

theorem rankLocal (a b : Path) (i n : Nat) (eq : ∀ j, i≤j → j<i+n → a j=b j) :
    rank a i n=rank b i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [rank,rank,eq i (by omega) (by omega),ih (i+1) (by intros;apply eq <;> omega)]

def spent (d : Stream) (B i : Nat) := d i-d (base B i)
def futureBlock (B i : Nat) (x : Path) := rank x (base B i+B) B
def buffer (d : Stream) (B i : Nat) (x : Path) :=
  futureBlock B i x % 2^(spent d B i)
def packet (d : Stream) (B : Nat) (x : Path) : Raw.Sent (inc d) := fun i =>
  ⟨futureBlock B i x / 2^(spent d B i) % 2^(inc d i),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def pair (d : Stream) (B i : Nat) (x : Path) :=
  (rank x i (rem B i), buffer d B i x)

theorem push (d : Stream) (m : Mono d) (B i : Nat) (x y : Path)
    (prev : buffer d B i x=buffer d B i y) (send : packet d B x i=packet d B y i) :
    futureBlock B i x % 2^(d (i+1)-d (base B i)) =
    futureBlock B i y % 2^(d (i+1)-d (base B i)) := by
  have a := link B i
  have b := m (base B i) i (by omega)
  have c := m i (i+1) (by omega)
  have k : d (i+1)-d (base B i)=spent d B i+inc d i := by unfold spent inc;omega
  rw [k,Nat.pow_add,Nat.mod_mul,Nat.mod_mul (x:=futureBlock B i y)]
  unfold buffer at prev
  have p : futureBlock B i x / 2^(spent d B i) % 2^(inc d i) =
           futureBlock B i y / 2^(spent d B i) % 2^(inc d i) := congrArg Fin.val send
  rw [prev,p]

theorem correct (d : Stream) (m : Mono d) (B : Nat) (p : 0<B)
    (h : ∀ i, d i+B+2≤d (i+B)) : Valid id d (pair d B) (packet d B) := by
  intro t x y e z
  have r : rank x t (rem B t)=rank y t (rem B t) := congrArg Prod.fst e
  have v := push _ m B t x y (congrArg Prod.snd e) z
  rcases index B t p with ⟨u,l⟩|⟨u,l,a⟩
  · rw [l] at r
    refine ⟨(rankStep r).1,Prod.ext (rankStep r).2 ?_⟩
    change buffer d B (t+1) x=buffer d B (t+1) y
    unfold buffer spent futureBlock
    rw [u];exact v
  · rw [l] at r
    have s := h (base B t)
    rw [a] at s
    have sm (w : Path) : futureBlock B t w < 2^(d (t+1)-d (base B t)) :=
      Nat.lt_of_lt_of_le (rangeRank _ _ _) (Nat.le_trans (Window.count _ _).2
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.mod_eq_of_lt (sm x),Nat.mod_eq_of_lt (sm y)] at v
    have m0 : rem B (t+1)=B := by have := link B (t+1);unfold rem;omega
    unfold futureBlock at v
    rw [a] at v
    refine ⟨(rankStep (n:=0) r).1,?_⟩
    simp only [pair,m0,v,buffer,spent,u,Nat.sub_self,Nat.pow_zero,Nat.mod_one]

theorem nearby (d : Stream) (B t : Nat) (x y : Path)
    (e : ∀ j, j<t+2*B → x j=y j) : pair d B t x=pair d B t y := by
  have := link B t
  unfold pair buffer futureBlock
  rw [rankLocal x y t _ (by intros;apply e;unfold rem at *;omega),
      rankLocal x y (base B t+B) B (by intros;apply e;omega)]

def size (B : Nat) := 2^(B+2)
def state (d : Stream) (B i : Nat) (x : Path) : Fin (size B * size B) :=
  ⟨(pair d B i x).1 * size B + (pair d B i x).2,by
    have a : (pair d B i x).1 < size B := Nat.lt_of_lt_of_le (rangeRank _ _ _)
      (Nat.le_trans (Window.count _ _).2 (Nat.pow_le_pow_right (by decide) (by unfold rem;omega)))
    have b : (pair d B i x).2 < size B := Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.lt_of_lt_of_le (rangeRank _ _ _) (Window.count _ _).2)
    have h := Nat.mul_le_mul_right (size B) a
    rw [Nat.succ_mul] at h;omega⟩

theorem readState (d : Stream) (B i : Nat) (x y : Path)
    (e : state d B i x=state d B i y) : pair d B i x=pair d B i y := by
  have lt (z : Path) : (pair d B i z).2 < size B := Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    (Nat.lt_of_lt_of_le (rangeRank _ _ _) (Window.count _ _).2)
  have p := congrArg Fin.val e
  simp only [state] at p
  have u := congrArg (fun a => a%size B) p
  dsimp only at u
  rw [Nat.mul_comm _ (size B),Nat.mul_comm (pair d B i y).1,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt y)] at u
  rw [u] at p
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_right_cancel p)) u

def Bounded (d : Stream) := ∃ (M : Nat) (q : Nat → Path → Fin M) (s : Path → Raw.Sent (inc d)),
    Valid id d q s
def Preview (d : Stream) := ∃ (K L : Nat) (e : Path → Fin K) (s : Path → Raw.Sent (inc d)),
    (∀ h, Raw.Timely id e s h) ∧ ∀ t x y, (∀ i, i<t+L → x i=y i) →
      Raw.recordAt e s t x = Raw.recordAt e s t y

theorem stateIff (d : Stream) (m : Mono d) : Bounded d ↔ Uniform d := by
  constructor
  · rintro ⟨_,_,_,ok⟩;exact memory (fun x => ⟨x,rfl⟩) m ok
  · rintro ⟨B,p,h⟩
    refine ⟨_,state d B,packet d B,?_⟩
    intro t x y e z
    obtain ⟨a,b⟩ := correct d m B p h t x y (readState _ _ _ _ _ e) z
    exact ⟨a,by apply Fin.ext; simp only [state,b]⟩

theorem previewIff (d : Stream) (m : Mono d) : Preview d ↔ Uniform d := by
  constructor
  · rintro ⟨k,L,e,s,u,f⟩
    let Hist := fun t : Nat => Fin k × ((i : Fin t) → Fin (Raw.radix (inc d) i.val))
    let hist : Nat → Path → Sigma Hist := fun i x => ⟨i,Raw.recordAt e s i x⟩
    have ok : Valid id d hist s := by
      intro t i j r z
      have re : Raw.recordAt e s t i=Raw.recordAt e s t j :=
        eq_of_heq (Sigma.mk.inj r).2
      have h := (Raw.nextRecord e s t i j).mpr ⟨re,z⟩
      exact ⟨u (t+1) t (by omega) i j h,congrArg (Sigma.mk (β:=Hist) (t+1)) h⟩
    exact lookahead (fun x => ⟨x,rfl⟩) m ok L (fun i x y q => congrArg (Sigma.mk (β:=Hist) i) (f i x y q))
  · rintro ⟨B,p,h⟩
    let e := state d B 0
    let s := packet d B
    have step (t x y) (u : Raw.recordAt e s t x = Raw.recordAt e s t y) :
        pair d B t x=pair d B t y := by
      induction t with
      | zero => exact readState _ _ _ _ _ (congrArg Prod.fst u)
      | succ t ih =>
        obtain ⟨a,b⟩ := (Raw.nextRecord e s t x y).mp u
        exact (correct d m B p h t x y (ih a) b).2
    refine ⟨_,2*B,e,s,?_,?_⟩
    · intro n t _ x y eq
      obtain ⟨a,b⟩ := (Raw.nextRecord e s t x y).mp eq
      exact (correct d m B p h t x y (step t x y a) b).1
    · intro t x y a
      have eq := nearby d B 0 x y (fun j le => a j (by omega))
      refine Prod.ext (by change e x=e y;apply Fin.ext; simp only [e,state,eq]) ?_
      funext i
      have := link B i.val
      have c := rankLocal x y (base B i.val+B) B (by intros;apply a;omega)
      change packet d B x i.val = packet d B y i.val
      simp only [packet,futureBlock,c]
end RCC18.Block

#print axioms RCC18.Block.rangeRank
#print axioms RCC18.Block.rankStep
#print axioms RCC18.Block.rankLocal
#print axioms RCC18.Block.push
#print axioms RCC18.Block.correct
#print axioms RCC18.Block.nearby
#print axioms RCC18.Block.readState
#print axioms RCC18.Block.stateIff
#print axioms RCC18.Block.previewIff
