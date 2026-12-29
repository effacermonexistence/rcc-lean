import Phases
import Parameters

namespace RCC16
open RCC14.Deadline RCC15.Clock RCC15.Pressure

def Gap (A : Nat) := ∀ s n a : Nat, 0<s → 0<n → n≤2^(5*s) → a≤n → 3^a<2^n →
    2^n ≤ 2^(A*s)*(2^n-3^a)

theorem clockSpacing (A H s i n : Nat) (sep : Gap A) (ps : 0<s)
    (le : i+n≤H) (pn : 0<n) (b : n≤2^(5*s)) :
    2^H ≤ mult A s * (clk H i - clk H (i+n)) ∨ clk H i < clk H (i+n) := by
  have t := scale i n H le
  have y := (rangeClk i H (by omega)).2
  have pos : 0<clk H i := by have := Nat.two_pow_pos H;omega
  have ne : 3^(jumps i n) ≠ 2^n := by
    have odd (x : Nat) : 3^x%2=1 := by
      induction x with
      | zero => decide
      | succ x ih => rw [Nat.pow_succ];omega
    have u := odd (jumps i n)
    cases n with
    | zero => omega
    | succ n => rw [Nat.pow_succ];omega
  by_cases c : 3^(jumps i n)<2^n
  · left
    have h := Nat.mul_le_mul_right (clk H i) (sep s n _ ps pn b (jumpCap i n) c)
    rw [Nat.mul_assoc (2^(A*s)),Nat.sub_mul,t,←Nat.mul_sub,Nat.mul_left_comm (2^(A*s))] at h
    have q := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos n)
    unfold mult;rw [Nat.mul_assoc];omega
  · right
    have h := Nat.mul_lt_mul_of_pos_right (show 2^n < 3^(jumps i n) by omega) pos
    rw [t] at h
    exact Nat.lt_of_mul_lt_mul_left h

def bits (e : Nat → Nat) (i : Nat) : Nat → List Bool
  | 0 => []
  | l+1 => decide (e i = 1) :: bits e (i+1) l

def Flat (a N : Nat) (u e : Nat → Nat) :=
  ∀ i, i<N → oddFan (a+i)*u (i+1)+e i=2*u i ∧ e i≤1

theorem flatRun {a N H : Nat} {u e : Nat → Nat} (h : Flat a N u e) (le : a+N≤H) :
    Run (fun i => clk H (a+i)) u (fun i => oddFan (a+i)) e (2^H) N := by
  intro i hi
  have d := rangeClk (a+i) H (by omega)
  exact ⟨d.1,Nat.le_of_lt d.2,by dsimp only;rw [←Nat.add_assoc];exact tick _ _ (by omega),h i hi⟩

theorem bitsLength (e : Nat → Nat) (i l) : (bits e i l).length=l := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => rw [bits,List.length_cons,ih]

theorem countAdd (e : Nat → Nat) (i l r) : count e i (l+r)=count e i l+count e (i+l) r := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    rw [←Nat.add_assoc l, count,ih,count]
    simp only [Nat.add_assoc]

theorem segment {a N : Nat} {u e : Nat → Nat} (h : Flat a N u e)
    (i l : Nat) (le : i+l≤N) :
    Chain (u i) (u (i+l)) (word (a+i) l) (bits e i l) ∧
      ones (bits e i l) = count e i l := by
  induction l generalizing i with
  | zero => exact ⟨.nil _,rfl⟩
  | succ l ih =>
    obtain ⟨x,y⟩ := ih (i+1) (by omega)
    have d := h i (by omega)
    have eq : digit (decide (e i=1))=e i := by unfold digit;split <;> simp only [decide_eq_true_eq] at * <;> omega
    rw [word,bits,ones,eq]
    rw [show i+(l+1)=i+1+l by omega, Nat.add_assoc a i 1]
    constructor
    · exact .step _ _ _ _ _ _ _ (by rw [eq,←(factor _).1];exact d.1.symm) x
    · rw [y,show l+1=1+l by omega,countAdd,count,count];simp only [Nat.add_zero, Nat.zero_add]

theorem limits {a N H : Nat} {u e : Nat → Nat} (h : Flat a N u e) (le : a+N≤H)
    (M t : Nat) (mp : 6*M+3*N≤2*u 0) (tN : t≤N) : M≤u t ∧ u t≤3*u 0 := by
    have r := flatRun h le
    have d := drift r 0 t (by omega)
    simp only [Nat.zero_add,Nat.add_zero] at d
    have l := rangeClk a H (by omega)
    have z := rangeClk (a+t) H (by omega)
    have x := Nat.mul_le_mul_right (u 0) l.1
    have y := Nat.mul_le_mul_right (u t) z.1
    have x' := Nat.mul_le_mul_right (u 0) (Nat.le_of_lt l.2)
    have y' := Nat.mul_le_mul_right (u t) (Nat.le_of_lt z.2)
    rw [Nat.mul_assoc] at x' y'
    have const := Nat.mul_le_mul_left (2^H) mp
    rw [Nat.mul_add,Nat.mul_left_comm _ 6,Nat.mul_left_comm (2^H) 3,Nat.mul_left_comm (2^H) 2] at const
    have small := Nat.mul_le_mul_left (2^H) tN
    constructor
    · exact Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos H)
    · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos H)
      rw [Nat.mul_left_comm _ 3];omega

private theorem pack {a N H : Nat} {u e : Nat → Nat} (h : Flat a N u e) (le : a+N≤H)
    (J L K M w c : Nat) (pl : 0<L) (pj : 0<J) (pw : 0<w)
    (sizeN : N=J*L) (v : ∀ t, t≤N → M≤u t ∧ u t<2^L)
    (spread : ∀ i n, i+n≤N → 0<n → n≤N →
      2^H ≤ K*(clk H (a+i)-clk H (a+(i+n))) ∨ clk H (a+i)<clk H (a+(i+n)))
    (m : K*N<M) (dens : 2*((L+1)*(w+1)^L)≤J*w^(L-c)) :
    J*c ≤ 2*count e 0 N := by
  have r := flatRun h le
  have lN : L≤N := by have := Nat.mul_le_mul_right L pj;omega
  obtain ⟨fs,fl,good⟩ := catalogue H L (by omega)
  let sample := fun t => if d : L≤t ∧ t≤N then
    (⟨u (t-L),u t,(word (a+(t-L)) L,bits e (t-L) L),by
      have z := (segment h (t-L) L (by omega)).1
      rw [Nat.sub_add_cancel d.1] at z
      exact z⟩ : Block)
    else ⟨0,0,([],[]),.nil _⟩
  let time := fun j => (j+1)*L
  let times := (List.range J).map time
  have inside (t) (mt : t∈times) : L≤t ∧ t≤N := by
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp mt
    have := Nat.mul_le_mul_right L (List.mem_range.mp b)
    unfold time;rw [Nat.succ_mul] at *;omega
  have get (t) (mt : t∈times) : (sample t).finish=u t := by simp [sample,inside t mt]
  have cap := largeBlock r (Nat.two_pow_pos _) sample times fs K M N L c w pw
    (fun i m => ⟨get i m,(inside i m).2⟩)
    (by intro i m;simp [sample,inside i m,bitsLength])
    (by intro i m;have b := inside i m;simpa [sample,b] using good (a+(i-L)) (by omega))
    (by intro i m;rw [get _ m]; exact (v _ (inside i m).2).1)
    (by intro i m;rw [get _ m]; exact (v _ (inside i m).2).2)
    (by
      have chain : times.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun x => Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ x) pl
      apply List.Pairwise.imp_of_mem _ chain
      intro i j _ hj lt;exact ⟨lt,by have := inside j hj;omega⟩)
    spread m (by simp only [fl,times,List.length_map,List.length_range];exact dens)
  have pay (j) (lim : j≤J) :
      sum paid (((List.range j).map time).map (fun i => (sample i).key)) = count e 0 (j*L) := by
    induction j with
    | zero => simp [sum,count]
    | succ j ih =>
      have m : time j ∈ times := List.mem_map.mpr ⟨_,List.mem_range.mpr lim,rfl⟩
      have e' := inside _ m
      have z : paid (sample (time j)).key = count e (j*L) L := by
        have t := (segment h (j*L) L (by unfold time at e';rw [Nat.succ_mul] at e';omega)).2
        have eq : time j-L=j*L := by unfold time;rw [Nat.succ_mul];omega
        simp [paid,sample,e',eq,t]
      have app (x y : List Key) : sum paid (x++y)=sum paid x+sum paid y := by
        induction x with
        | nil => simp [sum]
        | cons k xs step => simp [sum,step,Nat.add_assoc]
      rw [List.range_succ,List.map_append,List.map_append,app,ih (by omega),Nat.succ_mul,countAdd]
      simp [sum,z]
  have w := pay J (Nat.le_refl _)
  rw [←sizeN] at w
  rw [show times.length=J by simp [times]] at cap
  have w2 : sum paid ((times.map sample).map Block.key) = count e 0 N := by rw [List.map_map];exact w
  rw [w2] at cap
  exact cap

private theorem fromPack {N J L C T E : Nat} (n : N=J*L) (u : L ≤ C*T) (cap : J*T ≤ 2*E) :
    N ≤ 2*C*E := by
  have y := Nat.mul_le_mul_left J u
  have d := Nat.mul_le_mul_left C cap
  rw [Nat.mul_left_comm J] at y
  rw [Nat.mul_left_comm C 2] at d
  rw [Nat.mul_assoc 2]
  exact Nat.le_trans (Nat.le_of_eq n) (Nat.le_trans y d)

theorem many {a N H : Nat} {u e : Nat → Nat} (h : Flat a N u e) (le : a+N≤H)
    (A s : Nat) (sep : Gap A) (big : cutoff A ≤ s)
    (lo : 2^(F A*s) ≤ u 0) (hi : u 0 < 2^(F A*(s+1))) (length : N=window A s) :
    N ≤ (2*(D A*(2*p A)))*count e 0 N := by
  let L := size A s
  let J := groups A s
  have sl : 0<s := by unfold cutoff at big;omega
  have pl : 0<L := Nat.mul_pos (by unfold D;omega) sl
  have pj : 0<J := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) (Nat.succ_pos L)) (Nat.pow_pos (by decide))
  have sizeN : N=J*L := length

  have q := parameter A s (u 0) big lo hi
  let M := mult A s*N+1
  have v (t) (tN : t≤N) : M≤u t ∧ u t<2^L := by
    have d := limits h le M t (by unfold M;rw [length];exact q.2.1) tN
    exact ⟨d.1,Nat.lt_of_le_of_lt d.2 q.1⟩
  have kp : 0<p A := by unfold p D;omega
  have sp (i n : Nat) (t : i+n≤N) (c : 0<n) (w : n≤N) :
      2^H ≤ mult A s*(clk H (a+i)-clk H (a+(i+n))) ∨ clk H (a+i)<clk H (a+(i+n)) := by
    rw [←Nat.add_assoc a i n]
    exact clockSpacing A H s _ n sep sl (Nat.le_trans (by rw [Nat.add_assoc];exact Nat.add_le_add_left t a) le) c
      (Nat.le_trans w (by rw [length];exact (room A s big).2))
  have cap := pack h le J L (mult A s) M (p A) (s/p A) pl pj kp sizeN v sp
    (Nat.lt_succ_self _) (entropy A s)
  exact fromPack sizeN q.2.2.2 cap
end RCC16

#print axioms RCC16.clockSpacing
#print axioms RCC16.flatRun
#print axioms RCC16.bitsLength
#print axioms RCC16.countAdd
#print axioms RCC16.segment
#print axioms RCC16.limits
#print axioms RCC16.many
