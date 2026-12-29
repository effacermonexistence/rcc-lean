module
public import Transfer18
@[expose] public section

namespace Cross.Run
open RCC16 (Stream Mono Gap chunk tiny factorC Flat)
open RCC14.Deadline (width oddFan)
open RCC18.Time (inc smooth widthStep)
open RCC18.Raw (w live radix need messages)
open RCC15.Clock (drift count)

def U (g : Stream) (H : Nat) := w (inc (smooth g)) H
def price (g : Stream) (H i : Nat) := 2^(smooth g H - g i)
def P (g : Stream) (H i : Nat) := width i * 2^(smooth g H-smooth g i)
def F (g : Stream) (H i : Nat) := P g H i * U g H i
def weight (g : Stream) (H : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => weight g H t + price g H (t+1)
def exit (g : Stream) (H i : Nat) := if i=H ∨ g (i+1)≠g i then 1 else 0
def bill (g : Stream) (H : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => bill g H t + exit g H (t+1)*(price g H (t+1)*2^(g (t+1)/2))
variable {g : Stream} {H i j n : Nat}
theorem envelope (mo : Mono (smooth g)) (l : i≤H) :
    P g H i ≤ price g H i ∧ price g H i ≤ 3*P g H i := by
  have z := mo i H l
  have e : price g H i=2^i*2^(smooth g H-smooth g i) := by
    unfold price;rw [←Nat.pow_add];congr 1;unfold smooth at *;omega
  rw [e];unfold P
  rw [←Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (RCC14.Deadline.band i).1,
    Nat.mul_le_mul_right _ (RCC14.Deadline.band i).2⟩
theorem rise (mo : Mono (smooth g)) (l : i<H) :
    P g H (i+1)*radix (inc (smooth g)) i=oddFan i*P g H i := by
  have := mo i (i+1) (by omega)
  have := mo (i+1) H l
  unfold P radix inc
  rw [widthStep,Nat.mul_assoc _ (2^_),←Nat.pow_add,
    show smooth g H-smooth g (i+1)+(smooth g (i+1)-smooth g i)=smooth g H-smooth g i by omega]
  ac_rfl
theorem ceilStep (g : Stream) (l : i<H) :
    let a := oddFan i*U g H (i+1)
    let b := radix (inc (smooth g)) i
    a ≤ b*U g H i ∧ b*U g H i < a+b := by
  let a := oddFan i*U g H (i+1)
  let b := radix (inc (smooth g)) i
  have e : U g H i = (a+(b-1))/b := by
    unfold a b U w
    rw [show H-i=H-(i+1)+1 by omega,need]
  have pos : 0<b := RCC18.Raw.radixPos .. 
  have x := Nat.mul_div_le (a+(b-1)) b
  have y := Nat.mod_lt (a+(b-1)) pos
  have z := Nat.mod_add_div (a+(b-1)) b
  change a ≤ b*U g H i ∧ b*U g H i < a+b
  rw [e];omega
theorem down (mo : Mono (smooth g)) (l : i≤j) (r : j≤H) : F g H j ≤ F g H i := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases a : i=j+1
    · rw [a];exact Nat.le_refl _
    apply Nat.le_trans _ (ih (by omega) (by omega))
    have m := Nat.mul_le_mul_left (P g H (j+1)) (ceilStep g r).1
    rw [Nat.mul_left_comm _ (oddFan j),←Nat.mul_assoc _ (radix _ _),rise mo r,Nat.mul_assoc] at m
    exact Nat.le_of_mul_le_mul_left m (RCC17.positive _)
theorem size (mo : Mono (smooth g)) (l : i≤H) :
    U g H i ≤ 3*U g H 0*2^(g i) := by
  have u := Nat.mul_le_mul_right (U g H i) (envelope mo l).2
  rw [Nat.mul_assoc] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_left 3 (down mo (Nat.zero_le _) l))
  have e : price g H i * 2^(g i) = 2^(smooth g H) := by
    have := mo _ _ l
    unfold price;rw [←Nat.pow_add,Nat.sub_add_cancel (by unfold smooth at *;omega)]
  have top : P g H 0 ≤ 2^(smooth g H) := by
    unfold P;rw [width,Nat.one_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0<price g H i from Nat.two_pow_pos _)
  apply Nat.le_trans v
  unfold F
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (U g H 0) top))
  rw [←e];exact Nat.le_of_eq (by ac_rfl)
theorem flatStep (mo : Mono (smooth g)) (l : i<H) (e : g (i+1)=g i) :
    oddFan i*P g H i=2*P g H (i+1) ∧
    oddFan i*U g H (i+1) ≤ 2*U g H i ∧ 2*U g H i < oddFan i*U g H (i+1)+2 := by
  have rb : radix (inc (smooth g)) i=2 := by
    unfold radix inc smooth
    rw [e,show i+1+g i-(i+g i)=1 by omega]
  have b:=rise mo l
  have c:=ceilStep g l
  rw [rb,Nat.mul_comm] at b
  dsimp only at c
  rw [rb] at c
  exact ⟨b.symm,c⟩

def FlatIn (g : Stream) (i n : Nat) := ∀ j,j≤n → g (i+j)=g i

theorem bulk (mo : Mono (smooth g)) (A : Nat) (sep : Gap A) (i H : Nat) :
    ∃ n, 0<n ∧ (n=tiny A ∨ n*n≤U g H i) ∧ (i+n≤H → FlatIn g i n →
      price g H i*n+6*factorC A*F g H (i+n) ≤ 6*factorC A*F g H i) := by
  obtain ⟨n,p,b,k⟩ := chunk A sep (U g H i) (live ..)
  refine ⟨n,p,b,fun l eq => ?_⟩
  let u := fun j => U g H (i+j)
  let e := fun j => 2*u j-oddFan (i+j)*u (j+1)
  let t := fun j => P g H (i+j)
  have same (j) (a : j<n) : g (i+j+1)=g (i+j) := (eq (j+1) a).trans (eq j (by omega)).symm
  have f : Flat i n u e := by
    intro j hj
    have q := (flatStep mo (show i+j<H by omega) (same j hj)).2
    unfold e u;rw [←Nat.add_assoc];omega
  have run : RCC15.Clock.Run t u (fun j => oddFan (i+j)) e (price g H i) n := by
    intro j hj
    have q := envelope mo (show i+j≤H by omega)
    have pe : price g H (i+j)=price g H i := by simp [price,eq j (by omega)]
    rw [pe] at q
    exact ⟨q.1,q.2,(flatStep mo (by omega : i+j<H) (same j hj)).1,f j hj⟩
  have paid := k i H u e l f rfl (live ..)
  have g1 := Nat.mul_le_mul_left (price g H i) paid
  have g2 := Nat.mul_le_mul_left (factorC A) (drift run 0 n (by omega)).2
  change price g H i*n+6*factorC A*(t n*u n) ≤ 6*factorC A*(t 0*u 0)
  simp only [Nat.zero_add,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at g1 g2 ⊢
  omega

theorem escape (g : Stream) (i H n : Nat) (p : 0<n) (u : i≤H)
    (bad : ¬ (i+n≤H ∧ FlatIn g i n)) :
    ∃ m, m<n ∧ i+m≤H ∧ FlatIn g i m ∧ exit g H (i+m)=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : i+n≤H ∧ FlatIn g i n
    · refine ⟨n,by omega,b.1,b.2,?_⟩
      have h : i+n=H ∨ g (i+n+1)≠g (i+n) := by
        by_cases t : i+n=H
        · exact .inl t
        right;intro e
        refine bad ⟨by omega,fun j l => ?_⟩
        by_cases a : j=n+1
        · rw [a,←Nat.add_assoc,e];exact b.2 n (by omega)
        exact b.2 j (by omega)
      simp [exit,h]
    · have pn : 0<n := by
        by_cases a : n=0
        · subst n
          exact False.elim (b ⟨u,fun j l => by simp [show j=0 by omega]⟩)
        omega
      obtain ⟨m,e,c,h⟩ := ih pn b
      exact ⟨m,by omega,c,h⟩

theorem runWeight (l : 0<i) (eq : FlatIn g i n) (H) :
    weight g H (i+n) = weight g H (i-1) + price g H i*(n+1) := by
  induction n with
  | zero =>
    cases i with
    | zero => omega
    | succ j => simp [weight]
  | succ n ih =>
    have p : price g H (i+n+1)=price g H i := by
      unfold price;rw [Nat.add_assoc,eq (n+1) (by omega)]
    rw [←Nat.add_assoc,weight,p,ih (fun j u => eq j (by omega)),Nat.mul_succ (price g H i) (n+1)]
    omega
theorem before (l : 0<i) (p : 0<n) (eq : FlatIn g i n) (H) :
    weight g H (i+n-1) = weight g H (i-1)+price g H i*n := by
  have h := runWeight (g:=g) (n:=n-1) l (fun j u => eq j (by omega)) H
  rwa [show i+(n-1)=i+n-1 by omega,show n-1+1=n by omega] at h
theorem billMono (g : Stream) (H i j : Nat) (e : i≤j) : bill g H i ≤ bill g H j := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [bill];exact Nat.le_trans ih (Nat.le_add_right ..)
theorem pays (l : 0<i) (eq : FlatIn g i n) (h : exit g H (i+n)=1) :
    bill g H (i-1)+price g H i*2^(g i/2) ≤ bill g H (i+n) := by
  have q : bill g H (i+n)=bill g H (i+n-1)+exit g H (i+n)*(price g H (i+n)*2^(g (i+n)/2)) := by
    cases e : i+n with
    | zero => omega
    | succ t => simp [bill]
  rw [q,h,Nat.one_mul,show price g H (i+n)=price g H i by simp [price,eq n (by omega)],
    eq n (by omega)]
  exact Nat.add_le_add_right (billMono g H (i-1) (i+n-1) (by omega)) _
theorem small (mo : Mono (smooth g)) (l : i≤H) {A R : Nat}
    (r : U g H 0 ≤ R*R) (b : n=tiny A ∨ n*n≤U g H i) :
    n ≤ (tiny A+3)*R*2^(g i/2) := by
  have v : 0<U g H 0 := live ..
  have p : 0<R := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le v r)
  rcases b with b|b
  · rw [b]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ p) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  have m : 2^(g i) ≤ (2^(g i/2)*2^(g i/2))*2 := by
    rw [←Nat.pow_add,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.le_trans (Nat.le_trans b (size mo l))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 r) m)
  have u : n*n ≤ (3*R*2^(g i/2))*(3*R*2^(g i/2)) := by
    apply Nat.le_trans t
    apply Nat.le_trans (Nat.mul_le_mul_left (3*(R*R))
      (Nat.mul_le_mul_left (2^(g i/2)*2^(g i/2)) (show 2≤3 by decide)))
    exact Nat.le_of_eq (by ac_rfl)
  have x : n≤3*R*2^(g i/2) := by
    apply Nat.le_of_not_lt;intro z;exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_lt_of_lt z z) u
  exact Nat.le_trans x (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

theorem sumBound (mo : Mono (smooth g)) (A : Nat) (sep : Gap A) (H R : Nat)
    (r : U g H 0 ≤ R*R) (fuel i : Nat) (p : 0<i) (q : H < i+fuel) :
    weight g H H + (tiny A+3)*R*bill g H (i-1) ≤
      weight g H (i-1)+6*factorC A*F g H i+(tiny A+3)*R*bill g H H ∨ H<i := by
  induction fuel generalizing i with
  | zero => right;omega
  | succ fuel ih =>
    by_cases out : H<i
    · exact .inr out
    have l : i≤H := by omega
    left
    obtain ⟨n,hn,b,v⟩ := bulk mo A sep i H
    by_cases s : i+n≤H ∧ FlatIn g i n
    · have wt := before p hn s.2 H
      have paid := v s.1 s.2
      have prior := (ih (i+n) (by omega) (by omega)).resolve_right (by omega)
      have incb := Nat.mul_le_mul_left ((tiny A+3)*R) (billMono g H (i-1) (i+n-1) (by omega))
      omega
    · obtain ⟨m,lt,t,flat,jump⟩ := escape g i H n hn l s
      have wt := runWeight p flat H
      have cap := small mo l r b
      have w := Nat.mul_le_mul_left (price g H i) (Nat.le_trans (show m+1≤n from lt) cap)
      rw [Nat.mul_left_comm (price g H i)] at w
      have fee := Nat.mul_le_mul_left ((tiny A+3)*R) (pays p flat jump)
      rw [Nat.mul_add] at fee
      by_cases last : i+m=H
      · rw [last] at fee wt
        have eq : price g H i*m.succ = price g H i*(m+1) := rfl
        omega
      have prev := (ih (i+m+1) (by omega) (by omega)).resolve_right (by omega)
      rw [Nat.add_sub_cancel] at prev
      have f := Nat.mul_le_mul_left (6*factorC A) (down mo (show i≤i+m+1 by omega) (by omega : i+m+1≤H))
      omega
theorem discrete (mo : Mono (smooth g)) (z : g 0=0) (A : Nat) (sep : Gap A) (H R : Nat)
    (r : U g H 0 ≤ R*R) :
    weight g H H ≤ 6*factorC A*(2^(smooth g H)*U g H 0)+(tiny A+3)*R*bill g H H := by
  cases H with
  | zero => exact Nat.zero_le _
  | succ H =>
    have t := (sumBound mo A sep (H+1) R r (H+1) 1 (by decide) (by omega)).resolve_right (by omega)
    simp only [Nat.sub_self,show bill g (H+1) 0=0 from rfl,show weight g (H+1) 0=0 from rfl,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at t
    have v := Nat.mul_le_mul_left (6*factorC A) (down mo (Nat.zero_le 1) (Nat.le_add_left 1 H))
    have e : F g (H+1) 0 = 2^(smooth g (H+1))*U g (H+1) 0 := by
      unfold F P;rw [width,Nat.one_mul,show smooth g 0=0 by simp [smooth,z],Nat.sub_zero]
    rw [e] at v
    exact Nat.le_trans t (Nat.add_le_add_right v _)

end Cross.Run

#print axioms Cross.Run.envelope
#print axioms Cross.Run.rise
#print axioms Cross.Run.ceilStep
#print axioms Cross.Run.down
#print axioms Cross.Run.size
#print axioms Cross.Run.flatStep
#print axioms Cross.Run.bulk
#print axioms Cross.Run.escape
#print axioms Cross.Run.runWeight
#print axioms Cross.Run.before
#print axioms Cross.Run.billMono
#print axioms Cross.Run.pays
#print axioms Cross.Run.small
#print axioms Cross.Run.sumBound
#print axioms Cross.Run.discrete
