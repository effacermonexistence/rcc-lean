import Bridge
import Causality
import AuditDecode

namespace Cross.Compare
open Cross.Stream
open RCC17 (Path)
open RCC18.Time (inc smooth)
open Challenge.Clock (flat cal)
abbrev Works (d : Nat → Nat) (k : Nat) :=
  RCC18.Raw.Delivery id (id : Path → Path) (inc d) 1 k (fun _ => True)
def covered (d : Nat → Nat) (md : RCC16.Mono d) (k : Nat) (kp : 0<k) :=
  ∃ n, ∃ p : 0<n, (machine d md n k p kp).reserve
theorem convert (d : Nat → Nat) (md : RCC16.Mono d) (k : Nat) (kp : 0<k)
    (h : covered d md k kp) : Works d k := by
  obtain ⟨n,p,a⟩ := h
  let s := machine d md n k p kp
  exact ⟨fun _ => 0,
    fun x _ => (header s a (liftPath x),send s a (liftPath x)),
    fun t _ => toRCC d md n k p kp a t⟩
theorem sameCost (d : Nat → Nat) (md : RCC16.Mono d) (z : d 0=0)
    (k : Nat) (kp : 0<k) (h : covered d md k kp) (x : Path) :
    Challenge.Selector.incoming d k 0 x<k ∧
      Challenge.Decode.decode d k (Challenge.Selector.incoming d k 0 x)
        (Challenge.Selector.wire d k x) = x :=
  Challenge.Decode.exactReleased md z (convert d md k kp h) x

abbrev small := smooth flat
theorem monotone : RCC16.Mono small :=
  fun _ _ e => Nat.add_le_add e (Challenge.Clock.mono.1 _ _ e)
theorem usable : Works small 1 :=
  (RCC18.Time.transfer id id (fun x => ⟨x,rfl⟩) flat Challenge.Clock.mono.1 1 1).mpr
    Challenge.Clock.oldVsNew.1
theorem limitFails : ¬covered small monotone 1 (by decide) := by
  rintro ⟨n,p,h⟩
  let s := machine small monotone n 1 p (by decide)
  have a := (s.reserveIff.mp h) 2
  have e : s.mass 2 2 = n*1*2+n*3*1 := by
    rw [Wire.System.mass,Wire.System.mass,Wire.System.mass,Nat.zero_add];rfl
  rw [e] at a
  change n*1*2+n*3*1+4 ≤ n*1*4 at a
  omega
theorem strict :
    (∀ x : Path, Challenge.Selector.incoming small 1 0 x<1 ∧
      Challenge.Decode.decode small 1 (Challenge.Selector.incoming small 1 0 x)
        (Challenge.Selector.wire small 1 x)=x) ∧
    ¬covered small monotone 1 (by decide) ∧
    ¬RCC18.Causal.Now small :=
  ⟨Challenge.Decode.exactReleased monotone rfl usable,limitFails,
   Challenge.Clock.oldVsNew.2.2.2⟩

theorem plateau (n : Nat) (p : 0<n) :
    let s := machine small monotone n 1 p (by decide)
    ∀ b, 2≤b → s.N*s.D b < s.F b := by
  intro s b l
  induction l with
  | refl =>
    change n*4 < s.F 2
    rw [Wire.System.F,Wire.System.F,Wire.System.F,Nat.zero_mul,Nat.zero_add]
    change n*4 < n*1*2+n*3
    omega
  | @step j _ ih =>
    have e : s.D (j+1)=s.D j*s.r.n j (j+1) := s.r.chain _ _ _ (by omega) (by omega)
    rw [Wire.System.F,e,←Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (s.r.pos ..)) (Nat.le_add_right ..)
theorem noFirstSlot (n : Nat) (p : 0<n) (a : Nat) (l : 1≤a) :
    let s := machine small monotone n 1 p (by decide)
    Wire.slots 1 (s.r.n 0 (a+1)) (Wire.cost (s.t.n 0 (a+1)) (s.grids 0 (a+1) a))
      (s.t.n 0 (a+1)) = 0 := by
  intro s
  have h := plateau n p (a+1) (by omega)
  let T := s.t.n 0 (a+1)
  let C := Wire.cost T (s.grids 0 (a+1) a)
  have e : s.F (a+1)=n*(C+T) := by
    have f := s.account 0 (a+1) a (by omega)
    rw [Nat.zero_add,Wire.System.F,Nat.zero_mul,Nat.zero_add] at f
    rw [Wire.System.F,f,Nat.mul_add]
    change n*s.t.n 0 0*C+n*T=_
    rw [s.t.one,Nat.mul_one]
  change s.N*s.D (a+1)<s.F (a+1) at h
  rw [e] at h
  have u : s.r.n 0 (a+1)<C+T := Nat.lt_of_mul_lt_mul_left h
  have pt : 0<T := s.t.pos ..
  apply Nat.div_eq_of_lt
  change 1*s.r.n 0 (a+1)+1-C < T+1
  omega

theorem seedFailure (n : Nat) (p : 0<n) :
    let s := machine small monotone n 1 p (by decide)
    Wire.System.v (s.seed)=0 := by
  intro s
  let x := s.seed
  have tg : Wire.System.target x = max 1 (2*1*(n*1)*1*1/1+1) := rfl
  have lo : 1 < Wire.System.target x := by rw [tg];omega
  have big : Wire.System.target x ≤ Wire.System.T x := by
    unfold Wire.System.T Wire.System.stop Wire.System.len
    apply Wire.System.found (fun k => s.t.n x.a (x.a+k+1))
    simp only [Nat.zero_add]
    rw [Nat.add_right_comm];exact s.large _ _
  have l : 1 ≤ Wire.System.len x := by
    by_cases e : Wire.System.len x=0
    · unfold Wire.System.T Wire.System.stop at big
      rw [e] at big
      have z : s.t.n x.a (x.a+0+1)=1 := by
        change 3^(Wire.tri 1-Wire.tri 0)=1
        decide
      omega
    omega
  change Wire.System.v x=0
  have y : Wire.System.stop x=Wire.System.len x+1 := by
    unfold Wire.System.stop;rw [show x.a=0 from rfl,Nat.zero_add]
  unfold Wire.System.v Wire.System.T Wire.System.R Wire.System.levels
  rw [y];exact noFirstSlot n p _ l

end Cross.Compare

#print axioms Cross.Compare.convert
#print axioms Cross.Compare.sameCost
#print axioms Cross.Compare.monotone
#print axioms Cross.Compare.usable
#print axioms Cross.Compare.limitFails
#print axioms Cross.Compare.strict
#print axioms Cross.Compare.plateau
#print axioms Cross.Compare.noFirstSlot
#print axioms Cross.Compare.seedFailure
