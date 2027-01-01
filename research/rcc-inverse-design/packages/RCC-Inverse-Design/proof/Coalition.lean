import Trains

namespace Arrow.Trains
open Nine.Sep
abbrev period (x : Bits) := Nine.ISEI.repeats x
variable {n p k : Nat} {x y : Bits}

theorem primitive (g : 3≤n) (h : Legal n x) :
    ∃ p, 3≤p ∧ p∣n ∧ ∀ k, period x k → p∣k := by
  obtain ⟨s,⟨pos,per⟩,least⟩ := Nine.TDR.least
    (fun j => 0<j ∧ period x j) ⟨n,by omega,h.cyc⟩
  have three : 3≤s := by
    obtain ⟨i,e⟩ := h.live
    have a := h.space i e
    have l := per i
    rw [e] at l
    by_cases m : s=1
    · rw [m,a.1] at l;contradiction
    by_cases j : s=2
    · rw [j,a.2] at l;contradiction
    omega
  have divides (k) (f : period x k) : s∣k := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases z : k%s=0
    · exact z
    have rem : period x (k%s) := by
      intro i
      calc
        _ = x (i+k%s+(k/s)*s) := (cycles per _ _).symm
        _ = x (i+k) := by rw [Nat.add_assoc,Nat.mul_comm (k/s),Nat.mod_add_div]
        _ = _ := f i
    have := least _ ⟨by omega,rem⟩
    have := Nat.mod_lt k pos
    omega
  exact ⟨s,three,divides n h.cyc,divides⟩

theorem scale (h : period x p) (e : p∣k) : period x k := by
  obtain ⟨i,rfl⟩ := e
  intro t
  rw [Nat.mul_comm p i,cycles h]

def regular (p : Nat) : Bits := fun t => decide (t%p=0)

theorem regularPeriod (p : Nat) : period (regular p) p := by
  intro i;simp [regular,Nat.add_mod_right]

theorem legalRegular (d : 3≤p) (u : p∣n) : Legal n (regular p) := by
  refine ⟨scale (regularPeriod p) u,⟨0,by simp [regular]⟩,?_⟩
  intro i h
  simp [regular] at h
  have v : Nine.ISEI.repeats (regular p) p := regularPeriod p
  have agree (j) : regular p (i+j) = regular p j := by
    rw [Nat.add_comm i]
    have eq := Nat.mod_add_div i p
    rw [h,Nat.zero_add] at eq
    have k := cycles v j (i/p)
    rw [Nat.mul_comm (i/p),eq] at k
    exact k
  rw [agree 1,agree 2]
  simp [regular,Nat.mod_eq_of_lt (by omega : 1<p),Nat.mod_eq_of_lt (by omega : 2<p)]

-- No hidden model parameter reaches the classifier: it is given
-- only labeled firing bits at the installed sites, from one circuit.
def view (n : Nat) (S : Nat → Prop) (x : Bits) (d : Bool) :=
  fun i : {j // S j} => fun t : Fin n => listen n (row n x d 0) i.val t.val

def solves (n : Nat) (S : Nat → Prop) :=
  ∃ f : ({j // S j} → Fin n → Bool) → Bool,
    ∀ x d, Legal n x → f (view n S x d)=d

def aliases (n : Nat) (S : Nat → Prop) :=
  ∃ p, 3≤p ∧ p∣n ∧ ∀ i j, S i → S j → p∣2*(j-i)

theorem projection (g : 3≤n) (h : Legal n x) (l : Legal n y)
    (i : Nat) (hi : i<n)
    (eq : ∀ t<n, listen n (row n x true 0) i t=listen n (row n y false 0) i t) :
    ∀ t, x t=y (t+2*i) := by
  have k : skip x (n-i)=skip y i := by
    apply Nine.ISEI.block (translate h.cyc _) (translate l.cyc _) (by omega : 0<n)
    intro t a
    have e := eq t a
    rw [tap g h true t i hi,tap g l false t i hi] at e
    exact e
  intro t
  have a := congrFun k (t+i)
  unfold skip at a
  rwa [show t+i+(n-i)=t+n by omega,h.cyc,show t+i+i=t+2*i by omega] at a

theorem sound {S : Nat → Prop} (g : 3≤n) (valid : ∀ i, S i → i<n)
    (h : Legal n x) (l : Legal n y) (eq : view n S x true = view n S y false) :
    aliases n S := by
  have loc (i) (v : S i) := projection g h l i (valid i v)
    (fun t u => congrFun (congrFun eq ⟨i,v⟩) ⟨t,u⟩)
  obtain ⟨q,a,b,c⟩ := primitive g l
  refine ⟨q,a,b,?_⟩
  intro i j m k
  by_cases less : j≤i
  · rw [Nat.sub_eq_zero_of_le less,Nat.mul_zero]
    exact Nat.dvd_zero _
  apply c
  intro t
  have hi := valid i m
  let z := t+n+n-2*i
  have v := (loc j k z).symm.trans (loc i m z)
  rw [show z+2*j=(t+2*(j-i))+n+n by unfold z;omega,
      show z+2*i=t+n+n by unfold z;omega,l.cyc,l.cyc,l.cyc,l.cyc] at v
  exact v

-- The converse actually aliases the whole infinite observation, not
-- just the n samples used in the positive theorem.
theorem everlasting {S : Nat → Prop} (g : 3≤n) (valid : ∀ i, S i → i<n)
    (root : Nat) (mem : S root) (minimal : ∀ i, S i → root≤i)
    (bad : aliases n S) :
    ∃ x y, Legal n x ∧ Legal n y ∧ ∀ i, S i → ∀ t,
      listen n (row n x true 0) i t=listen n (row n y false 0) i t := by
  obtain ⟨q,a,b,c⟩ := bad
  have h := legalRegular a b
  have k := shifted (by omega : 0<n) h (2*(n-root))
  refine ⟨_,_,h,k,?_⟩
  intro i z t
  have hi := valid i z
  have r := minimal i z
  have d := scale (regularPeriod q) (c root i mem z)
  rw [tap g h true t i hi,tap g k false t i hi]
  change regular q (t+(n-i))=regular q (t+i+2*(n-root))
  rw [show t+i+2*(n-root)=t+(n-i)+n+2*(i-root) by omega,d,h.cyc]

theorem coalitionIff {S : Nat → Prop} (g : 3≤n) (valid : ∀ i, S i → i<n)
    (member : ∃ j, S j) :
    solves n S ↔ ¬aliases n S := by
  classical
  constructor
  · rintro ⟨f,k⟩ no
    obtain ⟨r,m,l⟩ := Nine.TDR.least _ member
    obtain ⟨x,y,a,b,h⟩ := everlasting g valid r m l no
    have eq : view n S x true = view n S y false :=
      funext fun i => funext fun t => h i.val i.property t.val
    exact (by decide : true≠false) ((k x true a).symm.trans
      ((congrArg f eq).trans (k y false b)))
  intro no
  let test := fun o => ∃ x, Legal n x ∧ view n S x true=o
  refine ⟨fun o => decide (test o),?_⟩
  intro x d h
  cases d with
  | true => exact decide_eq_true ⟨x,h,rfl⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨y,v,e⟩
    exact no (sound g valid v h e)
end Arrow.Trains
