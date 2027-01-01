import Reduction
namespace Depth
open ReadGame Inverse Panel Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {i : I} {x y : W} {T : List W}

def peers (x y : W) (T : List W) :=
  (y::T).Nodup ∧ ∀ z ∈ y::T, opposed C x z

def away (x y : W) (T : List W) (i : I) :=
  ∀ z ∈ y::T, C.read i x≠C.read i z
def mixed (x y : W) (T : List W) (i : I) :=
  away C x y T i ∧ ¬∀ z ∈ y::T, C.read i z=C.read i y

-- T denotes the tail. Its length is one less than the number of rivals.
-- The k=0 case is the full static distance condition.
def stars (s : List I) (b h r : Nat) :=
  ∀ x y T, peers C x y T → T.length*r≤b →
    h+b<count s (mixed C x y T)+T.length*r ∨
    h+2*b<count s (away C x y T)+T.length*r

omit [DecidableEq Y] in
theorem singletons {b h r : Nat} (v : stars C s b h r) :
    ∀ x y, opposed C x y → h+2*b<count s (away C x y []) := by
  intro x y p
  have u := v x y [] ⟨by simp,by simp [p]⟩ (by simp)
  have zero (a : List I) : count a (mixed C x y [])=0 := by
    induction a with
    | nil => rfl
    | cons j l ih =>
      have f : ¬mixed C x y [] j := fun e => e.2 (by simp)
      rw [cut (List.Perm.refl (j::l)),fail f,ih]
  simpa [zero] using u

theorem supports {b h r : Nat} (v : stars C s b h r) : enough C s b h := by
  intro x y p
  have f (u : List I) : count u (away C x y [])=dist C x y u := by
    induction u with
    | nil => rfl
    | cons j u ih =>
      rw [cut (List.Perm.refl (j::u)),ih,dist]
      by_cases e : C.read j x=C.read j y
      · have z : ¬away C x y [] j := fun g => g _ (by simp) e
        rw [fail z,miss,if_pos e]
      have z : away C x y [] j := by simp [away,e]
      rw [hit z,miss,if_neg e]
  have := singletons C v x y p
  rw [f] at this;omega

def total (l : W → Nat) (y : W) (T : List W) := l y + weight l T
def charge (i : I) (a : Y) (z : W) := miss (C.read i z) a

theorem updateTotal (l : W → Nat) (i : I) (a : Y) (y : W) (T : List W) :
    total (bump C l i a) y T=total l y T+total (charge C i a) y T := by
  have u : weight (bump C l i a) T=weight l T+weight (charge C i a) T := by
    induction T with
    | nil => rfl
    | cons z t ih =>
      rw [weight,weight,weight,ih]
      have w : bump C l i a z=l z+charge C i a z := rfl
      omega
  unfold total
  rw [u]
  have w : bump C l i a y=l y+charge C i a y := rfl
  omega

theorem constant (l : W → Nat) (T : List W) (v : Nat) (h : ∀ z ∈ T, l z=v) :
    weight l T=T.length*v := by
  induction T with
  | nil => simp [weight]
  | cons z t ih =>
    rw [weight,h _ (by simp),ih (fun w a => h _ (by simp [a])),List.length_cons,Nat.succ_mul]
    omega

theorem survives (l : W → Nat) (b : Nat)
    (u : total l y T<(T.length+1)*(b+1)) : ∃ z ∈ y::T, l z≤b := by
  classical
  apply Classical.byContradiction
  intro no
  have all (z) (e : z ∈ y::T) : b+1≤l z := Nat.lt_of_not_ge fun g => no ⟨z,e,g⟩
  have lo (q : List W) (a : ∀ z ∈ q, b+1≤l z) : q.length*(b+1)≤weight l q := by
    induction q with
    | nil => simp
    | cons j q ih =>
      have := a j (by simp)
      have := ih (fun z h => a _ (by simp [h]))
      rw [List.length_cons,Nat.succ_mul,weight];omega
  exact Nat.not_lt_of_ge (lo (y::T) all) u

theorem zeroCharge (a : Y) (u : ∀ z ∈ y::T, C.read i z=a) : total (charge C i a) y T=0 := by
  have e := constant (charge C i a) (y::T) 0 (fun z h => by simp [charge,miss,u z h])
  simpa only [Nat.mul_zero] using e

theorem hitCharge (a : Y) (u : ∃ z ∈ y::T, C.read i z=a) :
    total (charge C i a) y T≤T.length := by
  have bound (z : W) : charge C i a z≤1 := by unfold charge miss;split <;> omega
  have atMostOne (p : List W) : weight (charge C i a) p≤p.length := by
    induction p with
    | nil => exact Nat.le_refl _
    | cons j t ih => rw [weight,List.length_cons];have := bound j;omega
  obtain ⟨z,e,r⟩ := u
  obtain ⟨p,t,f⟩ := List.mem_iff_append.mp e
  have d : (y::T).Perm (z::(p++t)) := f.symm ▸ List.perm_middle
  have k := d.length_eq
  rw [List.length_cons,List.length_cons] at k
  change weight _ (y::T)≤_
  rw [weightPerm _ d,weight,show charge C i a z=0 by simp [charge,miss,r]]
  have := atMostOne (p++t);omega

theorem fullCharge (a : Y) (u : ∀ z ∈ y::T, C.read i z≠a) :
    total (charge C i a) y T=T.length+1 := by
  have e := constant (charge C i a) (y::T) 1 (fun z h => by simp [charge,miss,u z h])
  simpa only [Nat.mul_one] using e

theorem soloCharge (v : dispersed C s) (m : i ∈ s) (p : peers C x y T) :
    T.length≤total (charge C i (C.read i x)) y T := by
  classical
  by_cases e : away C x y T i
  · rw [fullCharge C _ (fun z h => Ne.symm (e z h))];omega
  have : ∃ z ∈ y::T, C.read i x=C.read i z := by
    apply Classical.byContradiction
    intro f;exact e fun z h eq => f ⟨z,h,eq⟩
  obtain ⟨z,h,eq⟩ := this
  obtain ⟨a,b,r⟩ := List.mem_iff_append.mp h
  have d : (y::T).Perm (z::(a++b)) := r.symm ▸ List.perm_middle
  have k := d.length_eq
  rw [List.length_cons,List.length_cons] at k
  have w := (List.nodup_cons.mp (d.nodup_iff.mp p.1)).1
  have lo : weight (charge C i (C.read i x)) (a++b)=(a++b).length*1 := by
    apply constant
    intro j l
    have o := p.2 j (d.mem_iff.mpr (List.mem_cons_of_mem _ l))
    have f := v x z j (p.2 _ h) (fun c => o (congrArg C.value c.symm))
      (by rintro rfl;contradiction) i m eq
    exact if_neg (Ne.symm f)
  change _≤weight _ (y::T)
  rw [weightPerm _ d,weight,lo];omega
end Depth
