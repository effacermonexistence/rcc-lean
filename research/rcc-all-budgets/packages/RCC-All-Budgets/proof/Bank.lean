import TailLower
namespace Depth
open Inverse Panel ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {b h r t : Nat} {i : I} {x y : W} {T : List W}

-- A single report charges at least k rivals if it matches the center.
-- A non-center response at a mixed separator charges at least one rival.
theorem toll (p : peers C x y T) (v : dispersed C s) (m : i ∈ s) (a : Y) :
    let w := total (charge C i a) y T
    let f := miss (C.read i x) a
    T.length≤w+T.length*f ∧
    T.length+ind (mixed C x y T) i≤w+T.length*f ∧
    T.length+ind (away C x y T) i≤w+T.length*f+f := by
  classical
  dsimp only
  have A := atMost (mixed C x y T) i
  have M := atMost (away C x y T) i
  by_cases e : C.read i x=a
  · subst a
    rw [miss,if_pos rfl,Nat.mul_zero]
    by_cases all : away C x y T i
    · have := fullCharge C (C.read i x) (fun z h => Ne.symm (all z h))
      omega
    have d : ¬mixed C x y T i := fun g => all g.1
    rw [fail all,fail d]
    have := soloCharge C v m p
    omega
  rw [miss,if_neg e,Nat.mul_one]
  by_cases e' : mixed C x y T i
  · have nz : 0<total (charge C i a) y T := by
      apply Nat.pos_of_ne_zero
      intro zero
      have same : ∀ z ∈ y::T, C.read i z=a := by
        intro z j
        obtain ⟨f,g,q⟩ := List.mem_iff_append.mp j
        have per : (y::T).Perm (z::(f++g)) := q.symm ▸ List.perm_middle
        change weight (charge C i a) (y::T)=0 at zero
        rw [weightPerm _ per,weight] at zero
        have k : charge C i a z=0 := by omega
        unfold charge miss at k
        split at k <;> first | assumption | contradiction
      exact e'.2 fun z j => (same z j).trans (same y (by simp)).symm
    omega
  rw [fail e'];omega

def bank (s : List I) (l : W → Nat) (b h r t : Nat) :=
  ∀ x y T, peers C x y T →
    T.length*t ≤ total l y T+T.length*l x ∧
    (T.length*r≤b →
       h+b+T.length*t < count s (mixed C x y T)+total l y T+T.length*l x+T.length*r ∨
       h+2*b+T.length*t < count s (away C x y T)+total l y T+T.length*l x+l x+T.length*r)

omit [DecidableEq Y] in
theorem bankInit (v : stars C s b h r) : bank C s (fun _ => 0) b h r 0 := by
  intro x y T p
  have e : total (fun _ : W => 0) y T=0 := by
    unfold total
    rw [constant (fun _ : W => 0) T 0 (by simp),Nat.mul_zero]
  simp only [Nat.mul_zero,e,Nat.add_zero]
  exact ⟨Nat.zero_le _,v _ _ _ p⟩

theorem bankStep (v : bank C s l b h r t) (good : dispersed C s)
    (p : s.Perm (i::u)) (a : Y) : bank C u (bump C l i a) b h r (t+1) := by
  intro x y T k
  have tax := toll C k good (p.mem_iff.mpr (List.mem_cons_self ..)) a
  dsimp only at tax
  obtain ⟨cap,e⟩ := v _ _ _ k
  rw [Nat.mul_succ,updateTotal,show bump C l i a x=l x+miss (C.read i x) a from rfl,
    Nat.mul_add]
  refine ⟨by omega,?_⟩
  intro d
  have j := e d
  rw [cut p _,cut p (away C x y T)] at j
  omega

omit [DecidableEq Y] in
theorem bankHole (v : bank C s l b h r t) (p : s.Perm (i::u)) (k : 0<h) :
    bank C u l b (h-1) r t := by
  intro x y T q
  obtain ⟨cap,e⟩ := v _ _ _ q
  refine ⟨cap,?_⟩
  intro d
  have j := e d
  rw [cut p _,cut p (away C x y T)] at j
  have := atMost (mixed C x y T) i
  have := atMost (away C x y T) i
  omega

omit [DecidableEq Y] in
theorem crowd (v : bank C s l b h r t) (p : peers C x y T)
    (crit : ∀ z ∈ y::T, urgent C l b r t x z) :
    ∃ i ∈ s, away C x y T i := by
  have e := crit y (by simp)
  have ly := e.2.2.1
  have lx := e.2.1
  have eq := e.2.2.2
  have same : total l y T=l y+T.length*l y := by
    unfold total
    rw [constant l T (l y) (by
      intro z m
      have := (crit z (by simp [m])).2.2.2
      omega)]
  obtain ⟨a,d⟩ := v _ _ _ p
  have k : T.length*t=T.length*r+T.length*l x+T.length*l y := by
    rw [eq,Nat.mul_add,Nat.mul_add]
  have g := d (by omega)
  rcases g with g|g
  · obtain ⟨i,u,b,w⟩ := obtainSite (p:=mixed C x y T) (s:=s) (by omega)
    exact ⟨i,b.mem_iff.mpr (List.mem_cons_self ..),w.1⟩
  obtain ⟨i,u,b,w⟩ := obtainSite (p:=away C x y T) (s:=s) (by omega)
  exact ⟨i,b.mem_iff.mpr (List.mem_cons_self ..),w⟩
end Depth
