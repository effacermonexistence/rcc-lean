import Coupling
namespace AtlasSwitch
open AtlasCoupling AtlasMind.DLCA

-- One indistinguishable configuration class. The controller must choose
-- one positive weighting (not a post-hoc weight for each hidden version).
abbrev World (xs ys : List Row) := {a : Mode // inside xs ys a}
def weightOK {xs ys : List Row} (m : Nat) (w : World xs ys) (z : Nat × Nat) :=
  0<z.1 ∧ 0<z.2 ∧ norm m z.1 z.2 w.val.1 ∧ norm m z.2 z.1 w.val.2

theorem bridge (m : Nat) (xs ys : List Row) [Nonempty (World xs ys)]
    (a : regular m xs) (d : regular m ys) :
    Spine.realizable (OriginSpine.instant (fun _ : World xs ys => ()) (weightOK m)) ↔
      mixOK m xs ys := by
  obtain ⟨⟨⟨i,j⟩,v⟩⟩ := (inferInstance : Nonempty (World xs ys))
  have x : i∈xs := v.1
  have y : j∈ys := v.2
  rw [Spine.exact,OriginSpine.selector,←AtlasCoupling.exact m xs ys a d
    (List.ne_nil_of_mem x) (List.ne_nil_of_mem y)]
  constructor
  · rintro ⟨f,h⟩
    have k := h ⟨(i,j),v⟩
    exact ⟨_,_,k.1,k.2.1,fun r e => (h ⟨(r,j),e,y⟩).2.2.1,
      fun s e => (h ⟨(i,s),x,e⟩).2.2.2⟩
  rintro ⟨u,w,l,r,b,c⟩
  exact ⟨fun _ => (u,w),fun z => ⟨l,r,b _ z.property.1,c _ z.property.2⟩⟩

-- Every entry of these two matrices is positive. Both denominators are 4.
def left : Mode := (⟨2,3⟩,⟨2,1⟩)
def right : Mode := (⟨2,1⟩,⟨2,3⟩)
def individually (m : Nat) (a : Mode) :=
  contracts m a.1.diag a.2.diag a.1.link a.2.link
theorem both :
    individually 4 left ∧ individually 4 right :=
  ⟨(threshold 4 2 2 3 1 (by decide) (by decide)).mpr (by unfold below;decide),
   (threshold 4 2 2 1 3 (by decide) (by decide)).mpr (by unfold below;decide)⟩

def pair : Nat → Nat × Nat
  | 0 => (2,3)
  | n+1 => applyM right (applyM left (pair n))

-- Compare integer numerators. After n rounds the physical denominator
-- is 16^n, so this is growth, not a decimal rounding artifact.
theorem recurrentGain (n : Nat) :
    2*17^n ≤ (pair n).1 ∧ 3*17^n ≤ (pair n).2 := by
  induction n with
  | zero => decide
  | succ n h =>
    simp only [pair,applyM,left,right,step,Nat.pow_succ]
    omega

theorem lowerRatio (n : Nat) : (16+n)*16^n ≤ 16*17^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ = ((16+n)*16^n + 16^n)*16 := by
        rw [Nat.pow_succ,←Nat.mul_assoc,show 16+(n+1)=(16+n)+1 by omega,Nat.succ_mul]
      _ ≤ (16*17^n+17^n)*16 := Nat.mul_le_mul_right 16
        (Nat.add_le_add ih (Nat.pow_le_pow_left (by decide) n))
      _ = _ := by rw [Nat.pow_succ];omega

theorem unbounded (B : Nat) : ∃ n, B*16^n < (pair n).1 := by
  let n := 16*B
  have h := lowerRatio n
  have k := (recurrentGain n).1
  have z : 0<16^n := Nat.pow_pos (by decide)
  have a : (16+n)*16^n=16*16^n+16*(B*16^n) := by
    unfold n;rw [Nat.add_mul,Nat.mul_assoc]
  exact ⟨n,by omega⟩

-- Conversely, replacing correlated rows by independent rows can
-- falsely reject a stable family. Denominator 10.
def linked (b : Bool) : Mode :=
  if b then (⟨8,3⟩,⟨0,0⟩) else (⟨0,0⟩,⟨8,3⟩)
def options := [Row.mk 8 3,Row.mk 0 0]
theorem noCommon : ¬common 10 options options := by
  rintro ⟨x,y,_,_,a,b⟩
  have s := a ⟨8,3⟩ (by simp [options])
  have t := b ⟨8,3⟩ (by simp [options])
  simp only [norm] at s t
  omega

theorem twoSteps (b c : Bool) (x y h : Nat) (p : x≤h) (q : y≤h) :
    let z := applyM (linked c) (applyM (linked b) (x,y))
    z.1 ≤ 88*h ∧ z.2 ≤ 88*h := by
  cases b <;> cases c <;> simp [applyM,linked,step] <;> omega

theorem linkedBound (f : Nat → Bool) (z : Nat × Nat) (h : Nat)
    (hx : z.1≤h) (hy : z.2≤h) (n : Nat) :
    let r := run (fun j => linked (f j)) z (2*n)
    r.1 ≤ 88^n*h ∧ r.2 ≤ 88^n*h := by
  induction n with
  | zero => simpa [run] using And.intro hx hy
  | succ n ih =>
    simp only [show 2*(n+1)=2*n+1+1 by omega,run,Nat.pow_succ]
    rw [Nat.mul_comm (88^n) 88,Nat.mul_assoc]
    exact twoSteps _ _ _ _ _ ih.1 ih.2
end AtlasSwitch
