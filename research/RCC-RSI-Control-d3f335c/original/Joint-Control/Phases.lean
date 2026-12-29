import ClockGap
import Deadline

namespace RCC16
open RCC14.Deadline RCC15.Pressure

def clk (H t : Nat) := width t * 2^(H-t)
def tri (i : Nat) := decide (oddFan i = 3)
def word (i : Nat) : Nat → List Bool
  | 0 => []
  | l+1 => tri i :: word (i+1) l
def jumps (i : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => jumps i l + digit (tri (i+l))
def area (i : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => area i l + jumps i (l+1)

theorem factor (i) : oddFan i = fan (tri i) ∧ oddFan i = 3^digit (tri i) := by
  unfold tri oddFan
  split <;> exact ⟨rfl,rfl⟩

theorem tick (t N : Nat) (h : t<N) : oddFan t*clk N t = 2*clk N (t+1) := by
  have e : oddFan t * width t = width (t+1) := by rw [width,oddFan];split <;> omega
  unfold clk
  rw [←Nat.mul_assoc,e,show N-t=N-(t+1)+1 by omega,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]

theorem rangeClk (t N) (h : t ≤ N) : clk N t ≤ 2^N ∧ 2^N < 3*clk N t := by
  have d (i : Nat) : width i ≤ 2^i ∧ 2^i < 3*width i := by
    induction i with
    | zero => decide
    | succ n ih => rw [width,Nat.pow_succ];split <;> omega
  have x := Nat.mul_le_mul_right (2^(N-t)) (d t).1
  have y := Nat.mul_lt_mul_of_pos_right (d t).2 (Nat.two_pow_pos (N-t))
  rw [←Nat.pow_add,Nat.add_sub_of_le h] at x
  rw [←Nat.pow_add,Nat.add_sub_of_le h,Nat.mul_assoc] at y
  exact ⟨x,y⟩

theorem scale (i l N : Nat) (e : i+l≤N) :
    3^(jumps i l)*clk N i = 2^l*clk N (i+l) := by
  induction l with
  | zero => rfl
  | succ n ih =>
    rw [jumps,Nat.pow_add,←(factor _).2,Nat.mul_right_comm,ih (by omega),
      Nat.mul_assoc,Nat.mul_comm (clk _ _),tick _ N (by omega),←Nat.mul_assoc,Nat.pow_succ,Nat.add_assoc i]

theorem jumpCap (i l) : jumps i l ≤ l := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [jumps,digit];split <;> omega

theorem jumpOrder (N i j l) (a : i+l≤N) (b : j+l≤N)
    (o : clk N i ≤ clk N j) : jumps j l ≤ jumps i l := by
  apply Classical.byContradiction;intro bad
  have pow := Nat.pow_le_pow_right (by decide : 0<3) (show jumps i l+1≤jumps j l by omega)
  have s := Nat.mul_le_mul pow o
  rw [Nat.pow_succ,Nat.mul_right_comm (3^_) 3,scale _ _ _ a,scale _ _ _ b] at s
  rw [Nat.mul_assoc] at s
  have k := Nat.le_of_mul_le_mul_left s (Nat.two_pow_pos _)
  have h := (rangeClk _ _ a).2
  have g := (rangeClk _ _ b).1
  omega

theorem areas (N i j l) (a : i+l≤N) (b : j+l≤N)
    (o : clk N i ≤ clk N j) : area j l ≤ area i l ∧ area i l ≤ area j l + l := by
  induction l with
  | zero => simp [area]
  | succ n ih =>
    have u := ih (by omega) (by omega)
    have v := jumpOrder N i j (n+1) a b o
    have cap : jumps i (n+1) ≤ jumps j (n+1)+1 := by
      apply Classical.byContradiction;intro bad
      have pow := Nat.pow_le_pow_right (by decide : 0<3)
        (show jumps j (n+1)+2≤jumps i (n+1) by omega)
      have z := Nat.mul_le_mul_right (clk N i) pow
      have y : clk N j ≤ 3*clk N i := by
        have := (rangeClk i N (by omega)).2
        have := (rangeClk j N (by omega)).1
        omega
      have q := Nat.mul_le_mul_left (3^(jumps j (n+1)+1)) y
      rw [←Nat.mul_assoc,←Nat.pow_succ] at q
      have s := Nat.le_trans q z
      rw [Nat.pow_succ (n:=3) (m:=jumps j (n+1)),Nat.mul_right_comm (3^_) 3,
          scale _ _ _ b, scale _ _ _ a,Nat.mul_assoc] at s
      have r := Nat.le_of_mul_le_mul_left s (Nat.two_pow_pos _)
      have := (rangeClk _ _ a).1
      have := (rangeClk _ _ b).2
      omega
    rw [area,area];omega

private theorem wordEnd (i l) : word i (l+1) = word i l ++ [tri (i+l)] := by
  induction l generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [word,ih (i+1),word]
    simp [show i+1+n=i+(n+1) by omega]

theorem equalWords (N i j l) (a : i+l≤N) (b : j+l≤N)
    (o : clk N i ≤ clk N j) (eq : area i l = area j l) :
    word i l = word j l ∧ jumps i l = jumps j l := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have u := (areas N i j n (by omega) (by omega) o).1
    have v := jumpOrder N i j (n+1) a b o
    rw [area,area] at eq
    obtain ⟨z,w⟩ := ih (by omega) (by omega) (by omega)
    have same : jumps i (n+1) = jumps j (n+1) := by omega
    refine ⟨?_,same⟩
    rw [wordEnd,wordEnd,z]
    rw [jumps,jumps,w] at same
    cases e : tri (i+n) <;> cases d : tri (j+n) <;> simp [digit,e,d] at same ⊢

theorem catalogue (N l : Nat) (le : l≤N) :
    ∃ fs : List (List Bool), fs.length=l+1 ∧ ∀ i, i+l≤N → word i l ∈ fs := by
  classical
  let key i := area i l - area 0 l
  let rep (a : Nat) := if h : ∃ i, i+l≤N ∧ key i=a then Classical.choose h else 0
  refine ⟨(List.range (l+1)).map (fun a => word (rep a) l),by simp,?_⟩
  intro i hi
  have rank (j : Nat) (hj : j+l≤N) : area 0 l ≤ area j l ∧ area j l ≤ area 0 l + l :=
    areas N j 0 l hj (by omega) (by simpa [clk,width] using (rangeClk j N (by omega)).1)
  have m : ∃ j, j+l≤N ∧ key j=key i := ⟨i,hi,rfl⟩
  have h : rep (key i)+l≤N ∧ key (rep (key i))=key i := by
    unfold rep;rw [dif_pos m];exact Classical.choose_spec m
  have r := rank i hi
  have q := rank _ h.1
  refine List.mem_map.mpr ⟨key i,List.mem_range.mpr (by unfold key;omega),?_⟩
  have e : area (rep (key i)) l = area i l := by
    have s := h.2
    change area (rep (key i)) l - area 0 l = area i l - area 0 l at s
    omega
  rcases Nat.le_total (clk N (rep (key i))) (clk N i) with x|x
  · exact (equalWords N _ _ _ h.1 hi x e).1
  · exact (equalWords N _ _ _ hi h.1 x e.symm).1.symm
end RCC16

#print axioms RCC16.factor
#print axioms RCC16.tick
#print axioms RCC16.rangeClk
#print axioms RCC16.scale
#print axioms RCC16.jumpCap
#print axioms RCC16.jumpOrder
#print axioms RCC16.areas
#print axioms RCC16.equalWords
#print axioms RCC16.catalogue
