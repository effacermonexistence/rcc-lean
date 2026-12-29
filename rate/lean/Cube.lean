/- Distinguish the geometric implications from the numerical certificate.
All scalar counts in aggregate are sums, not floating point averages. -/
namespace RCC16.Cube

abbrev Word (n : Nat) := Fin n → Bool
def same {n} (S : Fin n → Prop) (x y : Word n) := ∀ j, S j → x j = y j
def alone {n} (C : Word n → Prop) (x : Word n) (S : Fin n → Prop) :=
  ∀ y, C y → same S x y → x = y
def GP {n} (C : Word n → Prop) :=
  ∀ x y z, C x → C y → C z → x ≠ y → x ≠ z →
    ∃ j, y j=z j ∧ x j ≠ y j

variable {n : Nat} {C : Word n → Prop}

theorem dual (g : GP C) (S : Fin n → Prop) (x : Word n) (a : C x) :
    alone C x S ∨ alone C x (fun i => ¬ S i) := by
  classical
  by_cases h : alone C x S
  · exact .inl h
  right
  intro z cz xz
  apply Classical.byContradiction
  intro ne
  apply h
  intro y cy xy
  apply Classical.byContradiction
  intro diff
  obtain ⟨j,e,m⟩ := g x y z a cy cz diff ne
  by_cases b : S j
  · exact m (xy j b)
  · exact m ((xz j b).trans e.symm)

theorem supportPrivate (g : GP C) (x y : Word n) (a : C x) (b : C y) (ne : x ≠ y) :
    alone C x (fun i => x i ≠ y i) := by
  intro z c h
  apply Classical.byContradiction
  intro d
  obtain ⟨i,e,k⟩ := g x y z a b c ne d
  exact k ((h i k).trans e.symm)

/-- A third pattern on the complementary projection matching x on the
difference set cannot occur. -/
theorem excluded (g : GP C) (x y : Word n) (a : C x) (b : C y)
    (ne : x ≠ y) (B : Fin n → Prop) (z : Word n)
    (one : same (fun i => x i ≠ y i) x z) (fresh : ¬same B x z)
    (cover : ∀ i, x i ≠ y i → B i) :
    ¬ ∃ w, C w ∧ same B z w := by
  rintro ⟨w,c,zw⟩
  have e := supportPrivate g x y a b ne w c
    (fun i d => (one i d).trans (zw i (cover i d)))
  exact fresh fun i h => (congrArg (fun f => f i) e).trans (zw i h).symm

theorem fiberBound (e c u : Nat) (room : u ≤ 512)
    (small : e<30 → u≤10*c) : u ≤ 10*(c+2*e) := by
  by_cases h : e<30
  · have := small h;omega
  · omega

theorem plotkinNine (l : Nat)
    (lowerUpper : 10*l*(l-1) ≤ 9*l*l) : l≤10 := by
  apply Classical.byContradiction;intro h
  have e := Nat.mul_lt_mul_of_pos_right (show 9*l < 10*(l-1) by omega)
    (show 0<l by omega)
  rw [Nat.mul_assoc 10,Nat.mul_comm (l-1),←Nat.mul_assoc 10] at e
  omega

/-- For a putative 993-word subcode and R = binomial(19,9), inputs are
the exact sum inequalities in the accompanying hand reduction. -/
theorem certificate (S T E B A U X : Nat)
    (privateCount : 993*92378 ≤ S+T)
    (children : S+T+A+2*E ≤ 1024*92378)
    (deficit : B ≤ 5*(1024*92378-(S+T))+X)
    (pairs : X ≤ 499500)
    (growth : T ≤ 512*92378+B)
    (large : U ≤ 10*(A+2*E))
    (mass : T+U = 993*92378) : False := by
  omega
end RCC16.Cube

#print axioms RCC16.Cube.dual
#print axioms RCC16.Cube.supportPrivate
#print axioms RCC16.Cube.excluded
#print axioms RCC16.Cube.fiberBound
#print axioms RCC16.Cube.plotkinNine
#print axioms RCC16.Cube.certificate
