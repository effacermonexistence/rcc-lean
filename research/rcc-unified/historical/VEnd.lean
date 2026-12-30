import VSystem
import VBlock
namespace RCC18.EndToEnd
open RCC18.Time RCC18.Resource RCC18.Boundary RCC18.Latency
open RCC16 (Stream)
variable {W X : Type}
def Operational (v : W → X) (a : W → RCC17.Path) (m : Nat)
    (B U : Stream) (P L : Nat) (N : Stream) :=
  Lanes P L N ∧ (∀ t, N t ≤ U t) ∧
  ∃ d K, Clock d ∧ Raw.Delivery v a (inc d) m K (fun _ => True) ∧ ∀ t, d (N t) ≤ B t

theorem separate (v : W → X) (a : W → RCC17.Path) (m : Nat) (rich : RCC17.Full a)
    (B U : Stream) (P L : Nat) (N : Stream) :
    Operational v a m B U P L N ↔ RCC17.Hint v a m ∧ RCC18.System.Plan B U P L N := by
  constructor
  · rintro ⟨s,h,d,K,c,p,b⟩
    rw [Raw.packetCost _ _ rich,←RCC17.hintIff] at p
    exact ⟨p.1,⟨s.1,d,K,c,p.2,b⟩,s,h⟩
  · rintro ⟨e,⟨_,d,K,c,p,b⟩,s,h⟩
    exact ⟨s,h,d,K,c,(Raw.packetCost _ _ rich _ _ _).mpr
      ⟨(RCC17.hintIff _ _ _).mp e,p⟩,b⟩

theorem frontier (v : W → X) (a : W → RCC17.Path) (m : Nat) (rich : RCC17.Full a)
    (B U : Stream) (hb : Clock B) (hu : Clock U) (P L p q : Nat)
    (l : 0<L) (pos : 0<q) :
    (∃ N, Operational v a m B U P L N ∧ Sustains N p q) ↔
      RCC17.Hint v a m ∧ Sustains B p q ∧ Sustains U p q ∧ L*p≤q*P := by
  have iff' := (RCC18.System.optimum B U hb hu P L p q l pos).1
  constructor
  · rintro ⟨N,u,r⟩
    obtain ⟨h,f⟩ := (separate v a m rich B U P L N).mp u
    obtain ⟨⟨x,y⟩,z⟩ := iff'.mp ⟨_,f,r⟩
    exact ⟨h,x,y,z⟩
  · rintro ⟨h,x,y,z⟩
    obtain ⟨N,u,r⟩ := iff'.mpr ⟨⟨x,y⟩,z⟩
    exact ⟨N,(separate _ _ _ rich _ _ _ _ _).mpr ⟨h,u⟩,r⟩

theorem uniformGrowth {d : Stream} {B : Nat} (margin : ∀ i, d i+B+2≤d (i+B))
    (n : Nat) : n*B+2*n ≤ d (n*B) := by
  induction n with
  | zero => simp
  | succ j ih =>
    have := margin (j*B)
    rw [Nat.succ_mul,Nat.mul_succ 2];omega

theorem noUniform : ¬Margin.Uniform Boundary.profile := by
  rintro ⟨B,_,e⟩
  obtain ⟨C,c⟩ := slow (B+1)
  let n := C+1
  have l := uniformGrowth e n
  unfold Boundary.profile smooth at l
  have h := Nat.mul_le_mul_right (B+1) (show n≤bonus (n*B) by omega)
  rw [Nat.mul_succ] at h
  have := c (n*B)
  unfold n at *
  omega

theorem profileGap :
    Raw.Delivery id id (inc Boundary.profile) 1 1 (fun _ => True) ∧
    ¬Block.Bounded Boundary.profile ∧ ¬Block.Preview Boundary.profile := by
  rw [Block.stateIff _ witness.1.2,Block.previewIff _ witness.1.2,
      Raw.packetCost id id (fun x => ⟨x,rfl⟩),←RCC17.hintIff,RCC17.oneHint]
  exact ⟨⟨fun _ _ h => h,witness.2⟩,noUniform,noUniform⟩
end RCC18.EndToEnd

#print axioms RCC18.EndToEnd.separate
#print axioms RCC18.EndToEnd.frontier
#print axioms RCC18.EndToEnd.uniformGrowth
#print axioms RCC18.EndToEnd.noUniform
#print axioms RCC18.EndToEnd.profileGap
