module
public import Transfer18
public import Phase

@[expose] public section
namespace RCC18.Physical
open RCC16 (Mono Stream term)
open RCC18.Time
open RCC18.Phase
variable {W X : Type} (v : W → X) (a : W → RCC17.Path)
    (rich : RCC17.Full a)
def byTime (B tau : Stream) (n : ℕ) := B (tau n)
def Possible (v : W → X) (a : W → RCC17.Path) (m : ℕ) (d : Stream) :=
  ∃ K, Raw.Delivery v a (inc d) m K (fun _ => True)
include rich

theorem transferIff (m : ℕ) (g : Stream) (mo : Mono g) (z : g 0 = 0) :
    Possible v a m (smooth g) ↔
      (∀ x, ¬ RCC17.Pack (fun w => v w=x) a (m+1)) ∧ Summable (term g) := by
  unfold Possible
  simp only [transfer v a rich g mo,RCC17.jointLaw v a m g rich mo z]

theorem deadline (m : ℕ) (B tau : Stream) (z : byTime B tau 0=0)
    (tick : regular (byTime B tau)) :
    Possible v a m (byTime B tau) ↔
    (∀ x, ¬ RCC17.Pack (fun w => v w=x) a (m+1)) ∧
    Summable (term (surplus (byTime B tau))) := by
  obtain ⟨g,mo,h,e⟩ := (regularIff _ z).mp tick
  have t : surplus (smooth g)=g := by
    funext i
    unfold surplus smooth
    omega
  rw [e,t,transferIff v a rich m g mo h]

theorem plainBoundary (m : ℕ) (c : ℝ) (p : 0≤c) :
    Possible v a m (smooth (plain c)) ↔
    (∀ x, ¬ RCC17.Pack (fun w => v w=x) a (m+1)) ∧ 1<c := by
  rw [transferIff v a rich m _ (plainBase p).1 (plainBase p).2,simple _ p]

theorem iteratedBoundary (m : ℕ) (c : ℝ) (p : 0≤c) :
    Possible v a m (smooth (iter c)) ↔
    (∀ x, ¬ RCC17.Pack (fun w => v w=x) a (m+1)) ∧ 1<c := by
  rw [transferIff v a rich m _ (iterBase p).1 (iterBase p).2,loglog _ p]

theorem saturation (m : ℕ) : ¬Possible v a m id := by
  have z : smooth (plain 0)=id := by
    funext i
    simp [smooth,plain]
  rw [←z,plainBoundary v a rich m 0 (by norm_num)]
  simp

end RCC18.Physical
#check RCC18.Physical.deadline
#check RCC18.Physical.plainBoundary
#check RCC18.Physical.iteratedBoundary
#check RCC18.Physical.saturation
#print axioms RCC18.Physical.transferIff
#print axioms RCC18.Physical.deadline
#print axioms RCC18.Physical.plainBoundary
#print axioms RCC18.Physical.iteratedBoundary
#print axioms RCC18.Physical.saturation
