module
public import Weighted
public import Reserve
public import FiniteTables
public import Stretch

@[expose] public section
namespace Cross.Final
open Cross.Stream
open Cross.Table (pre emit read digit equations)
open RCC16 (Mono)
open RCC18.Time (inc smooth)
open RCC17 (Path)

theorem preview :
    ∃ C : ℕ, 0 < C ∧ ∀ (g : ℕ → ℕ), Mono (smooth g) → ∀ (a H L k : ℕ), a ≤ H →
    (∀ i, a ≤ i → i ≤ H → g i=g a) →
    ∀ (e : Path → Fin k) (s : Path → RCC18.Raw.Sent (inc (smooth g))),
    RCC18.Raw.Timely id e s H →
    (∀ x y, (∀ i,i < a+L → x i=y i) → RCC18.Raw.recordAt e s a x=RCC18.Raw.recordAt e s a y) →
    H-a  ≤  C*2^L := by
  obtain ⟨A,gap⟩ := RCC16.powerSpacing
  refine ⟨(6*RCC16.factorC A+(RCC16.tiny A+3))*3,by omega,?_⟩
  intro g m a H L k p flat e s ok use
  rw [Nat.mul_assoc]
  exact Cross.Stretch.lower m p flat e s ok use A gap

theorem selector (d : ℕ → ℕ) (md : Mono d) (z : d 0=0) (K : ℕ) (kp : 0<K)
    {η S : ℝ} (ep : 0<η) (sum : HasSum (Cross.Analytic.price d) S)
    (cut : S+η ≤ (K:ℝ)) :
    let m := machine d md ⌈1/η⌉₊ K (Cross.Analytic.positiveN ep) kp
    ∃ c : m.reserve,
     (∀ H, RCC18.Raw.Timely id (fun x : Path => header m c (liftPath x))
             (fun x : Path => send m c (liftPath x)) H) ∧
     (∀ x y, (∀ i, i<m.cut c 1 → x i=y i) → header m c x=header m c y) ∧
     (∀ n x y, (∀ i, i<m.cut c (owner m c n+2) → x i=y i) → send m c x n=send m c y n) ∧
     (∀ p y z n, (∀ i,i<n+1 → y i=z i) → receive m c p y n=receive m c p z n) ∧
     (∀ x, receive m c (header m c x).val (send m c x)=x) ∧
     (∀ x i, read m c (pre m c (pack x 0 (m.cut c 1))) i (pack (digit m c x) 0 (i+1))=(x i).val) := by
  let m := machine d md ⌈1/η⌉₊ K (Cross.Analytic.positiveN ep) kp
  have c : m.reserve := Cross.Analytic.budget d md z _ kp ep sum cut
  exact ⟨c,toRCC d md _ _ _ _ c,headerQuery m c,fun n x y => query m c x y n,
    timely m c,roundtrip m c,equations m c⟩
end Cross.Final
#print axioms Cross.Final.preview
#print axioms Cross.Final.selector
#check Cross.Run.uniform
#check Cross.Final.selector
#check Cross.Final.preview
