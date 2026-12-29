import EClasses
namespace RCC17.Tapes
open RCC15.Tree (total Space spaceIff)

theorem addTotal {n : Nat} (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem transpose {n m : Nat} (u : Fin n → Fin m → Nat) :
    total (fun i => total (u i)) = total (fun j => total (fun i => u i j)) := by
  induction n with
  | zero => simp [total,copies]
  | succ n ih =>
    rw [total,ih (fun i => u i.succ)]
    symm
    exact addTotal (u 0) (fun j => total (fun i => u i.succ j))

/- n distinct targets in one cell. For a fixed tape at most b
   transcript classes; a class may return at most l alternative targets. -/
def slots (hit : Prop) [Decidable hit] := if hit then 1 else 0

theorem strip {n b l : Nat} (keep : Fin n → Prop) [DecidablePred keep]
    (r : Fin n → Fin b) (z : Fin n → Fin l)
    (uniq : ∀ i j, keep i → keep j → r i=r j → z i=z j → i=j) :
    total (fun i => slots (keep i)) ≤ b*l := by
  let enc (i) := (r i).val*l+(z i).val
  have lt (i j) (e : (r i).val < j) : enc i < j*l := by
    have h := Nat.mul_le_mul_right l (show (r i).val+1 ≤ j from e)
    rw [Nat.succ_mul] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (z i).isLt _) h
  apply (spaceIff _ _).mp
  refine ⟨fun i _ => ⟨enc i,lt i _ (r i).isLt⟩,?_⟩
  intro i j x y eq
  have hi := x.isLt
  have hj := y.isLt
  simp only [slots] at hi hj
  split at hi <;> split at hj <;> try omega
  have he : enc i=enc j := congrArg Fin.val eq
  have re : r i=r j := by
    apply Fin.ext
    have ez (s) : (r s).val*l ≤ enc s := Nat.le_add_right _ _
    rcases Nat.lt_trichotomy (r i).val (r j).val with u|u|u
    · have := lt i _ u;have := ez j;omega
    · exact u
    · have := lt j _ u;have := ez i;omega
  unfold enc at he
  rw [re] at he
  exact ⟨uniq i j (by assumption) (by assumption) re (Fin.ext (Nat.add_left_cancel he)),by omega⟩

theorem successBound {n b l r : Nat} (hit : Fin r → Fin n → Prop)
    [∀ u, DecidablePred (hit u)] (reply : Fin r → Fin n → Fin b)
    (slot : Fin r → Fin n → Fin l)
    (unique : ∀ u i j, hit u i → hit u j → reply u i=reply u j → slot u i=slot u j → i=j)
    (s : Nat) (guarantee : ∀ i, s ≤ total (fun u => slots (hit u i))) :
    n*s ≤ r*(b*l) := by
  let f := fun u i => slots (hit u i)
  have hi := RCC15.Tree.monotone (fun u => total (f u)) (fun _ => b*l)
    (fun u => strip (hit u) (reply u) (slot u) (unique u))
  have lo := RCC15.Tree.monotone (fun _ => s) (fun i => total (fun u => f u i)) guarantee
  rw [copies] at lo
  rw [copies,transpose f] at hi
  exact Nat.le_trans lo hi

theorem matched {n b l r : Nat} {Y : Type} (target : Fin n → Y)
    (separate : ∀ i j, target i=target j → i=j)
    (report : Fin r → Fin n → Fin b) (answer : Fin r → Fin b → Fin l → Y)
    (hit : Fin r → Fin n → Prop) [∀ u, DecidablePred (hit u)]
    (real : ∀ u i, hit u i → ∃ j, answer u (report u i) j = target i)
    (pos : 0<l) (s : Nat) (ok : ∀ i, s ≤ total (fun u => slots (hit u i))) :
    n*s ≤ r*(b*l) := by
  classical
  let z := fun u i => if e : hit u i then Classical.choose (real u i e) else ⟨0,pos⟩
  have correct (u i) (h : hit u i) : answer u (report u i) (z u i) = target i := by
    unfold z;rw [dif_pos h];exact Classical.choose_spec (real u i h)
  apply successBound hit report z _ s ok
  intro u i j a d e f
  apply separate
  rw [←correct _ _ a,←correct _ _ d,e,f]

theorem residual (hidden reads remaining : Nat)
    (cap : 2^hidden ≤ 2^reads*2^remaining) : hidden ≤ reads+remaining := by
  rw [←Nat.pow_add] at cap
  have strict (a b : Nat) (h : a<b) : 2^a < 2^b := by
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show a+1≤b from h)
    rw [e,Nat.pow_add]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [Nat.pow_succ];have := Nat.two_pow_pos a;omega
  exact Nat.le_of_not_lt (fun h => Nat.not_lt_of_le cap (strict _ _ h))

theorem halfTight :
    (∀ i : Fin 2, total (n:=2) (fun t => slots (i=t))=1) ∧
    (∀ s : Nat, 2*s≤2*(1*1) → s≤1) := by
  exact ⟨by decide,by intro;omega⟩
end RCC17.Tapes

#print axioms RCC17.Tapes.addTotal
#print axioms RCC17.Tapes.transpose
#print axioms RCC17.Tapes.strip
#print axioms RCC17.Tapes.successBound
#print axioms RCC17.Tapes.matched
#print axioms RCC17.Tapes.residual
#print axioms RCC17.Tapes.halfTight
