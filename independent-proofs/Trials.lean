/- Finite union bound with replacement; no analytic library. -/
namespace RCC14.Trials
variable {D T : Type}

def draws (T0 : List T) : Nat → List (List T)
  | 0 => [[]]
  | q+1 => T0.flatMap fun t => (draws T0 q).map (t :: ·)

theorem size (L : List T) (q : Nat) : (draws L q).length = L.length ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have count (l : List T) :
        (l.flatMap fun t => (draws L q).map (t :: ·)).length = l.length * L.length^q := by
      induction l with
      | nil => simp
      | cons t l h => simp only [List.flatMap_cons,List.length_append,List.length_map,h,ih,
        List.length_cons,Nat.succ_mul]; omega
    rw [draws,count,Nat.pow_succ,Nat.mul_comm]

theorem independent (L : List T) (p : T → Bool) (q : Nat) :
    ((draws L q).filter (fun xs => xs.all p)).length = (L.filter p).length^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have count (l : List T) :
        ((l.flatMap fun t => (draws L q).map (t :: ·)).filter (fun xs => xs.all p)).length =
          (l.filter p).length * (L.filter p).length^q := by
      induction l with
      | nil => simp
      | cons t l h =>
        have first (u : List (List T)) :
            ((u.map (t :: ·)).filter (fun xs => xs.all p)).length =
            if p t then (u.filter (fun xs => xs.all p)).length else 0 := by
          induction u with
          | nil => simp
          | cons v u hu => cases e : p t <;> cases d : v.all p <;>
              simp [e,d,hu,List.filter] at *
        rw [List.flatMap_cons,List.filter_append,List.length_append,h,first,ih]
        cases e : p t <;> simp [e,List.filter,Nat.succ_mul,Nat.add_comm]
    rw [draws,count,Nat.pow_succ,Nat.mul_comm]

private theorem combine (L : List T) (p r : T → Bool) :
    (L.filter (fun t => p t || r t)).length ≤ (L.filter p).length + (L.filter r).length := by
  induction L with
  | nil => simp
  | cons t l ih =>
    cases e : p t <;> cases d : r t <;> simp [List.filter,e,d] <;> omega

theorem bound (L : List T) (ds : List D) (miss : D → T → Bool) (z : Nat)
    (maxmiss : ∀ d ∈ ds, (L.filter (miss d)).length ≤ z) :
    (L.filter fun t => ds.any fun d => miss d t).length ≤ ds.length * z := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    have e := combine L (miss a) (fun t => l.any fun d => miss d t)
    have m := maxmiss a (by simp)
    have h := ih fun d hd => maxmiss d (by simp [hd])
    simp only [List.any_cons,List.length_cons,Nat.succ_mul]
    omega

theorem existence (L : List T) (ds : List D) (miss : D → T → Bool) (z q : Nat)
    (maxmiss : ∀ d ∈ ds, (L.filter (miss d)).length ≤ z)
    (small : ds.length * z^q < L.length^q) :
    ∃ xs ∈ draws L q, ∀ d ∈ ds, ∃ t ∈ xs, miss d t = false := by
  classical
  have all := bound (draws L q) ds (fun d xs => xs.all (miss d)) (z^q)
    (by intro d hd; rw [independent]; exact Nat.pow_le_pow_left (maxmiss d hd) q)
  apply Classical.byContradiction
  intro none
  have cover (xs) (h : xs ∈ draws L q) : (ds.any fun d => xs.all (miss d)) = true := by
    apply Classical.byContradiction
    intro n
    apply none
    refine ⟨xs,h,?_⟩
    intro d hd
    apply Classical.byContradiction
    intro no
    exact n (List.any_eq_true.mpr ⟨d,hd,List.all_eq_true.mpr (by
      intro t ht
      cases e : miss d t
      · exact False.elim (no ⟨t,ht,e⟩)
      · rfl)⟩)
  rw [List.filter_eq_self.mpr cover,size] at all
  omega
end RCC14.Trials

#print axioms RCC14.Trials.size
#print axioms RCC14.Trials.independent
#print axioms RCC14.Trials.bound
#print axioms RCC14.Trials.existence
