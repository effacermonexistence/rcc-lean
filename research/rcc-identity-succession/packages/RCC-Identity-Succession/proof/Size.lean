import Shadow

/- Inherited lemma, unchanged, from study/RCCRounds.lean lines 33–65. -/
namespace RCC.Battery
theorem injectionSize (n m : Nat) (f : Fin m → Fin n)
    (inj : ∀ x y, f x = f y → x = y) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl _
    | succ m => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      let top : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
      let inc : Fin m → Fin (m+1) := fun x => ⟨x.val, by omega⟩
      have avoid (x : Fin m) : (f (inc x)).val ≠ (f top).val := by
        intro h
        have e := congrArg Fin.val (inj _ _ (Fin.ext h))
        change x.val = m at e
        omega
      let small : Fin m → Fin n := fun x =>
        ⟨if (f (inc x)).val < (f top).val then (f (inc x)).val else (f (inc x)).val - 1,
          by have hx := avoid x; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih m small
      intro a b eq
      have ha := avoid a
      have hb := avoid b
      have hv := congrArg Fin.val eq
      dsimp [small] at hv
      have values : (f (inc a)).val = (f (inc b)).val := by
        split at hv <;> split at hv <;> omega
      have eqInc : inc a = inc b := inj _ _ (Fin.ext values)
      have eqVal := congrArg (fun i : Fin (m+1) => i.val) eqInc
      exact Fin.ext eqVal
end RCC.Battery

namespace IW.Shadow
open IW
variable {T A : Type} {r h : Nat}
def Counts {m : Nat} (d : Nat) (e : Fin m → State (Fin r) T) :=
  (∀ i, level d (e i)) ∧ (∀ i j, e i=e j → i=j) ∧
    ∀ x, level d x → ∃ i, e i=x

theorem enumerate (hr : 0<r) (labels : Fin h → T)
    (inj : ∀ i j, labels i=labels j → i=j) (onto : ∀ t, ∃ i, labels i=t)
    (d : Nat) : ∃ e : Fin (h*r^d) → State (Fin r) T, Counts d e := by
  induction d with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    unfold Counts
    refine ⟨fun i => ([],labels i),fun _ => rfl,fun i j e => inj i j (congrArg Prod.snd e),?_⟩
    rintro ⟨xs,t⟩ l
    obtain ⟨i,k⟩ := onto t
    have eq : xs=[] := List.length_eq_zero_iff.mp l
    exact ⟨i,by simp [eq,k]⟩
  | succ d ih =>
    obtain ⟨e,a,b,c⟩ := ih
    rw [Nat.pow_succ,←Nat.mul_assoc]
    unfold Counts
    let f := fun i : Fin (h*r^d*r) =>
      (headQ hr i :: (e (tailQ hr i)).1,(e (tailQ hr i)).2)
    refine ⟨f,fun i => congrArg Nat.succ (a (tailQ hr i)),?_,?_⟩
    · intro i j eq
      simp only [f,Prod.mk.injEq,List.cons.injEq] at eq
      have tails := b (tailQ hr i) (tailQ hr j) (Prod.ext eq.1.2 eq.2)
      exact (rebuild hr i).symm.trans (by rw [eq.1.1,tails,rebuild])
    rintro ⟨xs,t⟩ l
    cases xs with
    | nil => simp [level] at l
    | cons q rest =>
      obtain ⟨j,hj⟩ := c (rest,t) (by simpa [level] using l)
      exact ⟨slot q j, by simp only [f,(slotParts hr q j).1,(slotParts hr q j).2,hj]⟩

theorem lower (hr : 0<r) (b : Task T A) (d : Nat)
    {e : Fin (h*r^d) → State (Fin r) T} (ct : Counts d e)
    {m : Nat} (s : small (lab (Fin r) b) d m) : h*r^d ≤ m := by
  classical
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨f,mem,fail⟩ := s (level d) (impossible b d _ (fun _ k => k))
  have all : allAt (image f) d := by
    apply Classical.byContradiction
    intro bad
    apply fail
    apply (missingIff b d _ _).mpr bad
    rintro _ ⟨i,rfl⟩
    exact mem i
  let pick := fun i => Classical.choose (all _ (ct.1 i))
  have spec (i) : f (pick i)=e i := Classical.choose_spec (all _ (ct.1 i))
  apply RCC.Battery.injectionSize m _ pick
  intro i j hj
  exact ct.2.1 i j ((spec i).symm.trans ((congrArg f hj).trans (spec j)))

theorem boolCount (hr : 0<r) (d : Nat) :
    ∃ e : Fin (2*r^d) → State (Fin r) Bool, Counts d e := by
  apply enumerate hr (fun i => decide (i.val=1))
  · intro i j eq
    by_cases a : i.val=1 <;> by_cases c : j.val=1 <;> simp [a,c] at eq <;> exact Fin.ext (by omega)
  intro t
  cases t
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem sharpBinary (hr : 0<r) (d : Nat) :
    small (lab (Fin r) binary) d (2*r^d) ∧
    ∀ m, small (lab (Fin r) binary) d m → 2*r^d ≤ m := by
  obtain ⟨_,e⟩ := boolCount hr d
  exact ⟨upper hr (by decide) (leafExact _ Prod.snd (by intros;rfl)) d,
    fun _ => lower hr _ d e⟩

theorem sharpActions (hr : 0<r) (hh : 2≤h) (d : Nat) :
    small (lab (Fin r) (forbidden h hh)) d (h*r^d) ∧
    ∀ m, small (lab (Fin r) (forbidden h hh)) d m → h*r^d ≤ m := by
  obtain ⟨_,e⟩ := enumerate hr (id : Fin h → Fin h)
    (fun _ _ eq => eq) (fun t => ⟨t,rfl⟩) d
  exact ⟨upper hr (by omega) (leafActions _) d,fun _ => lower hr _ d e⟩

end IW.Shadow
