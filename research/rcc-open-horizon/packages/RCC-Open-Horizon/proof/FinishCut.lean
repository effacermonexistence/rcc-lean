import SampleClock
namespace FinishCut
open ReadCut SampleClock

-- Reading time n means n slots have elapsed: samples 0 through n-1.
theorem readPrefix {w u : Word} {c : Budget} {n : Nat} {v : Bool}
    (valid : timed c n v w) (p : u <+: w) (long : start c ≤ u.length) :
    sees c u.length v u := by
  obtain ⟨z,rfl⟩ := p
  have h := (included c n v _ valid).2
  rw [List.drop_append_of_le_length long] at h
  simp only [fits,List.count_append] at h
  obtain ⟨i,j,k⟩ := h
  exact ⟨rfl,by omega,fun e => by have r := j e;omega,fun e => by have r := k e;omega⟩

theorem enough (c : Budget) (limit δ : Nat) (ok : cost c+δ≤limit) :
    within c limit δ (atDeadline c (cost c)) := by
  intro v w h
  have decideAt (u : Word) (p : u <+: w) (e : u.length=cost c) :
      atDeadline c (cost c) u = some (!v) := by
    have a := readPrefix h p (by unfold cost at e; omega)
    have b := decode c _ (Nat.le_of_eq e.symm) v _ a
    simp [atDeadline,e,b]
  constructor
  · have k : (w.take (cost c)).length=cost c := by rw [List.length_take,h.1];omega
    exact ⟨_,List.take_prefix _ _,decideAt _ (List.take_prefix _ _) k,fun _ => by omega⟩
  intro u p r a
  have b : u.length=cost c := by
    by_cases k : u.length=cost c
    · exact k
    simp [atDeadline,k] at a
  exact Option.some.inj (a.symm.trans (decideAt _ p b))

def last (c : Budget) := start c+c.a+c.b+c.e
def branch (c : Budget) (limit : Nat) (v : Bool) :=
  clash c (last c) ++ List.replicate (limit-last c) (some v)

theorem validBranch (c : Budget) (limit : Nat) (long : last c ≤ limit) (v : Bool) :
    timed c limit v (branch c limit v) := by
  have small : last c < cost c := Nat.lt_succ_self _
  have a := (common c _ small v).2
  have pre : start c ≤ (clash c (last c)).length := by rw [lengthClash];unfold last;omega
  refine ⟨?_,?_,c.drain,c.lag,Nat.le_refl _,Nat.le_refl _,?_⟩
  · simp only [branch,List.length_append,lengthClash,List.length_replicate];omega
  · have b := (attainable c _ small v).2.1
    simpa [branch,List.count_replicate] using b
  change errors (start c) v _ ≤ _
  unfold errors branch
  rw [List.take_append_of_le_length pre,List.drop_append_of_le_length pre,firstZero,Nat.zero_add]
  cases v
  · simpa [List.count_replicate] using a.2.2 rfl
  simpa [List.count_replicate] using a.2.1 rfl

theorem necessary (c : Budget) (limit δ : Nat) (f : Policy)
    (ok : within c limit δ f) : cost c + δ ≤ limit := by
  have enoughRead : cost c ≤ limit := by
    apply (online c limit).mp
    refine ⟨f,?_⟩
    intro v w h
    obtain ⟨⟨u,p,a,_⟩,b⟩ := ok v w h
    exact ⟨⟨u,p,a⟩,b⟩
  have low : last c ≤ limit := Nat.le_trans (Nat.le_succ _) enoughRead
  obtain ⟨u,p,fire,early⟩ := (ok false _ (validBranch c limit low false)).1
  have time := early rfl
  have wait : last c < u.length := by
    apply Nat.lt_of_not_ge
    intro short
    have front : u <+: clash c (last c) := by
      rw [List.prefix_iff_eq_take] at p ⊢
      unfold branch at p
      rw [List.take_append_of_le_length (by rw [lengthClash];exact short)] at p
      exact p
    have other : u <+: branch c limit true := front.trans (List.prefix_append _ _)
    exact Bool.noConfusion ((ok true _ (validBranch c limit low true)).2 u other _ fire)
  change last c+1+δ ≤ limit
  omega

theorem sharp (c : Budget) (limit δ : Nat) :
    (∃ f, within c limit δ f) ↔ cost c + δ ≤ limit :=
  ⟨fun ⟨f,h⟩ => necessary c limit δ f h,fun ok => ⟨_,enough c limit δ ok⟩⟩

-- Even without a *uniform* deadline a finite irreversible decision
-- on the all-zero lost run can be copied by a later delivery.
def zeros (n : Nat) : Word := List.replicate n (some false)
def servesLoss (f : Policy) := ∃ n, f (zeros n) = some true
def respectsLate (f : Policy) :=
  ∀ d : Nat, ∀ u : Word, u <+: (zeros d ++ [some true]) → f u ≠ some true

theorem unbounded (f : Policy) : ¬(servesLoss f ∧ respectsLate f) := by
  rintro ⟨⟨n,h⟩,safe⟩
  exact safe n _ (List.prefix_append _ _) h

theorem noEarly (d n : Nat) (late : n≤d) :
    timed ⟨d,0,0,0,0⟩ n true (zeros n) ∧ timed ⟨d,0,0,0,0⟩ n false (zeros n) := by
  have g (v : Bool) : timed ⟨d,0,0,0,0⟩ n v (zeros n) := by
    refine ⟨List.length_replicate,by simp [zeros,List.count_replicate],d,0,Nat.le_refl _,Nat.le_refl _,?_⟩
    simp [errors,zeros,List.count_replicate,List.drop_replicate,Nat.sub_eq_zero_of_le late]
  exact ⟨g true,g false⟩
end FinishCut
