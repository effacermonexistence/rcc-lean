import Team
namespace Replace
open Team
variable {S : Type} (E : S → S → Prop) (A : S → Prop)
-- A segment of n skipped edges and then a departure from an active state.
inductive Hit : Nat → S → S → Prop
| now {x y} : A x → E x y → Hit 0 x y
| later {x y z n} : E x y → Hit n y z → Hit (n+1) x z
def Jump (y x : S) := ∃ n, Hit E A n x y
def Eventual (f : Nat → S) := ∃ N, ∀ n, N≤n → ¬ A (f n)

theorem absence (x : S) (h : Acc (Jump E A) x) :
    ∀ f : Nat → S, f 0=x → (∀ i,E (f i) (f (i+1))) → Eventual A f := by
  induction h with
  | intro x _ ih =>
    intro f z e
    by_cases v : ∃ n, A (f n)
    · obtain ⟨n,a⟩ := v
      have u (j k : Nat) (eq : k+j=n) : Hit E A j (f k) (f (n+1)) := by
        induction j generalizing k with
        | zero => have : k=n := by omega
                  subst k; exact .now a (e n)
        | succ j recu => exact .later (e k) (recu (k+1) (by omega))
      subst x
      obtain ⟨b,l⟩ := ih _ ⟨n,u n 0 (by omega)⟩ (fun i => f (n+1+i)) rfl
        (fun i => e (n+1+i))
      refine ⟨n+1+b,fun i le => ?_⟩
      have h := l (i-(n+1)) (by omega)
      simpa only [show n+1+(i-(n+1))=i by omega] using h
    · exact ⟨0,fun i _ a => v ⟨i,a⟩⟩

def Plan (x : S) (k : Nat) := ∃ y, Hit E A k x y ∧ ¬ Acc (Jump E A) y
theorem nextPlan (x : S) (h : ¬Acc (Jump E A) x) : ∃ k, Plan E A x k := by
  apply Classical.byContradiction
  intro no
  apply h
  constructor
  rintro y ⟨k,e⟩
  exact Classical.byContradiction fun b => no ⟨k,y,e,b⟩
theorem retirement (x : S) : Acc (Jump E A) x ↔
    ∀ f : Nat → S, f 0=x → (∀ i,E (f i) (f (i+1))) → Eventual A f := by
  refine ⟨absence E A x,?_⟩
  intro good
  apply Classical.byContradiction
  intro bad
  let B := {p : S × Nat // Plan E A p.1 p.2}
  have step (b : B) : ∃ c : B, E b.val.1 c.val.1 ∧
      (¬ A b.val.1 → c.val.2 < b.val.2) := by
    obtain ⟨⟨u,k⟩,y,h,m⟩ := b
    change Hit E A k u y at h
    cases h with
    | now a e =>
      obtain ⟨j,v⟩ := nextPlan E A _ m
      exact ⟨⟨(_,j),v⟩,e,fun n => False.elim (n a)⟩
    | @later _ v _ j e h => exact ⟨⟨(v,j),_,h,m⟩,e,fun _ => Nat.lt_succ_self _⟩
  obtain ⟨k,w⟩ := nextPlan E A _ bad
  let f : Nat → B := Nat.rec ⟨(x,k),w⟩ (fun _ b => (step b).choose)
  obtain ⟨N,l⟩ := good (fun i => (f i).val.1) rfl (fun i => (step (f i)).choose_spec.1)
  have d (n) : (f (N+n)).val.2 + n ≤ (f N).val.2 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have e : (f (N+n+1)).val.2 < (f (N+n)).val.2 :=
        (step (f (N+n))).choose_spec.2 (l _ (by omega))
      change (f (N+n+1)).val.2 + (n+1) ≤ (f N).val.2; omega
  have := d ((f N).val.2+1)
  omega
end Replace
