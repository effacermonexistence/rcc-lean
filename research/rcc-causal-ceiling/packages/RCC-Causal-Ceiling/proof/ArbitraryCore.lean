import ExposureCap

namespace ArbitraryCore
open TraceBudget
variable {S : Type} (E : Graph S)
-- The private machine can encode new code, representations, histories,
-- oracles and versions in H. It selects any enabled transition, or stutters.
-- The admitted transition relation is the causal boundary under study.
abbrev Algorithm (S H : Type) := S → H → Nat × S × H
def admissible {H} (M : Algorithm S H) :=
  ∀ x h, let y := M x h
         E x y.1 y.2.1 ∨ (y.1=0 ∧ y.2.1=x)
def actual {H} (M : Algorithm S H) : Graph (S × H) :=
  fun x k y => M x.1 x.2=(k,y)
def allPrograms (s : S) (b : Nat) :=
  ∀ (H : Type) (M : Algorithm S H), admissible E M → ∀ h, cap (actual M) (s,h) b

theorem projects {H} {M : Algorithm S H} (g : admissible E M) (x h) :
    refinement E (actual M) Prod.fst (x,h) := by
  intro y _ c z t
  have v := g y.1 y.2
  change M y.1 y.2=(c,z) at t
  dsimp only at v
  rw [t] at v
  rcases v with k|⟨e,u⟩
  · exact ⟨_,Nat.le_refl _,single E k⟩
  exact ⟨0,by change c=0 at e;omega,by change z.1=y.1 at u;rw [u];exact .nil _⟩

-- A finite script provides the reverse witness, without granting authority
-- to make up a transition. Invalid instructions lead only to stuttering.
noncomputable def program : Algorithm S (List (Nat × S)) := by
  classical
  exact fun x l => match l with
    | [] => (0,x,[])
    | (c,y)::u => if E x c y then (c,y,u) else (0,x,u)

theorem allowed : admissible E (program E) := by
  classical
  intro x h
  cases h with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons b t =>
    rcases b with ⟨c,y⟩
    by_cases k : E x c y <;> simp [program,k]

theorem scripts {x y c} (v : Walk E x c y) :
    ∃ l, Walk (actual (program E)) (x,l) c (y,[]) := by
  classical
  induction v with
  | nil => exact ⟨[],.nil _⟩
  | @step x a y _ _ u _ ih =>
    obtain ⟨l,t⟩ := ih
    exact ⟨(a,y)::l,.step (by simp [actual,program,u]) t⟩

theorem exact (s : S) (b : Nat) : allPrograms E s b ↔ cap E s b := by
  constructor
  · intro k c y p
    obtain ⟨l,t⟩ := scripts E p
    exact k _ _ (allowed E) l _ _ t
  exact fun k _ _ g h => transfer E _ (projects E g s h) k

theorem criterion (s : S) : (∃ b, allPrograms E s b) ↔ ∃ v, price E s v :=
  (exists_congr fun b => exact E s b).trans (finiteIff E s)

theorem forMenus {K : Type} (rules : Lineage.Menu K) (s : List K) (B : Nat) :
    allPrograms (Lineage.Rewrite rules) s B ↔
    ∃ v, Lineage.prices rules s v ∧ Lineage.total v s≤B :=
  (exact ..).trans (Lineage.localIff ..)
end ArbitraryCore

namespace Workshop
open TraceBudget Lineage ArbitraryCore Kind
theorem uniformAuthority (B : Nat) :
    allPrograms (Rewrite rules) [root] B ↔ 4≤B := by
  rw [ArbitraryCore.exact]
  constructor
  · intro h
    obtain ⟨_,e⟩ := four.2
    exact h _ _ e
  exact fun b c y t => Nat.le_trans (four.1 c y t) b

-- An entire pair of aggregate reachability classes collapses to the
-- human bit, even though the contact states may be different.
def compatible (grant : Bool) (m : Fin 128) :=
  if grant then Coupling.afford (Rewrite rules) [pair] (7-PipeRows.mass 7 m.val)
  else Coupling.afford (Rewrite rules) [root] (PipeRows.mass 7 m.val)
def signal (m : Fin 128) := decide (0<PipeRows.cell PipeRows.second m.val)
theorem obey {b m} (h : compatible b m) : signal m=b := by
  cases b with
  | false =>
    have t := (previousBoard m).1 h
    simp [signal,t]
  | true => exact decide_eq_true ((previousBoard m).2 h)
theorem invariantOutput {b p q} (x : compatible b p) (y : compatible b q) :
    signal p=signal q := (obey x).trans (obey y).symm

theorem traceMatch (command : Nat → Bool) (run : Nat → Fin 128)
    (h : ∀ t, compatible (command t) (run t)) :
    (fun t => signal (run t))=command :=
  funext (fun t => obey (h t))
end Workshop
