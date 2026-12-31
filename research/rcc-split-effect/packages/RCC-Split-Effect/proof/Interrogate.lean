import FinishCut

/- Passive tools are modeled by stable answers. History is newest first.
   A tool that changes the physical state is a different experiment. -/
namespace Interrogate
variable {X Q R : Type}
abbrev Plan (Q R : Type) := List (Q × R) → Sum Bool Q
inductive Finishes (f : Plan Q R) (reply : Q → R) :
    List (Q × R) → Bool → List Q → Prop where
  | stop (h b) : f h = .inl b → Finishes f reply h b []
  | ask (h q b qs) : f h = .inr q →
      Finishes f reply ((q,reply q)::h) b qs → Finishes f reply h b (q::qs)
def solves (read : X → Q → R) (unit : X → Bool) (f : Plan Q R) :=
  ∀ x, ∃ qs, Finishes f (read x) [] (!(unit x)) qs

theorem single {f : Plan Q R} {r : Q → R} {h a l}
    (run : Finishes f r h a l) :
    ∀ b m, Finishes f r h b m → a=b := by
  induction run with
  | stop h a u =>
    intro b m g
    cases g with
    | stop _ _ w => rw [u] at w;exact Sum.inl.inj w
    | ask _ _ _ _ w _ => rw [u] at w;contradiction
  | ask h q a qs u _ ih =>
    intro b m g
    cases g with
    | stop _ _ w => rw [u] at w;contradiction
    | ask _ j _ js w z =>
      rw [u] at w
      have k := Sum.inr.inj w
      subst j
      exact ih b js z

theorem samePath {f : Plan Q R} {r s : Q → R} {h a l}
    (run : Finishes f r h a l) (eq : ∀ q, q∈l → r q=s q) :
    Finishes f s h a l := by
  induction run with
  | stop h b done => exact .stop _ _ done
  | ask h q b qs u _ ih =>
    apply Finishes.ask _ _ _ _ u
    rw [←eq q (by simp)]
    exact ih (fun i t => eq i (List.mem_cons_of_mem _ t))

theorem finiteWitness {read : X → Q → R} {unit : X → Bool} {f : Plan Q R}
    (ok : solves read unit f) (x : X) :
    ∃ qs : List Q, ∀ y, (∀ q, q∈qs → read x q=read y q) → unit x=unit y := by
  obtain ⟨qs,g⟩ := ok x
  refine ⟨qs,?_⟩
  intro y eq
  obtain ⟨t,h⟩ := ok y
  have b := single (samePath g eq) _ _ h
  cases k : unit x <;> cases j : unit y <;> simp_all

theorem blind (read : X → Q → R) (unit : X → Bool) (x y : X)
    (eq : ∀ q, read x q=read y q) (ne : unit x≠unit y) :
    ¬∃ f, solves read unit f := by
  rintro ⟨f,h⟩
  obtain ⟨_,bound⟩ := finiteWitness h x
  exact ne (bound y (fun q _ => eq q))

-- Lost = none. An effect produces a persistent witness at precisely
-- one unknown address. Every opposite pair is distinguishable.
def spot (x : Option Nat) (q : Nat) : Bool := decide (x=some q)

theorem pairwise (x y : Option Nat) (ne : x.isSome≠y.isSome) :
    ∃ q, spot x q ≠ spot y q := by
  cases x with
  | none => cases y with
    | none => exact False.elim (ne rfl)
    | some i => exact ⟨i,by simp [spot]⟩
  | some i => cases y with
    | none => exact ⟨i,by simp [spot]⟩
    | some j => exact False.elim (ne rfl)

theorem small (qs : List Nat) (q : Nat) (h : q∈qs) : q≤qs.sum := by
  induction qs with
  | nil => contradiction
  | cons i t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|z
    · omega
    have u := ih z;omega

theorem noTotalSearch : ¬∃ f, solves spot Option.isSome f := by
  rintro ⟨f,ok⟩
  obtain ⟨qs,works⟩ := finiteWitness ok none
  have bad := works (some (qs.sum+1)) (by
    intro q h
    have ne : qs.sum+1≠q := by have b := small _ _ h;omega
    simp [spot,ne])
  exact Bool.false_ne_true bad

-- When one probe directly witnesses the settled effect, one read works.
def askOnce : Plan Unit Bool
  | [] => .inr ()
  | (_,b)::_ => .inl (!b)

theorem one : solves (fun (x : Bool) (_ : Unit) => x) id askOnce :=
  fun _ => ⟨[()],.ask _ _ _ _ rfl (.stop _ _ rfl)⟩
end Interrogate
