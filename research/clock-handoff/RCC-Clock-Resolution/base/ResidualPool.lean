import Meter
namespace Meter
open Drain Drain.Machine
variable {K W A O V Y : Type} (k : Eye K)
def legal (P : Pool) (q : K) (d c : Nat) :=
  0<d ∧ ∀ i j,P i j → k i j=q → d≤i ∧ c≤j
def post (P : Pool) (q : K) (d c : Nat) : Pool :=
  fun i j => P (i+d) (j+c) ∧ k (i+d) (j+c)=q
-- Every affordable positive-duration continuation must transfer, including
-- all subsequent opportunities to observe the remaining budgets.
inductive Good : Pool → Nat → Nat → Prop where
  | settled {P t h} : zero P → Good P t h
  | advance {P t h}
      (cost : ∀ d c,legal k P (k t h) d c → d≤t ∧ c≤h)
      (later : ∀ d c,legal k P (k t h) d c →
        Good (post k P (k t h) d c) (t-d) (h-c)) : Good P t h

theorem transfer {P t h} (q : Good k P t h) (m : Device K W A O)
    (p : Controller O A) (s : W) (w : ∀ i j,P i j → m.Safe k p s i j) :
    m.Safe k p s t h := by
  induction q generalizing p s with
  | settled z =>
    obtain ⟨b,a⟩ := z
    have u := m.expired k (w _ _ a)
    exact .rest u.1 u.2
  | @advance P t h pay _ ih =>
    have seen : ∃ i j,P i j ∧ k i j=k t h := by
      apply Classical.byContradiction
      intro no
      have z := (pay (t+1) 0 ⟨Nat.zero_lt_succ _,fun i j a b =>
        False.elim (no ⟨i,j,a,b⟩)⟩).1
      omega
    obtain ⟨i,j,u,e⟩ := seen
    by_cases a : m.quiet s
    · exact .rest a (m.off k (w _ _ u) a)
    have use (o x d c) (r : m.fire s (k t h) (p []) o x d c) (b f)
        (g : P b f) (z : k b f=k t h) :
        (m.allow s (k t h) (p []) o x ∧ 0<d ∧ d≤b ∧ c≤f) ∧
        m.Safe k (tail p o) x (b-d) (f-c) := by
      rw [←z] at r ⊢
      cases w b f g with
      | rest y => exact False.elim (a y)
      | play _ _ l n => exact ⟨l _ _ _ _ r,n _ _ _ _ r⟩
    have legit (o x d c) (r : m.fire s (k t h) (p []) o x d c) :
        legal k P (k t h) d c :=
      ⟨(use _ _ _ _ r i j u e).1.2.1,fun b f g z => (use _ _ _ _ r b f g z).1.2.2⟩
    refine .play a ?_ ?_ ?_
    · rw [←e]
      cases w i j u with
      | rest y => exact False.elim (a y)
      | play _ l => exact l
    · intro o x d c r
      exact ⟨(use _ _ _ _ r _ _ u e).1.1,(legit _ _ _ _ r).1,pay d c (legit _ _ _ _ r)⟩
    intro o x d c r
    apply ih _ _ (legit _ _ _ _ r)
    rintro b f ⟨g,z⟩
    simpa only [Nat.add_sub_cancel] using (use _ _ _ _ r _ _ g z).2

def order (P Q : Y → Belief V) :=
  ∀ z,∃ y,∀ v,Q z v → forced P v.s ∨ Good k (slice P y v.s) v.ticks v.harm
theorem sufficesFor (P Q : Y → Belief V) (h : order k P Q) :
    refines k P Q := by
  intro S B C m e pass z
  obtain ⟨y,w⟩ := h z
  obtain ⟨p,a⟩ := pass y
  refine ⟨p,?_⟩
  intro v u
  rcases w v u with ⟨y',b,s⟩|q
  · obtain ⟨r,l⟩ := pass y'
    have ok := m.expired k (l ⟨v.s,0,b⟩ s)
    exact .rest ok.1 ok.2
  exact transfer k q m p (e v.s) (fun i j x => a ⟨_,i,j⟩ x)
end Meter
