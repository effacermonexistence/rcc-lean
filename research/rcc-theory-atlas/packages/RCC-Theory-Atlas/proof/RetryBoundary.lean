import DecisionSignal
namespace RetryBoundary
open Horizon
variable {A : Type}
abbrev Gate (A : Type) := (n : Nat) → (Fin n → A) → Bool

-- True authorizes an extra dispatch; the receiver must latch the first
-- approval. A gate has no duty to tell a paid case from waiting.
def protects (L : Language A) (g : Gate A) :=
  ∀ x, L true x → ∀ n, g n (view x n)=false
def serves (L : Language A) (g : Gate A) :=
  ∀ x, L false x → ∃ n, g n (view x n)=true
def repairable (L : Language A) := ∃ g, protects L g ∧ serves L g

theorem blocked (L : Language A) (g : Gate A) (ok : protects L g)
    (x : Stream A) (h : limit L true x) (n : Nat) : g n (view x n)=false := by
  obtain ⟨y,k,e⟩ := h n
  rw [←e];exact ok _ k n

theorem law (L : Language A) :
    repairable L ↔ ∀ x, L false x → ¬limit L true x := by
  classical
  constructor
  · rintro ⟨g,ok,h⟩ x p q
    obtain ⟨n,t⟩ := h x p
    exact Bool.false_ne_true ((blocked _ _ ok _ q n).symm.trans t)
  intro h
  let g : Gate A := fun n p => decide (¬possible L true n p)
  refine ⟨g,?_,?_⟩
  · intro x k n
    exact decide_eq_false (fun z => z (actual k n))
  intro x k
  obtain ⟨n,t⟩ := Classical.not_forall.mp (h x k)
  exact ⟨n,decide_eq_true t⟩

def dual (L : Language A) : Language A := fun b => L (!b)
theorem split (L : Language A) :
    online L ↔ repairable L ∧ repairable (dual L) := by
  rw [each,law,law]
  constructor
  · intro g;exact ⟨g false,g true⟩
  rintro ⟨a,b⟩ v
  cases v
  · exact a
  exact b

-- Direction matters. The same two classes with opposite duties
-- admit timely positive authorizations on one side, not the other.
open PromiseGap
theorem impossible : ¬repairable original := by
  intro h
  exact (law original).mp h _ realLoss foreverPossible

theorem differs : repairable (dual original) ∧ ¬online (dual original) := by
  have clean : ∀ z, original false z → ∀ k,
      (z k).2=[some (z k).1] := by
    rintro z ⟨_,⟨d,rfl⟩,t⟩ k
    obtain ⟨a,w,b,s⟩ := t k
    have len : w.length=1 := b.1.trans a
    have drift : (LimitLab.later d k).drift=0 := by
      unfold LimitLab.later;split <;> rfl
    have e : (LimitLab.later d k).c.e=0 := by
      unfold LimitLab.later;split <;> rfl
    have g : (LimitLab.later d k).c.b=0 := by
      unfold LimitLab.later;split <;> rfl
    have b0 := b.2.1
    rw [e] at b0
    obtain ⟨u,v,_,_,m⟩ := b.2.2
    have z0 := congrArg (List.count (some true)) (List.take_append_drop (u+v) w)
    rw [List.count_append] at z0
    have b1 : w.count (some true)≤0 := by rw [←g,←z0];exact m
    have eq : w=[some false] := by
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp len
      cases q with
      | none => simp at b0
      | some i => cases i <;> simp_all
    rw [eq,drift] at s
    generalize (z k).2=r at s ⊢
    cases s with
    | report _ x h j v =>
      cases v
      simp [Meter.level];omega
  have sep : repairable (dual original) := by
    apply (law _).mpr
    rintro x ⟨_,⟨d,rfl⟩,t⟩ h
    obtain ⟨y,k,v⟩ := h (d+1)
    have eq : y d=x d := congrFun v ⟨d,Nat.lt_succ_self _⟩
    have u := clean y k d
    rw [eq] at u
    have item := t d
    simp only [LimitLab.later,Nat.lt_irrefl,if_false] at item
    have alt : VersionRead.data BlindFleet.narrow false (x d).1 (x d).2 := by
      rw [u]
      exact VersionTwins.constantSeries _ _ _ _ ⟨(x d).1,by simp [BlindFleet.narrow,BlindFleet.minimal],
        by simp [BlindFleet.narrow,BlindFleet.minimal],by simp [Meter.level]⟩ 1
    have bad := (VersionTwins.exactOverlap BlindFleet.narrow BlindFleet.narrow 1).mp
      ⟨_,_,item.1,item.2,alt⟩
    have good : VersionRead.gap BlindFleet.narrow BlindFleet.narrow ∧
        1≥VersionRead.depth BlindFleet.narrow BlindFleet.narrow := by unfold VersionRead.gap;decide
    exact Nat.not_lt_of_ge good.2 (bad.resolve_left (fun p => p good.1))
  refine ⟨sep,?_⟩
  intro h
  have d : dual (dual original)=original := by funext b;cases b <;> rfl
  have bad := ((split _).mp h).2
  rw [d] at bad
  exact impossible bad
end RetryBoundary
