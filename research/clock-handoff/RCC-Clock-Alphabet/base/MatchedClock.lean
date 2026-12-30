import CommonSuite
namespace Window.Common
open Meter Meter.Clock Schedule

def standard (ks : List Nat) (domain : Pool → Prop) :=
  ∀ (K : Type) (f : Nat → K) (C P : Pool),domain C →
    (∀ t j,P t j → ¬Good (eye f) C t j) → suite f C ks P

def fixed (n : Nat) (C : Pool) := ∃ h,C=ref (n+1) h
def pooled (n : Nat) (C : Pool) := ∀ i j,C i j → i≤n+1

theorem totalLaw (n k : Nat) (ks) :
    standard (k::ks) (fixed n) ↔ n≤k+ks.sum := by
  rw [← total]
  constructor
  · intro x K f h P p
    exact (single f _ _ _ _).mp (x K f _ P ⟨h,rfl⟩ p)
  rintro x K f _ P ⟨h,rfl⟩ v
  exact (single f _ _ _ _).mpr (x K f h P v)

theorem peakLaw (n : Nat) (ks) :
    standard ks (pooled n) ↔ ∃ k,k∈ks ∧ n≤k := by
  constructor
  · intro x
    have v : ∀ t j,ref (n+2) 0 t j → ¬Good (eye lastBit) (Reset.pool n) t j := by
      rintro _ _ ⟨rfl,rfl⟩ g
      exact (Reset.noPooling n).2 (Cap.every _ _ _ _ g n)
    have d := x Bool lastBit (Reset.pool n) (ref (n+2) 0) (by
      rintro _ _ ⟨_,b,_⟩;exact b) v
    obtain ⟨k,b,z⟩ := escape _ _ _ _ (n+2) 0 d ⟨rfl,rfl⟩
    exact ⟨k,b,(Reset.exactPeak _ _).mp z⟩
  intro h K f C P a g
  exact build f C ks P n a g (.inr h)

-- Require a nonempty set of strictly positive timers and even require
-- that the maximal reference time actually occurs.
def anchored (n : Nat) (C : Pool) :=
  pooled n C ∧ (∃ j,C (n+1) j) ∧ ∀ i j,C i j → 0<i

theorem anchoredPeak (n k : Nat) (ks : List Nat) :
    standard (k::ks) (anchored n) ↔ ∃ i,i∈(k::ks) ∧ n≤i := by
  constructor
  · intro x
    by_cases b : n=0
    · exact ⟨k,List.mem_cons_self,by omega⟩
    have v : ∀ t j,ref (n+2) 0 t j → ¬Good (eye lastBit) (Reset.pool n) t j := by
      rintro _ _ ⟨rfl,rfl⟩ g
      exact (Reset.noPooling n).2 (Cap.every _ _ _ _ g n)
    have a : anchored n (Reset.pool n) := by
      refine ⟨?_,⟨0,by omega,Nat.le_refl _,rfl⟩,?_⟩
      · rintro _ _ ⟨_,g,_⟩;exact g
      rintro _ _ ⟨g,_,_⟩;omega
    obtain ⟨j,h,e⟩ := escape _ _ _ _ (n+2) 0
      (x Bool lastBit _ _ a v) ⟨rfl,rfl⟩
    exact ⟨j,h,(Reset.exactPeak _ _).mp e⟩
  intro w K f C P a v
  exact build f C _ P n a.1 v (.inr w)

theorem matched (n k : Nat) (ks) :
    (standard (k::ks) (fixed n) ∧ ¬standard (k::ks) (anchored n)) ↔
      n≤k+ks.sum ∧ ∀ i,i∈(k::ks) → i<n := by
  rw [totalLaw,anchoredPeak]
  simp only [not_exists,not_and,Nat.not_le]

theorem streams (b : Nat → Nat) :
    ((∀ n,∃ s,standard (initial b s) (fixed n)) ↔ allSingle b) ∧
    ((∀ n,∃ s,standard (initial b s) (anchored n)) ↔ allPools b) := by
  constructor
  · simp only [initial,allSingle,total,totalLaw]
  rw [peaks]
  constructor
  · intro x n
    obtain ⟨s,z⟩ := x n
    obtain ⟨k,a,g⟩ := (anchoredPeak n _ _).mp z
    obtain ⟨i,_,rfl⟩ := (Schedule.mem _ _ _).mp a
    exact ⟨i,g⟩
  intro a n
  obtain ⟨i,x⟩ := a n
  exact ⟨i,(anchoredPeak n _ _).mpr ⟨_,(Schedule.mem _ _ _).mpr ⟨i,Nat.le_refl _,rfl⟩,x⟩⟩

theorem witness :
    (∀ n,∃ s,standard (initial (fun _ => 1) s) (fixed n)) ∧
    ¬(∀ n,∃ s,standard (initial (fun _ => 1) s) (anchored n)) :=
  ⟨(streams _).1.mpr separation.1,fun v => separation.2 ((streams _).2.mp v)⟩
end Window.Common
