import Regimes

namespace Trust.Regime
open Interlock
variable {J : Type}
variable (D H K n k b w : Nat) (a d : J → Nat) (z : Front.Plan)
def works :=
  ∃ m, ∃ pm : 0<m, device (z.model m pm) D H K n k b m w a d
def longest (m : Nat) := 0<m ∧ z.fits m D H ∧ ∀ j, z.fits j D H → j≤m

theorem room : (∃ m, longest D H z m) ↔ z.fits 1 D H := by
  constructor
  · rintro ⟨m,pos,e,_⟩
    exact z.monotone pos e
  · intro one
    let P := fun i => i=0 ∨ z.fits i D H
    obtain ⟨m,x,h⟩ := Human.largest P (Or.inl rfl) D (by
      rintro i (rfl|f)
      · omega
      have := f.2.2.1
      unfold Front.Plan.maxTime at this
      omega)
    have pos : 1≤m := h 1 (Or.inr one)
    exact ⟨m,pos,x.resolve_left (by omega),fun j y => h j (Or.inr y)⟩

-- A longer admissible batch never reduces the route cap. There is
-- no charge for the mode tag *except* its separate alphabet constraint.
theorem optimum [Nonempty J] (pw : 0<w) {m} (atMax : longest D H z m) :
    works D H K n k b w a d z ↔
      (∀ j, a j+d j < cap n k b m w) ∧
      ¬Packing.spread a (fun j => cap n k b m w - 1 - d j) (fun _ => True) (K+1) := by
  rw [← Packing.interval]
  constructor
  · rintro ⟨i,p,h⟩
    obtain ⟨ok,tag,q⟩ := (commonCode _ _ _ _ _ _ _ _ _ _ _ pw).mp h
    have le := atMax.2.2 i ((z.uniform i D H p).mp ok)
    refine ⟨tag,fun x y t => ?_⟩
    have u := q x y t
    have l := Nat.mul_le_mul_right b le
    unfold cap at *
    omega
  · intro h
    refine ⟨m,atMax.1,(commonCode _ _ _ _ _ _ _ _ _ _ _ pw).mpr ⟨?_,h⟩⟩
    exact (z.uniform _ _ _ _).mpr atMax.2.1

-- An arbitrary number of pairwise incompatible contexts all satisfying
-- their separate feasibility conditions, with one sharp label per context.
def low (i : Fin n) := i.val
def hi (i : Fin n) := n-1-i.val

theorem many :
    Packing.group (low n) (hi n) n K ↔ n≤K := by
  constructor
  · intro p
    have blocked := ((Packing.interval _ _ _ _).mp p).2
    have make (t : Nat) (P : Fin n → Prop) (l : t≤n)
        (a : ∀ i : Fin n,n-t≤i.val → P i) :
        Packing.spread (low n) (fun j => n-1-hi n j) P t := by
      induction t generalizing P with
      | zero => trivial
      | succ t ih =>
        let i : Fin n := ⟨n-(t+1),by omega⟩
        refine ⟨i,a i (Nat.le_refl _),ih _ (by omega) ?_⟩
        intro j u
        exact ⟨a j (by omega),by simp only [hi,low,i];omega⟩
    exact Nat.le_of_not_lt (fun q => blocked (make _ _ q (fun _ _ => trivial)))
  · intro h
    refine ⟨Fin.castLE h,fun i j q => ?_⟩
    have v : i.val=j.val := congrArg (@Fin.val K) q
    unfold low hi
    omega
theorem sharp (hn : 0<n) :
    device Panel.count 1 0 K n 1 n 1 1 (low n) (hi n) ↔ n≤K := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ok : Panel.count.ok 1 0 := fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩
  rw [commonCode _ _ _ _ _ _ _ _ _ _ _ (by decide : 0<1),
      show cap n 1 n 1 1=n by simp [cap],many]
  exact and_iff_right ok
end Trust.Regime
