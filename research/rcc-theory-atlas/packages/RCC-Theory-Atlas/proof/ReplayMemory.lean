import Belief
namespace ReplayMemory
open OneSink
abbrev History (n : Nat) := Fin n → Bool
def encode {n : Nat} (x : History n) := WordBudget.pack 2 n (fun i => (x i).toNat)
def decode (n k : Nat) : History n := fun i => decide (WordBudget.read 2 n k i=1)

theorem round {n : Nat} (x : History n) : decode n (encode x)=x := by
  have z := WordBudget.round 2 n (by decide) (fun i => (x i).toNat)
    (fun i => Conservative.bitLt _)
  funext i
  unfold decode encode
  rw [z];dsimp only;cases x i <;> rfl

theorem inverse (n k : Nat) (ok : k<2^n) : encode (decode n k)=k := by
  have bits : (fun i => (decode n k i).toNat)=WordBudget.read 2 n k := by
    funext i
    have z := WordBudget.readSmall 2 n k (by decide) i
    unfold decode
    by_cases u : WordBudget.read 2 n k i=1
    · simp [u]
    have a : WordBudget.read 2 n k i=0 := by omega
    simp [a]
  unfold encode;rw [bits];exact WordBudget.back _ _ _ (by decide) ok

-- The next attempt may be any of n still-eligible identities.
-- An exact sink must serve an unseen key and suppress a spent one.
def implements (n m : Nat) (remember : History n → Nat) (allow : Nat → Fin n → Bool) :=
  (∀ h, remember h<m) ∧
  ∀ h i, (h i).toNat+(allow (remember h) i).toNat=1

theorem distinguish {n m : Nat} {f g} (ok : implements n m f g)
    (a b : History n) (same : f a=f b) : a=b := by
  funext i
  have x := ok.2 a i
  have y := ok.2 b i
  rw [same] at x
  have u := Nat.add_right_cancel (x.trans y.symm)
  cases p : a i <;> cases q : b i <;> simp [p,q] at u ⊢

theorem minimum (n m : Nat) :
    (∃ f g, implements n m f g) ↔ 2^n≤m := by
  constructor
  · rintro ⟨f,g,w⟩
    let h := fun i => f (decode n i)
    let l := List.range (2^n)
    have inj : (l.map h).Nodup := by
      unfold List.Nodup;rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (show l.Nodup from List.nodup_range)
      intro i j x y ne e
      have a := congrArg encode (distinguish w (decode n i) (decode n j) e)
      rw [inverse _ _ (List.mem_range.mp x),inverse _ _ (List.mem_range.mp y)] at a
      exact ne a
    have inside : l.map h ⊆ List.range m := by
      intro z a;obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
      exact List.mem_range.mpr (w.1 _)
    have v := Mobile.shorter inj inside
    simpa [l] using v
  intro hi
  refine ⟨encode,fun k i => !(decode n k i),?_,?_⟩
  · intro h
    exact Nat.lt_of_lt_of_le (WordBudget.smallWord 2 n (fun i => (h i).toNat)
        (fun i => Conservative.bitLt _)) hi
  intro h i
  dsimp only;rw [round];cases h i <;> decide

-- Two orderings of a non-atomic effect and its durable mark.
def torn (effect mark : Bool) : State Unit :=
  ⟨fun _ => effect.toNat,fun _ => mark,fun _ => false⟩
theorem ordering :
    (applyOnce (torn true false) ()).effects ()=2 ∧
    (applyOnce (torn false true) ()).effects ()=0 ∧
    (applyOnce (torn true true) ()).effects ()=1 ∧
    (applyOnce (torn false false) ()).effects ()=1 := by decide +kernel

-- Independent replicas can spend the same logical key.
theorem split :
    let x := initial Unit
    let y := applyOnce x ()
    y.effects () + y.effects ()=2 ∧ (applyOnce y ()).effects ()=1 := by decide +kernel

-- Forgetting is safe behind a monotone fence, not on an elapsed
-- timeout alone. The old physical effect is not erased by the fence.
def retired : State Unit := ⟨fun _ => 1,fun _ => false,fun _ => true⟩
theorem retire :
    transfer (torn true true) retired ∧
    (applyOnce retired ()).effects ()=1 ∧
    ¬transfer retired (torn true false) := by
  exact ⟨⟨fun _ => rfl,fun _ _ => rfl,fun _ v => Bool.noConfusion v⟩,
     rfl,fun h => Bool.noConfusion (h.2.1 () rfl)⟩

theorem afterRecovery :
    let x := torn true true
    let y := torn true false
    ¬transfer x y ∧ (applyOnce y ()).effects ()=2 := by
  exact ⟨fun h => Bool.noConfusion (h.2.2 () rfl),rfl⟩
end ReplayMemory
