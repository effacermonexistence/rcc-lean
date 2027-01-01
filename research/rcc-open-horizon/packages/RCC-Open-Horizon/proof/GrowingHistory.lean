import SandboxBridge
namespace GrowingHistory
open Horizon ReplayMemory

-- n paid flags arrive first. Then j blank slots, then a query that
-- persists. The query asks for the j-th flag. n,j are not out-of-band.
inductive Symbol where
  | entry (v : Bool)
  | blank
  | ask
  deriving DecidableEq, Repr

def wire (n : Nat) (h : History n) (j : Fin n) : Stream Symbol := fun k =>
  if l : k<n then .entry (h ⟨k,l⟩) else
  if k<n+j.val then .blank else .ask

def runs : Language Symbol := fun b x =>
  ∃ (n : Nat) (h : History n) (j : Fin n), x=wire n h j ∧ h j=b

theorem sizeSeen (n m : Nat) (h : History n) (g : History m)
    (i : Fin n) (j : Fin m)
    (eq : view (wire n h i) (n+i.val+1)=view (wire m g j) (n+i.val+1)) :
    n=m := by
  by_cases a : n=m
  · exact a
  have x := congrFun eq ⟨min n m,by omega⟩
  simp only [view,wire] at x
  rcases Nat.lt_or_gt_of_ne a with l|l
  · rw [dif_neg (show ¬min n m<n by omega),dif_pos (show min n m<m by omega)] at x
    split at x <;> contradiction
  rw [dif_pos (show min n m<n by omega),dif_neg (show ¬min n m<m by omega)] at x
  split at x <;> contradiction

theorem sameQuery (n : Nat) (h g : History n) (i j : Fin n)
    (eq : view (wire n h i) (n+i.val+1)=view (wire n g j) (n+i.val+1)) :
    i=j := by
  have x := congrFun eq ⟨n+min i.val j.val,by omega⟩
  simp only [view,wire,dif_neg (show ¬n+min i.val j.val<n by omega)] at x
  apply Fin.ext
  by_cases a : i.val=j.val
  · exact a
  split at x <;> split at x <;> first | contradiction | omega

theorem ends : online runs := by
  apply (each _).mpr
  rintro b _ ⟨n,h,i,rfl,rfl⟩ c
  obtain ⟨_,⟨m,g,j,rfl,wrong⟩,e⟩ := c (n+i.val+1)
  have sizes := sizeSeen n m h g i j e.symm
  subst m
  have ij := sameQuery n h g i j e.symm
  subst j
  have p := congrFun e ⟨i.val,by omega⟩
  simp [view,wire,i.isLt] at p
  rw [p] at wrong
  cases z : h i <;> simp [z] at wrong

theorem neverFixed : ¬bounded runs := by
  rintro ⟨n,q⟩
  apply (common ..).mp q
  let j : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩
  let p : History (n+1) := fun k => decide (k.val=n)
  let f : History (n+1) := fun _ => false
  refine ⟨_,_,⟨n+1,p,j,rfl,by simp [p,j]⟩,⟨n+1,f,j,rfl,rfl⟩,?_⟩
  funext k
  have small : k.val<n+1 := by omega
  have ne : k.val ≠ n := by omega
  simp [view,wire,p,f,small,ne]

-- Bounded handoff memory at the moment the header ends. Even grant
-- n and the entire future query index to the post-handoff reader.
def handed (n m : Nat) :=
  ∃ (save : History n → Nat) (answer : Nat → Fin n → Bool),
    (∀ h, save h<m) ∧ ∀ h i, answer (save h) i=h i

theorem price (n m : Nat) : handed n m ↔ 2^n ≤ m := by
  rw [←ReplayMemory.minimum]
  constructor
  · rintro ⟨f,g,l,h⟩
    refine ⟨f,fun a i => !g a i,l,?_⟩
    intro x i
    dsimp only;rw [h];cases x i <;> rfl
  rintro ⟨f,g,l,h⟩
  refine ⟨f,fun a i => !g a i,l,?_⟩
  intro x i
  have u := h x i
  cases a : x i <;> cases b : g (f x) i <;> simp_all

theorem noFiniteMemory (m : Nat) : ¬∀ n, handed n m := by
  intro h
  have hi (n : Nat) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  exact Nat.not_le_of_gt (hi m) ((price m m).mp (h m))

theorem thinObservations : ConeTree.thin runs := by
  intro n x
  refine ⟨[.entry false,.entry true,.blank,.ask],?_⟩
  intro y _ _
  cases y n with
  | entry b => cases b <;> simp
  | _ => simp
end GrowingHistory
