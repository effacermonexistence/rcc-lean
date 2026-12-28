import RCCRounds

/-!
# Static retention does not preserve the cost of finding evidence

There are n routes. Route i has a gain state with source some i and a
hazard state with source none. Only probes of the form "is it some j?"
are available to the active policy, each at cost one. All answers are
observed before further probes. There is no "is it nonempty?" probe.

For each *fixed* disclosure, every compression preserves the potential
repair set. Yet a single adaptive policy serving all cases with a worst-case
budget q and k retained symbols exists exactly when n ≤ k*q (n,q positive).
-/
namespace RCC.Active
open RCC.REVAS RCC.Future
variable {n : Nat}

def source (s : Fin n × Bool) : Option (Fin n) :=
  if s.2 then some s.1 else none

def trial (n : Nat) : Trial (Fin n × Bool) Bool where
  base := fun _ => false
  candidate := fun _ => true
  valid := fun s y => y = s.2

/-- This includes each of the equality probes separately and, in fact,
every fixed readout of the allowed source, not just the endpoints. -/
theorem allPassive {C D : Type} (code : Fin n → C) (f : Option (Fin n) → D) :
    Retains (trial n) Prod.fst code source f := by
  refine covered_suffices _ _ _ _ ?_ f
  intro s h _ risk _
  have hz : false = h.2 := risk.1
  refine ⟨(s.1, false), ⟨rfl, by change true ≠ false; decide⟩, rfl, Or.inr ?_⟩
  simp [source, ← hz]

inductive Tree (n : Nat) where
  | stop (choice : Bool)
  | probe (i : Fin n) (yes no : Tree n)
open Tree

def run (signal : Option (Fin n)) : Tree n → Bool
  | .stop b => b
  | .probe i yes no => if signal = some i then run signal yes else run signal no

def depth : Tree n → Nat
  | .stop _ => 0
  | .probe _ yes no => Nat.succ (max (depth yes) (depth no))

def negatives : Tree n → List (Fin n)
  | .stop _ => []
  | .probe i _ no => i :: negatives no

private theorem shortPath (p : Tree n) : (negatives p).length ≤ depth p := by
  induction p with
  | stop _ => exact Nat.le_refl _
  | probe i yes no _ ih =>
    exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_right _ _))

private theorem unasked (i : Fin n) (p : Tree n) (absent : i ∉ negatives p) :
    run (some i) p = run none p := by
  induction p with
  | stop _ => rfl
  | probe j yes no _ ih =>
    have ne : i ≠ j := fun e => absent (List.mem_cons.mpr (Or.inl e))
    have miss : i ∉ negatives no := fun h => absent (List.mem_cons.mpr (Or.inr h))
    simp [run, ne, ih miss]

/-- In this trial exactly one of the outputs is right. So getting every
gain with no regression is exactly answering the second bit on every row. -/
def Works (n k q : Nat) : Prop :=
  ∃ (code : Fin n → Fin k) (plan : Fin k → Tree n),
    (∀ j, depth (plan j) ≤ q) ∧
    ∀ i b, run (source (i,b)) (plan (code i)) = b

theorem capacityNecessary (n k q : Nat) (ok : Works n k q) : n ≤ k*q := by
  obtain ⟨code, plan, bound, correct⟩ := ok
  let path := fun i => negatives (plan (code i))
  have found : ∀ i, ∃ j, ∃ hj : j < (path i).length, (path i)[j] = i := by
    intro i
    apply List.getElem_of_mem
    by_cases h : i ∈ path i
    · exact h
    · have bad : true = false :=
        (correct i true).symm.trans ((unasked i _ h).trans (correct i false))
      contradiction
  let pos := fun i => Classical.choose (found i)
  have indexed (i) : ∃ h : pos i < (path i).length, (path i)[pos i] = i :=
    Classical.choose_spec (found i)
  have short (i) : pos i < q := by
    obtain ⟨h, _⟩ := indexed i
    exact Nat.lt_of_lt_of_le h (Nat.le_trans (shortPath _) (bound _))
  let slot : Fin n → Fin (k*q) := fun i =>
    ⟨(code i).val*q + pos i, by
      have lim := Nat.mul_le_mul_right q (code i).isLt
      rw [Nat.succ_mul] at lim
      have lt := short i
      omega⟩
  apply RCC.Battery.injectionSize (k*q) n slot
  intro i j same
  have h := congrArg Fin.val same
  change (code i).val*q + pos i = (code j).val*q + pos j at h
  have hi := short i
  have hj := short j
  have equal : code i = code j := by
    apply Fin.ext
    by_cases a : (code i).val < (code j).val
    · have le := Nat.mul_le_mul_right q a
      rw [Nat.succ_mul] at le
      omega
    · by_cases b : (code j).val < (code i).val
      · have le := Nat.mul_le_mul_right q b
        rw [Nat.succ_mul] at le
        omega
      · omega
  rw [equal] at h
  have eqpos : pos i = pos j := Nat.add_left_cancel h
  have eqpath : path i = path j := congrArg (fun z => negatives (plan z)) equal
  obtain ⟨li, ei⟩ := indexed i
  obtain ⟨lj, ej⟩ := indexed j
  have left : (path i)[pos i]? = some i := by rw [List.getElem?_eq_getElem li, ei]
  have right : (path j)[pos j]? = some j := by rw [List.getElem?_eq_getElem lj, ej]
  rw [eqpath, eqpos] at left
  exact Option.some.inj (left.symm.trans right)

def scan : List (Fin n) → Tree n
  | [] => stop false
  | i :: rest => probe i (stop true) (scan rest)

private theorem scanDepth (xs : List (Fin n)) : depth (scan xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [scan, depth, ih]

private theorem scanMiss (xs : List (Fin n)) : run none (scan xs) = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [scan, run, ih]

private theorem scanHit (xs : List (Fin n)) (i : Fin n) (h : i ∈ xs) :
    run (some i) (scan xs) = true := by
  induction xs with
  | nil => contradiction
  | cons j tail ih =>
    by_cases e : i = j
    · simp [scan, run, e]
    · have m := (List.mem_cons.mp h).resolve_left e
      simp [scan, run, e, ih m]

theorem capacitySufficient (n k q : Nat) (hn : 0 < n) (hq : 0 < q) (cap : n ≤ k*q) :
    Works n k q := by
  let code : Fin n → Fin k := fun i =>
    ⟨i.val / q, (Nat.div_lt_iff_lt_mul hq).mpr (Nat.lt_of_lt_of_le i.isLt cap)⟩
  let entry : Fin k → Fin q → Fin n := fun j u =>
    if h : q * j.val + u.val < n then ⟨q * j.val + u.val, h⟩ else ⟨0, hn⟩
  let plan := fun j => scan (List.ofFn (entry j))
  refine ⟨code, plan, ?_, ?_⟩
  · intro j
    simp [plan, scanDepth]
  · intro i b
    cases b with
    | false => exact scanMiss _
    | true =>
      apply scanHit
      apply List.mem_ofFn.mpr
      refine ⟨⟨i.val % q, Nat.mod_lt _ hq⟩, ?_⟩
      apply Fin.ext
      dsimp [entry, code]
      have eq := Nat.div_add_mod i.val q
      have lt : q * (i.val / q) + i.val % q < n := eq.symm ▸ i.isLt
      rw [dif_pos lt]
      exact eq

theorem exactCapacity (n k q : Nat) (hn : 0 < n) (hq : 0 < q) :
    Works n k q ↔ n ≤ k*q :=
  ⟨capacityNecessary n k q, capacitySufficient n k q hn hq⟩

/-- Keeping n symbols permits a single probe. Keeping one symbol requires n. -/
theorem activeGap (n : Nat) (hn : 0 < n) :
    Works n n 1 ∧ Works n 1 n ∧ (∀ q, Works n 1 q → n ≤ q) := by
  refine ⟨(exactCapacity n n 1 hn (by decide)).mpr (by simp),
    (exactCapacity n 1 n hn hn).mpr (by simp), ?_⟩
  intro q ok
  simpa using capacityNecessary n 1 q ok

end RCC.Active

#print axioms RCC.Active.allPassive
#print axioms RCC.Active.capacityNecessary
#print axioms RCC.Active.capacitySufficient
#print axioms RCC.Active.exactCapacity
#print axioms RCC.Active.activeGap
