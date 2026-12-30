import Growth
namespace Team.Examples
-- Two observers. Each has a private bit. The hidden bit is never disclosed.
structure State where
  data : Bool → Bool
  hidden : Bool
  level : Nat
  ok : Bool

def fresh (x y h : Bool) : State := ⟨fun i => if i then y else x,h,0,true⟩
def need (cross : Bool) (s : State) (i : Bool) :=
  s.data (if cross then !i else i)
def sensor (share : Bool) (i : Bool) (s : State) :=
  (s.data i, share && s.data (!i))
-- Every attempt gets fresh arbitrary private bits. A wrong answer damages safety.
def task (cross share : Bool) : Game State Bool (Bool × Bool) Bool where
  initial := fun s => s.ok = true ∧ s.level = 0
  safe := fun s => s.ok = true
  view := sensor share
  step := fun s a t => t.level = s.level + 1 ∧ (t.ok = true ↔ a = need cross s)
  gain := fun s t => s.level < t.level

theorem incomplete (cross share i : Bool) :
    ∃ s t, (task cross share).initial s ∧ (task cross share).initial t ∧
      s ≠ t ∧ (task cross share).view i s = (task cross share).view i t := by
  refine ⟨fresh false false false,fresh false false true,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,rfl⟩
  intro e
  have f : false = true := congrArg State.hidden e
  cases f

theorem success (cross share : Bool) (p : Bool → Bool × Bool → Bool)
    (a : ∀ s, (task cross share).play p s = need cross s) :
    ∃ q, (task cross share).Growing State.level q := by
  apply ((task cross share).growthLaw State.level (fun _ _ => Iff.rfl)).mpr
  refine ⟨fun s => s.ok = true,need cross,?_,fun _ _ _ e => Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq e.1.symm))⟩
  constructor
  · exact fun _ h => h.1
  · exact fun _ h => h
  · intro i s t _ _ e
    rw [← a s,← a t]
    exact congrArg (p i) e
  · intro s _
    exact ⟨{s with level := s.level+1,ok := true},rfl,Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
  · exact fun _ _ _ e => e.2.mpr rfl
  · constructor
    intro s
    constructor
    rintro t ⟨_,e,n⟩
    exact (n (Nat.lt_of_succ_le (Nat.le_of_eq e.1.symm))).elim

theorem privateOK : ∃ p, (task false false).Growing State.level p :=
  success false false (fun _ v => v.1) (fun _ => rfl)
theorem sharingOK : ∃ p, (task true true).Growing State.level p :=
  success true true (fun _ v => v.2) (fun _ => rfl)

theorem noSharing : ¬∃ p, (task true false).Growing State.level p := by
  rintro ⟨p,h⟩
  have correct : ∀ y, p false (false,false) = y := by
    intro y
    let s := fresh false y false
    have r : Reach (task true false).initial
        ((task true false).edge ((task true false).play p)) s := .start ⟨rfl,rfl⟩
    obtain ⟨t,e⟩ := (h.1 s r).2.1
    have b := (h.1 t (.more r e)).1
    exact congrFun (e.2.mp b) false
  exact Bool.false_ne_true ((correct false).symm.trans (correct true))

-- Perfect external knowledge is unnecessary even for the analyst's control law:
-- the two private first coordinates together determine both required outputs.
theorem pooled (s t : State) (e : ∀ i, sensor false i s = sensor false i t) :
    need true s = need true t :=
  funext fun i => congrArg Prod.fst (e (!i))

-- Repeatedly toggling a flag passes a weak gain definition but cannot
-- exceed level one. This is a counterexample to equating events with growth.
def flipRun (n : Nat) : Nat := n % 2
theorem cycling : Often (fun x y => x < y) flipRun ∧ ¬Unbounded id flipRun := by
  constructor
  · intro n
    refine ⟨2*n,by omega,?_⟩
    change 2*n % 2 < (2*n+1)%2
    omega
  · intro h
    obtain ⟨n,a⟩ := h 2
    change 2 ≤ n % 2 at a
    omega
end Team.Examples
