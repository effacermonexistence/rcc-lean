import Restart
namespace Meter
open ReadCut SampleClock

/- A raw reading is the reported bit's level (0 or gain) plus nuisance
   in [0,span]. Erasures stay visible. Nuisance may be adversarial,
   change between reads, or coincide exactly with the sought effect. -/
abbrev Raw := List (Option Nat)
def level (gain : Nat) (v : Bool) := if v then gain else 0
def clean (gain : Nat) (v : Option Bool) : Option Nat := v.map (level gain)
def sense (span : Nat) (n : Option Nat) := n.map (fun y => decide (span < y))
inductive Output (gain span : Nat) : Word → Raw → Prop where
  | start : Output gain span [] []
  | miss {w raw} : Output gain span w raw → Output gain span (none::w) (none::raw)
  | showBit {w raw} (v : Bool) (k : Nat) : k≤span → Output gain span w raw →
      Output gain span (some v::w) (some (level gain v + k)::raw)

def reads (c : Budget) (n gain span : Nat) (v : Bool) (raw : Raw) :=
  ∃ w, timed c n v w ∧ Output gain span w raw

def meets (c : Budget) (limit δ gain span : Nat) (f : Raw → Option Bool) :=
  ∀ v raw, reads c limit gain span v raw →
    (∃ u : Raw, u <+: raw ∧ f u=some (!v) ∧ (v=false → u.length+δ≤limit)) ∧
    ∀ u : Raw, u <+: raw → ∀ r, f u=some r → r=(!v)

theorem embed (gain span : Nat) (w : Word) : Output gain span w (w.map (clean gain)) := by
  induction w with
  | nil => exact .start
  | cons x xs h =>
    cases x with
    | none => exact .miss h
    | some v => exact .showBit v 0 (Nat.zero_le _) h

theorem readback {gain span : Nat} {w : Word} {s : Raw}
    (high : span<gain) (h : Output gain span w s) : s.map (sense span)=w := by
  induction h with
  | start => rfl
  | miss _ ih => simp [ih,sense]
  | showBit v k le _ ih =>
    cases v
    · simp [sense,level,ih,Nat.not_lt_of_ge le]
    have t : span<gain+k := by omega
    simp [sense,level,ih,t]

theorem liftPrefix {A B : Type} (f : A → B) (l : List A) (u : List B)
    (h : u <+: l.map f) : ∃ x : List A, x <+: l ∧ x.map f=u ∧ x.length=u.length := by
  have b := h.length_le
  rw [List.length_map] at b
  exact ⟨l.take u.length,List.take_prefix ..,
    (List.map_take).trans (List.prefix_iff_eq_take.mp h).symm,by rw [List.length_take];omega⟩

theorem timeLower (c : Budget) (limit δ gain span : Nat) (f)
    (h : meets c limit δ gain span f) : cost c + δ ≤ limit := by
  apply FinishCut.necessary c limit δ (fun w => f (w.map (clean gain)))
  intro v w ok
  obtain ⟨⟨u,k,y,t⟩,all⟩ := h v _ ⟨w,ok,embed _ _ _⟩
  obtain ⟨x,s,a,b⟩ := liftPrefix _ _ _ k
  refine ⟨⟨x,s,by dsimp only;rw [a];exact y,by rw [b];exact t⟩,?_⟩
  exact fun z p => all _ (p.map _)

theorem constantWord (c : Budget) (n : Nat) (v : Bool) :
    timed c n v (List.replicate n (some v)) := by
  refine ⟨List.length_replicate,by simp [List.count_replicate],0,0,Nat.zero_le _,Nat.zero_le _,?_⟩
  cases v <;> simp [errors,List.count_replicate]

theorem overlap (c : Budget) (n gain span : Nat) (low : gain≤span) (v : Bool) :
    reads c n gain span v (List.replicate n (some gain)) := by
  refine ⟨_,constantWord _ _ _,?_⟩
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    cases v
    · simpa only [level,Bool.false_eq_true,if_false,Nat.zero_add] using
        Output.showBit false gain low ih
    exact .showBit true 0 (Nat.zero_le _) ih

theorem amplitudeLower (c : Budget) (limit δ gain span : Nat) (f)
    (h : meets c limit δ gain span f) : span<gain := by
  apply Nat.lt_of_not_ge
  intro low
  obtain ⟨u,k,d,_⟩ := (h true _ (overlap c limit gain span low true)).1
  exact Bool.false_ne_true ((h false _ (overlap c limit gain span low false)).2 u k _ d)

def policy (c : Budget) (span : Nat) (s : Raw) :=
  atDeadline c (cost c) (s.map (sense span))

theorem constructive (c : Budget) (limit δ gain span : Nat)
    (high : span<gain) (enough : cost c+δ≤limit) :
    meets c limit δ gain span (policy c span) := by
  rintro v s ⟨w,ok,h⟩
  have eq := readback high h
  rw [←eq] at ok
  obtain ⟨⟨u,k,r,t⟩,all⟩ := FinishCut.enough c limit δ enough v _ ok
  obtain ⟨x,p,a,b⟩ := liftPrefix _ _ _ k
  refine ⟨⟨x,p,by unfold policy;rw [a];exact r,by rw [b];exact t⟩,?_⟩
  exact fun y q => all _ (q.map _)

theorem joint (c : Budget) (limit δ gain span : Nat) :
    (∃ f, meets c limit δ gain span f) ↔ span<gain ∧ cost c+δ≤limit :=
  ⟨fun ⟨f,h⟩ => ⟨amplitudeLower _ _ _ _ _ f h,timeLower _ _ _ _ _ f h⟩,
    fun g => ⟨_,constructive _ _ _ _ _ g.1 g.2⟩⟩

theorem exampleCut :
    (∃ f, meets ⟨2,1,1,1,1⟩ 9 2 3 2 f) ∧
    (¬∃ f, meets ⟨2,1,1,1,1⟩ 8 2 3 2 f) ∧
    (¬∃ f, meets ⟨2,1,1,1,1⟩ 900 2 2 2 f) := by
  simp only [joint]
  decide
end Meter
