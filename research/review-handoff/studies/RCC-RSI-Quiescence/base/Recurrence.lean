import Interlock
namespace Drift
variable {d : Nat} (p : Policy d) (F : Nat → Nat)
def fails (x : World d) (t : Nat) := p (log p x t) ≠ x t
def oftenFails (x : World d) := ∀ n,∃ t,n≤t ∧ fails p x t
def unbounded := ∀ k,∃ t,k<F t

def other (a : Mode d) : Mode d :=
  if a.val=0 then ⟨d,by omega⟩ else ⟨0,by omega⟩
theorem differs (a : Mode d) (pos : 0<d) : a≠other a := by
  intro v
  have u := congrArg Fin.val v
  unfold other at u
  split at u <;> dsimp only at u <;> omega

/- An online counterstrategy: on a selected tick the opposite action is
   fixed using only the known deterministic policy and earlier feedback. -/
def zeroMode (d : Nat) : Mode d := ⟨0,by omega⟩
def next (trigger : Nat → Prop) [DecidablePred trigger] (n : Nat)
    (s : Mode d × List Bool) :=
  if trigger n then other (p s.2) else s.1
def engine (trigger : Nat → Prop) [DecidablePred trigger] : Nat → Mode d × List Bool
  | 0 => (zeroMode d,[])
  | t+1 =>
    let s := engine trigger t
    let z := next p trigger t s
    (z,decide (p s.2=z)::s.2)
def stream (trigger : Nat → Prop) [DecidablePred trigger] (n : Nat) :=
    next p trigger n (engine p trigger n)

variable (a : Nat → Prop) [DecidablePred a]
theorem replay (n) : log p (stream p a) n = (engine p a n).2 := by
  induction n with
  | zero => rfl
  | succ i ih => rw [log,ih];rfl
theorem triggers (pos : 0<d) (n) (e : a n) : fails p (stream p a) n := by
  unfold fails
  rw [replay]
  change p (engine p a n).2 ≠ next p a n (engine p a n)
  rw [next,if_pos e]
  exact differs _ pos
theorem stay {n} (z : ¬a (n+1)) : stream p a n=stream p a (n+1) := by
  change stream p a n=next p a (n+1) _
  rw [next,if_neg z];rfl

theorem late (pos : 0<d) (t : Nat) :
    ∃ x, Allowed (fun _ => 1) x ∧ fails p x t := by
  let y := stream p (fun i => i=t)
  refine ⟨y,?_,triggers p (fun i => i=t) pos t rfl⟩
  have upper (i) : switches y i≤ if t<i then 1 else 0 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [switches]
      by_cases matchT : i=t
      · split <;> split <;> split at ih <;> omega
      have eq : y (i-1)=y i := by
        cases i with
        | zero => rfl
        | succ j => exact stay p (fun i => i=t) matchT
      rw [if_pos eq]
      split <;> split at ih <;> omega
  intro i
  change switches y i≤1
  have := upper i
  split at this <;> omega

theorem growthStream (f : Rising F) :
    Allowed F (stream p (fun n => F n<F (n+1))) := by
  let y := stream p (fun n => F n<F (n+1))
  intro i
  change switches y i ≤ F i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [switches]
    have le := f i (i+1) (by omega)
    by_cases inc : F i<F (i+1)
    · split <;> omega
    have eq : y (i-1)=y i := by
      cases i with
      | zero => rfl
      | succ j => exact stay p _ inc
    rw [if_pos eq];omega

theorem rises (f : Rising F) (u : unbounded F) (n) : ∃ i,n≤i ∧ F i<F (i+1) := by
  apply Classical.byContradiction
  intro no
  have bound (t) : F t ≤ F n := by
    induction t with
    | zero => exact f 0 n (Nat.zero_le _)
    | succ i ih =>
      by_cases k : n≤i
      · have le : F (i+1)≤F i := Nat.le_of_not_lt (fun v => no ⟨i,k,v⟩)
        exact Nat.le_trans le ih
      exact f (i+1) n (by omega)
  obtain ⟨t,g⟩ := u (F n)
  exact Nat.not_lt_of_le (bound t) g

theorem settle (x : World d) (N : Nat) (bound : ∀ t, misses p x t≤N) : ¬oftenFails p x := by
  obtain ⟨u,⟨i,v⟩,m⟩ := Human.largest (fun k => ∃ t,misses p x t=k)
    ⟨0,rfl⟩ N (by rintro _ ⟨t,rfl⟩;exact bound t)
  intro bad
  obtain ⟨t,l,h⟩ := bad i
  have j : misses p x i≤misses p x t := by
    clear h
    induction l with
    | refl => exact Nat.le_refl _
    | @step k z ih =>
      change misses p x i ≤ misses p x (k+1)
      have := outcome p x k;omega
  have step : misses p x (t+1)=misses p x t+1 := by
    unfold fails at h
    simp [misses,log,h]
  have y := m _ ⟨t+1,rfl⟩
  omega

theorem recurring (pos : 0<d) (f : Rising F) :
    (∀ π : Policy d, ∃ x,Allowed F x ∧ oftenFails π x) ↔ unbounded F := by
  constructor
  · intro h b
    apply Classical.byContradiction
    intro cap
    obtain ⟨x,v,w⟩ := h (track d)
    have ub (t) : F t≤b := Nat.le_of_not_lt (fun k => cap ⟨t,k⟩)
    exact settle _ x (d*(b+1)) (fun t => Nat.le_trans (upper x F v t)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ub t) 1))) w
  · intro u π
    refine ⟨_,growthStream π F f,?_⟩
    intro n
    obtain ⟨t,l,k⟩ := rises F f u n
    exact ⟨t,l,triggers π (fun j => F j<F (j+1)) pos t k⟩

theorem separation (pos : 0<d) :
    (∀ π : Policy d, ∀ t, ∃ x,Allowed (fun _ => 1) x ∧ fails π x t) ∧
    (∀ x,Allowed (fun _ => 1) x → ¬oftenFails (track d) x) :=
  ⟨fun π => late π pos,fun x h => settle _ x _ (upper x (fun _ => 1) h)⟩

theorem notAll (d : Nat) : ∃ x : World d, Allowed F x ∧ ∀ t,¬fails (track d) x t := by
  let x : World d := fun _ => zeroMode d
  have l (i) : log (track d) x i=List.replicate i true := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [log,ih,List.replicate_succ]
      have eq : track d (List.replicate i true)=x i := by
        apply Fin.ext
        simp [track,List.count_replicate,x,zeroMode]
      simp [eq]
  refine ⟨x,constant _ _,?_⟩
  intro t bad
  apply bad
  rw [l]
  apply Fin.ext
  simp [track,List.count_replicate,x,zeroMode]
end Drift
