import LimitLab
namespace Horizon
abbrev Stream (A : Type) := Nat → A
abbrev Language (A : Type) := Bool → Stream A → Prop
abbrev Reader (A : Type) := (n : Nat) → (Fin n → A) → Option Bool
variable {A : Type}

def view (x : Stream A) (n : Nat) : Fin n → A := fun k => x k.val
def possible (L : Language A) (b : Bool) (n : Nat) (p : Fin n → A) :=
  ∃ y, L b y ∧ view y n=p
def limit (L : Language A) (b : Bool) (x : Stream A) :=
  ∀ n, possible L b n (view x n)
def closed (L : Language A) := ∀ b x, limit L b x → L b x
def offline (L : Language A) := ∃ f : Stream A → Bool, ∀ b x, L b x → f x=b
def sound (L : Language A) (f : Reader A) :=
  ∀ b x, L b x → ∀ n a, f n (view x n)=some a → a=b
def online (L : Language A) :=
  ∃ f, sound L f ∧ ∀ b x, L b x → ∃ n, f n (view x n)=some b
def byN (L : Language A) (n : Nat) :=
  ∃ f, sound L f ∧ ∀ b x, L b x → f n (view x n)=some b
def bounded (L : Language A) := ∃ n, byN L n

theorem restrict {x y : Stream A} {m n : Nat} (le : m≤n)
    (e : view x n=view y n) : view x m=view y m := by
  funext k
  exact congrFun e ⟨k.val,Nat.lt_of_lt_of_le k.isLt le⟩

theorem actual {L : Language A} {b x} (h : L b x) : limit L b x :=
  fun _ => ⟨x,h,rfl⟩

theorem full (L : Language A) : offline L ↔ ¬∃ x, L true x ∧ L false x := by
  classical
  constructor
  · rintro ⟨f,h⟩ ⟨x,a,b⟩
    exact Bool.noConfusion ((h _ _ a).symm.trans (h _ _ b))
  intro no
  refine ⟨fun x => decide (L true x),?_⟩
  intro b x h
  cases b
  · exact decide_eq_false (fun p => no ⟨x,p,h⟩)
  exact decide_eq_true h

-- A single mathematical reader fires at the earliest unambiguous
-- prefix of every legal stream. No decidability of L is assumed.
theorem optimal (L : Language A) :
    ∃ f, sound L f ∧ ∀ b x, L b x → ∀ n,
      (f n (view x n)=some b ↔ ¬possible L (!b) n (view x n)) := by
  classical
  let f : Reader A := fun n p =>
    if possible L true n p then
      if possible L false n p then none else some true
    else if possible L false n p then some false else none
  have precise (b : Bool) (x : Stream A) (h : L b x) (n : Nat) :
      f n (view x n) = (if possible L (!b) n (view x n) then none else some b) := by
    have a := actual h n
    cases b <;> simp [f,a]
  refine ⟨f,?_,?_⟩
  · intro b x h n a e
    rw [precise b x h n] at e
    split at e
    · contradiction
    exact (Option.some.inj e).symm
  intro b x h n
  rw [precise b x h n]
  split <;> simp_all

theorem excluded {L : Language A} {f : Reader A} (s : sound L f)
    (x : Stream A) (b : Bool) (n : Nat) (h : f n (view x n)=some b) :
    ¬possible L (!b) n (view x n) := by
  rintro ⟨y,k,t⟩
  rw [←t] at h
  have bad := s _ _ k n _ h
  cases b <;> contradiction

theorem each (L : Language A) :
    online L ↔ ∀ b x, L b x → ¬limit L (!b) x := by
  constructor
  · rintro ⟨f,s,t⟩ b x h l
    obtain ⟨n,e⟩ := t _ _ h
    exact excluded s x b n e (l n)
  intro none
  obtain ⟨f,s,t⟩ := optimal L
  refine ⟨f,s,?_⟩
  intro b x h
  obtain ⟨n,y⟩ := Classical.not_forall.mp (none b x h)
  exact ⟨n,(t b x h n).mpr y⟩

def overlap (L : Language A) (n : Nat) :=
  ∃ x y, L true x ∧ L false y ∧ view x n=view y n

theorem common (L : Language A) (n : Nat) :
    byN L n ↔ ¬overlap L n := by
  constructor
  · rintro ⟨f,_,h⟩ ⟨x,y,p,q,e⟩
    have a := h _ _ p
    rw [e,h _ _ q] at a
    contradiction
  intro none
  obtain ⟨f,s,t⟩ := optimal L
  refine ⟨f,s,?_⟩
  intro b x h
  apply (t b x h n).mpr
  rintro ⟨y,k,r⟩
  cases b
  · exact none ⟨y,x,k,h,r⟩
  exact none ⟨x,y,h,k,r.symm⟩

theorem early (L : Language A) (n : Nat) :
    byN L n ↔ ∃ f, sound L f ∧ ∀ b x, L b x →
      ∃ m, m≤n ∧ f m (view x m)=some b := by
  constructor
  · rintro ⟨f,h,g⟩;exact ⟨f,h,fun _ _ a => ⟨n,Nat.le_refl _,g _ _ a⟩⟩
  rintro ⟨f,s,t⟩
  apply (common L n).mpr
  rintro ⟨x,y,a,b,eq⟩
  obtain ⟨m,l,h⟩ := t _ _ a
  rw [restrict l eq] at h
  exact Bool.noConfusion (s _ _ b _ _ h)

theorem boundedOnline {L : Language A} (h : bounded L) : online L := by
  obtain ⟨n,f,a,b⟩ := h
  exact ⟨f,a,fun _ _ g => ⟨n,b _ _ g⟩⟩

theorem onlineOffline {L : Language A} (h : online L) : offline L := by
  apply (full L).mpr
  rintro ⟨_,a,b⟩
  exact (each L).mp h _ _ a (actual b)

theorem closedOnline {L : Language A} (h : closed L) : online L ↔ offline L := by
  refine ⟨onlineOffline,?_⟩
  rintro ⟨f,t⟩
  apply (each L).mpr
  intro b x a g
  have z := (t _ _ a).symm.trans (t _ _ (h _ _ g))
  cases b <;> contradiction
end Horizon
