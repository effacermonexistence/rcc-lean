import Mind
namespace Nine.ISEI
variable {A : Type}
def repeats (x : Nat → A) (p : Nat) := ∀ i, x (i+p)=x i
def prefixEq (x y : Nat → A) (n : Nat) := ∀ i, i<n → x i=y i

theorem block {p : Nat} {x y : Nat → A} (per : repeats x p) (other : repeats y p)
    (pos : 0<p) (same : prefixEq x y p) : x=y := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · exact same i h
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_comm] at e
    rw [e,per,other]
    exact ih j (by omega)

def repeatBlock (x : Nat → A) (p : Nat) := fun i => x (i%p)
theorem periodic (x : Nat → A) (p : Nat) : repeats (repeatBlock x p) p := by
  intro i
  simp [repeatBlock]

theorem fill {p n : Nat} {x : Nat → A} (hp : 0<p)
    (matchPrev : ∀ i, i+p<n → x (i+p)=x i) :
    prefixEq x (repeatBlock x p) n := by
  intro i
  unfold repeatBlock
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases small : i<p
    · rw [Nat.mod_eq_of_lt small]
    have m := Nat.le_of_not_gt small
    have e := matchPrev (i-p) (by omega)
    rw [Nat.sub_add_cancel m] at e
    rw [e,Nat.mod_eq_sub_mod m]
    exact ih (i-p) (by omega) (by omega)

-- Fine-Wilf comparison for two infinite periodic readouts. This is
-- the classical theorem, not a new author-priority claim.
def span (p q : Nat) := p+q-Nat.gcd p q

theorem shrink {p q : Nat} {x y : Nat → A} (hp : 0<p) (lt : p<q)
    (px : repeats x p) (qy : repeats y q) (e : prefixEq x y (span p q))
    (smaller : ∀ z : Nat → A, repeats z (q-p) → prefixEq x z (span p (q-p)) → x=z) :
    x=y := by
  let z := repeatBlock x (q-p)
  have hz : repeats z (q-p) := periodic x (q-p)
  have left : Nat.gcd p q≤p := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
  have mid : x=z := by
    apply smaller _ hz
    apply fill (by omega)
    intro i h
    unfold span at h
    rw [Nat.gcd_sub_self_right (by omega : p≤q)] at h
    have a := e (i+q) (by unfold span;omega)
    have b := e i (by unfold span;omega)
    rw [qy,←b] at a
    rw [←px (i+(q-p)),show i+(q-p)+p=i+q by omega]
    exact a
  have xx : repeats x (q-p) := mid.symm ▸ hz
  have extra : repeats x q := by
    intro i
    rw [show i+q=i+(q-p)+p by omega,px,xx]
  exact block extra qy (by omega) (fun i h => e i (by unfold span;omega))

theorem fineWilf {p q : Nat} {x y : Nat → A} (hp : 0<p) (hq : 0<q)
    (px : repeats x p) (qy : repeats y q) (e : prefixEq x y (span p q)) : x=y := by
  suffices ∀ n, ∀ i j, i+j=n → 0<i → 0<j → ∀ u v : Nat → A, repeats u i →
      repeats v j → prefixEq u v (span i j) → u=v from this _ _ _ rfl hp hq x y px qy e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j eq ip jp u v pu pv same
    rcases Nat.lt_trichotomy i j with lt|a|gt
    · exact shrink ip lt pu pv same (fun z => ih (i+(j-i)) (by omega) _ _ rfl ip (by omega) u z pu)
    · subst j
      rw [show span i i=i by simp [span]] at same
      exact block pu pv ip same
    have swapped : prefixEq v u (span j i) := by
      rw [show span j i=span i j by unfold span;rw [Nat.gcd_comm,Nat.add_comm]]
      exact fun i l => (same i l).symm
    exact (shrink jp gt pv pu swapped
      (fun z => ih (j+(i-j)) (by omega) _ _ rfl jp (by omega) v z pv)).symm

-- An observed segment is a sufficient cue iff it separates the
-- admitted futures, not by virtue of being called an anchor.
def cue (x : Nat → A) (n : Nat) := fun i : Fin n => x i.val
theorem reconstruct {S : Type} (period : S → Nat) (signal : S → Nat → A)
    (ok : ∀ s, 0<period s ∧ repeats (signal s) (period s))
    (n : Nat) (cover : ∀ s t, span (period s) (period t)≤n)
    (s t : S) (eq : cue (signal s) n=cue (signal t) n) : signal s=signal t := by
  apply fineWilf (ok s).1 (ok t).1 (ok s).2 (ok t).2
  intro i h
  exact congrFun eq ⟨i,Nat.lt_of_lt_of_le h (cover s t)⟩

def rhythm (p n : Nat) := decide (n%p=1)
theorem repeatRhythm (p : Nat) : repeats (rhythm p) p := by
  intro i; simp [rhythm]

theorem short :
    span 2 3=4 ∧ prefixEq (rhythm 2) (rhythm 3) 3 ∧ rhythm 2 3≠rhythm 3 3 := by
  refine ⟨by decide,?_,by decide⟩
  intro n h
  have : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide

-- Idle rhythm cannot see a latent response to a new input.
open AtlasMind.ISEI
def step (s : Bool × Bool) (ask : Bool) := (s.1,if ask then s.1 else !s.2)
theorem sameIdle (x : Bool) (n : Nat) :
    (replay step (x,false) (List.replicate n false)).2 =
    (replay step (false,false) (List.replicate n false)).2 := by
  suffices ∀ a, (replay step (x,a) (List.replicate n false)).2 =
      (replay step (false,a) (List.replicate n false)).2 from this false
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro a
    rw [List.replicate_succ]
    exact ih (!a)

theorem challenge :
    visible (replay step (true,false) [true]) ≠ visible (replay step (false,false) [true]) := by
  decide
end Nine.ISEI
