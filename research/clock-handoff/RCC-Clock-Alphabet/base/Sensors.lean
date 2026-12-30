import Schedule
namespace Endo.Sensors
open Deploy Change Drift
variable {V X A Y : Type} {d : Nat}
abbrev Feedback (V Y : Type) := V → Nat → Nat → Relay.Channel Y

def reads (C : Relay.Channel Y) (j : Y → Bool) :=
  ∀ b y,C.R b y → j y=b
def instrument (Z : V → Plant X A) (E : Feedback V Y) (j : Y → Bool) (v : V) :
    Plant X A := {Z v with
      permit := fun g m => (Z v).permit g m ∧ reads (E v g m) j}

-- Challenge both hypothetical labels at every legal pre-trial state.
-- This is a stronger contract than accuracy on the realized label alone.
def measurable (E : Feedback V Y) (d : Nat) (f : Nat → V) (k : Nat → Nat) :=
  ∀ i j y, (E (f i) i (d*(k i+1))).R false y →
    ¬(E (f j) j (d*(k j+1))).R true y
theorem decode (E : Feedback V Y) (f : Nat → V) (k : Nat → Nat) :
    measurable E d f k ↔ ∃ j, ∀ i, reads (E (f i) i (d*(k i+1))) j := by
  classical
  constructor
  · intro h
    let one := fun y => ∃ n,(E (f n) n (d*(k n+1))).R true y
    refine ⟨fun y => decide (one y),?_⟩
    intro i b y a
    cases b
    · exact decide_eq_false (show ¬one y from fun ⟨n,l⟩ => h i n y a l)
    exact decide_eq_true (show one y from ⟨i,a⟩)
  rintro ⟨j,l⟩ i n y a b
  exact Bool.false_ne_true ((l i false y a).symm.trans (l n true y b))

variable (G : Graph V) (Z : V → Plant X A) (E : Feedback V Y) (c H : Nat)
structure Nested : Prop where
  permits : ∀ v g m n, m≤n → (Z v).permit g n → (Z v).permit g m
  locks : ∀ v g m n, m≤n → (Z v).latch g n → (Z v).latch g m
  obs : ∀ v g m n, m≤n → ∀ b x,((Z v).info g m).R b x → ((Z v).info g n).R b x
  effects : ∀ v g m n, m≤n → ∀ a b,((Z v).exec g m).R a b → ((Z v).exec g n).R a b
  labels : ∀ v g m n, m≤n → ∀ b y,(E v g m).R b y → (E v g n).R b y

theorem weaker (l : Nested Z E) (j : Y → Bool) (r : X → A) (v) :
    down (duty (instrument Z E j v) r c H) := by
  rintro g m n h ⟨⟨a,e⟩,b,k,s⟩
  exact ⟨⟨l.permits v g m n h a,fun u y i => e u y (l.labels v g m n h u y i)⟩,
    l.locks v g m n h b,Nat.le_trans (Nat.mul_le_mul_left c h) k,
    fun u x i y q => s u x (l.obs v g m n h u x i) y (l.effects v g m n h (r x) y q)⟩

def certified (T : Nat → Nat) (d : Nat) :=
  ∃ j r u p,winsAll G (instrument Z E j) r c H d u p ∧ due G T d u p
def jointInterface (T : Nat → Nat) (d : Nat) :=
  ∃ f k,route G f ∧ compatible Z d f k ∧ measurable E d f k ∧
    ∀ g,blocked G d (f g) (k g) ∧ g+1+d*(k g+1)≤T g ∧
     (Z (f g)).permit g (d*(k g+1)) ∧ (Z (f g)).latch g (d*(k g+1)) ∧ c*(d*(k g+1))≤H

theorem integrated (T) (pos : 0<d) (l : Nested Z E) :
    certified G Z E c H T d ↔ jointInterface G Z E c H T d := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨f,k,a,b,w⟩ := (controller G _ c H T pos (weaker Z E c H l j)).mp h
    refine ⟨f,k,a,b,(decode E f k).mpr ⟨j,fun i => (w i).2.2.1.2⟩,?_⟩
    intro g
    obtain ⟨x,y,⟨u,_⟩,z⟩ := w g
    exact ⟨x,y,u,z⟩
  rintro ⟨f,k,a,b,s,w⟩
  obtain ⟨j,h⟩ := (decode E f k).mp s
  refine ⟨j,(controller G _ c H T pos (weaker Z E c H l j)).mpr ⟨f,k,a,b,?_⟩⟩
  intro g
  obtain ⟨x,y,u,z⟩ := w g
  exact ⟨x,y,⟨u,h g⟩,z⟩

-- A real stream of decoded reports drives both actions and upgrades.
variable (u : Plan G) (p : Policy d) (x : World d) (j : Y → Bool) (y : Nat → Y)
def actual : Nat → List Bool
  | 0 => []
  | i+1 => j (y i) :: actual i

def feasible := ∀ i, let h := actual j y i
  switches x (i+1)≤limit G u h ∧
  (E (u.atLog h) (h.count true) (h.count false)).R (decide (p h=x i)) (y i)

theorem extend (T : Nat)
    (h : ∀ i,i<T → switches x (i+1)≤limit G u (log p x i)) :
    valid G u p (freeze x T) ∧ ∀ i,i≤T → log p (freeze x T) i=log p x i := by
  let z := freeze x T
  have eq (i) (v : i<T) : z i=x i := by
    unfold z freeze;rw [Nat.min_eq_left (by omega)]
  have hist (i) (v : i≤T) : log p z i=log p x i :=
    prefixOnly p i (fun n k => eq n (by omega))
  refine ⟨?_,hist⟩
  intro n
  change switches z (n+1)≤limit G u (log p z n)
  induction n with
  | zero => simp [switches]
  | succ n ih =>
    by_cases b : n+1<T
    · rw [sameSwitch z (y:=x) _ (fun i k => eq i (by omega)),hist _ (by omega)]
      exact h _ b
    have same : z n=z (n+1) := by
      unfold z freeze
      rw [Nat.min_eq_right (by omega : T-1≤n),Nat.min_eq_right (by omega : T-1≤n+1)]
    rw [switches,Nat.add_sub_cancel,if_pos same,Nat.add_zero,log]
    exact Nat.le_trans ih (increasing G u _ _)

-- No prior ideal-world validity assumption. A shortest disagreement
-- would already violate the certificate on an extendible earlier prefix.
theorem replay {r : X → A} (win : winsAll G (instrument Z E j) r c H d u p)
    (obs : feasible G E u p x j y) :
    valid G u p x ∧ ∀ i,actual j y i=log p x i := by
  have v := ((fixed _ _ p r c H (existsPath G u p)).mp win).2
  have all (n : Nat) : actual j y n=log p x n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => rfl
      | succ n =>
        have a := ih n (Nat.lt_succ_self _)
        obtain ⟨ok,l⟩ := extend G u p x n (by
          intro i k;rw [←ih i (by omega)];exact (obs i).1)
        have spec : reads (E (u.atLog (log p (freeze x n) n))
          ((log p (freeze x n) n).count true) ((log p (freeze x n) n).count false)) j :=
            (v _ ok n).1.2
        rw [l _ (Nat.le_refl _),←a] at spec
        rw [actual,log,←a,spec _ _ (obs n).2]
  exact ⟨fun t => by rw [←all t];exact (obs t).1,all⟩

theorem realize {r : X → A} (win : winsAll G (instrument Z E j) r c H d u p)
    (ok : valid G u p x) : ∃ stream,feasible G E u p x j stream := by
  have v := ((fixed _ _ p r c H (existsPath G u p)).mp win).2 x ok
  let reports := fun n => (E (u.atLog (log p x n)) (wins p x n) (misses p x n)).live
    (decide (p (log p x n)=x n))
  let stream := fun n => (reports n).choose
  have eq (n) : actual j stream n=log p x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a : j (stream n)=decide (p (log p x n)=x n) := (v n).1.2 _ _ (reports n).choose_spec
      rw [actual,log,ih,a]
  refine ⟨stream,?_⟩
  intro n
  rw [eq]
  exact ⟨ok n,(reports n).choose_spec⟩
end Endo.Sensors
