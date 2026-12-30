import Last
namespace Window.Report
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K W A O V Y : Type} (f : Nat → K)
  (P Q : Y → Belief V) (n : Nat)

def oldWins (M : Device K W A O) (e : V → W) :=
  ∀ y,∃ p,∀ v,P y v →
    M.Safe (eye f) p (e v.s) v.ticks v.harm ∧
    short M (eye f) (n+1) p (e v.s) v.ticks v.harm
def universal :=
  ∀ (W A O : Type) (M : Device K W A O) (e : V → W),
   oldWins f P n M e → ∀ z,M.pass (eye f) e (Q z)
def uniform :=
  ∀ z,∃ y,∀ v,Q z v → forced P v.s ∨ Cover f (slice P y v.s) v.ticks v.harm n

theorem upper (u : uniform f P Q n) : universal f P Q n := by
  intro S B R m e w z
  obtain ⟨y,h⟩ := u z
  obtain ⟨p,k⟩ := w y
  refine ⟨p,?_⟩
  intro v a
  rcases h v a with ⟨y',b,s⟩|b
  · obtain ⟨p',x⟩ := w y'
    have := m.expired _ (x ⟨_,0,b⟩ s).1
    exact .rest this.1 this.2
  exact Window.safe f b _ _ _ m p _ (fun i j g => k ⟨_,i,j⟩ g)

-- A test may be tailored to a failing new report. The first action
-- selects an old row class once, then the device fixes the script.
variable (L : Y → V → List Nat)
def start (x : V ⊕ Site) (a : Y) : Site :=
  match x with
  | .inl v => some (slice P a v,L a v)
  | .inr q => q

def combined : Device K (V ⊕ Site) Y Unit where
  quiet s := match s with
    | .inl v => forced P v
    | .inr q => (device f).quiet q
  secured _ := True
  allow _ _ _ _ _ := True
  fire x k a o y d c := ∃ q,y=Sum.inr q ∧
    (device f).fire (start P L x a) k () o q d c

theorem detCombined : (combined f P L).unique := by
  rintro s q a o _ d c r _ i j ⟨x,rfl,g⟩ ⟨y,rfl,k⟩
  obtain ⟨u,b,v,w⟩ := deterministic f _ _ _ _ _ _ _ _ _ _ _ g k
  exact ⟨u,congrArg _ b,v,w⟩

theorem attach (x) (p : Controller Unit Y) (i j)
    (a : (device f).Safe (eye f) idController (start P L x (p [])) i j) :
    (combined f P L).Safe (eye f) p x i j := by
  induction i using Nat.strongRecOn generalizing x p j with
  | ind i ih =>
    by_cases q : (combined f P L).quiet x
    · exact .rest q trivial
    cases a with
    | rest g =>
      cases x with
      | inl v => exact False.elim (q ⟨_,g⟩)
      | inr v => exact False.elim (q g)
    | play _ live b k =>
      obtain ⟨o,y,d,c,z⟩ := live
      refine .play q ⟨o,_,d,c,y,rfl,z⟩ ?_ ?_
      · rintro o _ d c ⟨y,rfl,e⟩;exact b _ _ _ _ e
      rintro o _ d c ⟨y,rfl,e⟩
      obtain ⟨_,m,l,_⟩ := b _ _ _ _ e
      exact ih _ (by omega) _ _ _ (k _ _ _ _ e)

theorem quick (x) (p : Controller Unit Y) (i j d)
    (a : short (device f) (eye f) d idController (start P L x (p [])) i j) :
    short (combined f P L) (eye f) d p x i j := by
  have eq : (device f).quiet (start P L x (p [])) → (combined f P L).quiet x := by
    intro z;cases x with
    | inl v => exact ⟨_,z⟩
    | inr v => exact z
  induction d generalizing x p i j with
  | zero => exact eq a
  | succ d ih =>
    rintro h o _ m c ⟨y,rfl,b⟩
    exact ih _ _ _ _ (a (fun e => h (eq e)) o y m c b) id

theorem strip {x p i j} (a : (combined f P L).Safe (eye f) p x i j)
    (q : ¬(combined f P L).quiet x) :
    (device f).Safe (eye f) idController (start P L x (p [])) i j := by
  induction a with
  | rest h => exact False.elim (q h)
  | @play p x i j z live price nxt ih =>
    obtain ⟨o,_,d,c,y,rfl,e⟩ := live
    refine .play ?_ ⟨o,y,d,c,e⟩ ?_ ?_
    · intro b
      cases x with
      | inl v => exact z ⟨_,b⟩
      | inr v => exact z b
    · exact fun w m l h u => price w _ l h ⟨m,rfl,u⟩
    intro w m l h u
    by_cases s : (device f).quiet m
    · exact .rest s trivial
    exact ih w _ l h ⟨m,rfl,u⟩ s

theorem relax (M : Device K W A O) {b h p x i j}
    (w : short M (eye f) b p x i j) (m : b≤h) :
    short M (eye f) h p x i j := by
  induction b generalizing h p x i j with
  | zero =>
    cases h with
    | zero => exact w
    | succ _ => exact fun a => False.elim (a w)
  | succ b ih =>
    cases h with
    | zero => omega
    | succ h =>
      intro a o y d c u
      exact ih (w a o y d c u) (by omega)

theorem baseline (lim : ∀ y s,(L y s).length≤n) :
    oldWins f P n (combined f P L) Sum.inl := by
  intro y
  refine ⟨fun _ => y,?_⟩
  intro v a
  obtain ⟨q,b⟩ := legacy f (L y v.s) (slice P y v.s) v.ticks v.harm a idController
  exact ⟨attach _ _ _ _ _ _ _ q,
    quick _ _ _ _ _ _ _ _ (relax f _ b (Nat.succ_le_succ (lim y v.s)))⟩

def narrow :=
  ∀ (M : Device K (V ⊕ Site) Y Unit),M.unique →
    oldWins f P n M Sum.inl → ∀ z,M.pass (eye f) Sum.inl (Q z)

theorem lower (a : narrow f P Q n) : uniform f P Q n := by
  classical
  intro z
  apply Classical.byContradiction
  intro no
  have fail (y : Y) : ∃ v,Q z v ∧ ¬forced P v.s ∧
      ∃ l : List Nat,l.length≤n ∧ ¬Valid f (slice P y v.s) v.ticks v.harm (times l) := by
    apply Classical.byContradiction
    intro none;apply no;refine ⟨y,?_⟩
    intro v u
    by_cases b : forced P v.s
    · exact .inl b
    refine .inr (.inr ?_)
    intro l x
    exact Classical.byContradiction (fun h => none ⟨v,u,b,l,x,h⟩)
  let row := fun y => (fail y).choose
  let tests := fun y => (fail y).choose_spec.2.2
  let scripts := fun y (_ : V) => (tests y).choose
  obtain ⟨p,b⟩ := a _ (detCombined f P scripts)
    (baseline f P n scripts (fun y _ => (tests y).choose_spec.1)) z
  let y := p []
  let v := row y
  have m : ¬forced P v.s := (fail y).choose_spec.2.1
  have w := b v (fail y).choose_spec.1
  have t := strip f P scripts w m
  exact (tests y).choose_spec.2 (recover f _ _ _ _ _ t
    (fun q => m ⟨y,q⟩))

theorem criterion : universal f P Q n ↔ uniform f P Q n :=
  ⟨fun u => lower _ _ _ _ (fun M _ => u _ _ _ M Sum.inl),upper _ _ _ _⟩

theorem deterministicEnough : narrow f P Q n ↔ universal f P Q n :=
  ⟨fun h => upper _ _ _ _ (lower _ _ _ _ h),fun h M _ => h _ _ _ M Sum.inl⟩
end Window.Report
