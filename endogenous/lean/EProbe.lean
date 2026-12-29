import EClasses
namespace RCC17.Probe
variable {W Q Y : Type} {b : Nat}
def Fixed (p : W → Prop) (a : W → Y) :=
  ∀ x y, p x → p y → a x=a y

/- An active probe is a real observation function. Its location is not
   specified by its value. A fixed public experiment is non-destructive:
   later answers remain functions of the same world. -/
def branch (r : Q → W → Fin b) (p : W → Prop) (q : Q) (z : Fin b) (w : W) :=
  p w ∧ r q w=z

inductive Plan (Q : Type) (b : Nat) where
  | stop
  | ask (q : Q) (f : Fin b → Plan Q b)

def Runs (r : Q → W → Fin b) (a : W → Y) :
    Plan Q b → (W → Prop) → Nat → Prop
  | .stop,p,_ => Fixed p a
  | .ask _ _,_,0 => False
  | .ask q f,p,n+1 => ∀ z, Runs r a (f z) (branch r p q z) n

def Can (r : Q → W → Fin b) (a : W → Y) (p : W → Prop) (n : Nat) :=
  ∃ t, Runs r a t p n

theorem bellman (r : Q → W → Fin b) (a : W → Y) (p : W → Prop) (n : Nat) :
    Can r a p (n+1) ↔ Fixed p a ∨ ∃ q, ∀ z, Can r a (branch r p q z) n := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | stop => exact Or.inl h
    | ask q f => exact Or.inr ⟨q,fun z => ⟨f z,h z⟩⟩
  · rintro (h|⟨q,h⟩)
    · exact ⟨.stop,h⟩
    · exact ⟨.ask q (fun z => Classical.choose (h z)),fun z => Classical.choose_spec (h z)⟩

theorem blind (r : Q → W → Fin b) (a : W → Y) (p : W → Prop) (n : Nat)
    (ok : Can r a p n) (x y : W) (hx : p x) (hy : p y)
    (same : ∀ q, r q x=r q y) : a x=a y := by
  induction n generalizing p with
  | zero =>
    obtain ⟨t,h⟩ := ok
    cases t with
    | stop => exact h _ _ hx hy
    | ask _ _ => exact False.elim h
  | succ n ih =>
    rcases (bellman _ _ _ _).mp ok with h|⟨q,f⟩
    · exact h x y hx hy
    · exact ih _ (f (r q y)) ⟨hx,same q⟩ ⟨hy,rfl⟩

theorem exhaust (r : Q → W → Fin b) (a : W → Y) (p : W → Prop)
    (qs : List Q) (ok : ∀ x y, p x → p y → (∀ q, q∈qs → r q x=r q y) → a x=a y) :
    Can r a p qs.length := by
  induction qs generalizing p with
  | nil => exact ⟨.stop,fun i j h t => ok i j h t (by simp)⟩
  | cons q qs ih =>
    apply (bellman r a p qs.length).mpr
    right
    refine ⟨q,fun z => ih _ ?_⟩
    intro x y hx hy rest
    apply ok x y hx.1 hy.1
    intro u hu
    rcases List.mem_cons.mp hu with h|h
    · subst u;exact hx.2.trans hy.2.symm
    · exact rest u h

theorem exactMenu (r : Q → W → Fin b) (a : W → Y) (p : W → Prop)
    (menu : List Q) (all : ∀ q, q∈menu) :
    (∃ n, Can r a p n) ↔ ∀ x y, p x → p y → (∀ q, r q x=r q y) → a x=a y := by
  exact ⟨fun ⟨n,h⟩ => blind _ _ _ n h,fun f =>
    ⟨_,exhaust r a p menu (fun i j u v e => f _ _ u v (fun q => e q (all q)))⟩⟩

theorem residual (r : Q → W → Fin b) (a : W → Y) (p : W → Prop)
    (pos : 0<b) (n : Nat) (ok : Can r a p n) : Covers p a (b^n) := by
  have done (p) (n : Nat) (u : Fixed p a) : Covers p a (b^n) :=
    ⟨fun _ _ => ⟨0,Nat.pow_pos pos⟩,fun i j hi hj _ => u i j hi hj⟩
  induction n generalizing p with
  | zero =>
    obtain ⟨t,e⟩ := ok
    cases t with
    | stop => exact done p 0 e
    | ask _ _ => exact False.elim e
  | succ n ih =>
    rcases (bellman _ _ _ _).mp ok with h|⟨q,g⟩
    · exact done _ _ h
    have d (z : Fin b) := ih _ (g z)
    obtain ⟨f,sep⟩ := (RCC15.Tree.spaceIff (n:=b) (fun _ => b^n) (b^(n+1))).mpr
      (by rw [copies,Nat.pow_succ,Nat.mul_comm];exact Nat.le_refl _)
    refine ⟨fun x hx => f (r q x) (Classical.choose (d _) x ⟨hx,rfl⟩),?_⟩
    intro x y hx hy eq
    have v := sep _ _ _ _ eq
    have he : r q x = r q y := v.1
    have norm (w) (hw : p w) (z : Fin b) (e : r q w=z) :
        (Classical.choose (d (r q w)) w ⟨hw,rfl⟩).val =
        (Classical.choose (d z) w ⟨hw,e⟩).val := by subst z;rfl
    exact Classical.choose_spec (d (r q y)) x y ⟨hx,he⟩ ⟨hy,rfl⟩
      (Fin.ext ((norm x hx _ he).symm.trans v.2))

theorem lower (r : Q → W → Fin b) (a : W → Y) (p : W → Prop)
    (pos : 0<b) (n m : Nat) (pack : Pack p a m) (ok : Can r a p n) : m ≤ b^n :=
  packBound pack (residual r a p pos n ok)

/- Full separation by an infinite family is not a uniform finite depth bound. -/
def query (q w : Nat) : Fin 2 := if q=w then 1 else 0

theorem separate : ∀ x y, (∀ q, query q x=query q y) → x=y := by
  intro x y p
  by_cases e : x=y
  · exact e
  · have := p x;simp [query,e] at this

theorem noUniformDepth (n : Nat) : ¬Can query id (fun _ => True) n := by
  intro ok
  have h := lower query id (fun _ => True) (by decide) n (2^n+1)
    ⟨Fin.val,fun _ => trivial,fun _ _ e => Fin.ext e⟩ ok
  omega
end RCC17.Probe

#print axioms RCC17.Probe.bellman
#print axioms RCC17.Probe.blind
#print axioms RCC17.Probe.exhaust
#print axioms RCC17.Probe.exactMenu
#print axioms RCC17.Probe.residual
#print axioms RCC17.Probe.lower
#print axioms RCC17.Probe.separate
#print axioms RCC17.Probe.noUniformDepth
