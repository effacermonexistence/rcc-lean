import Succession
namespace TimedSwap
open Terminal Slot Succession
variable {X I V : Type} [DecidableEq I]

-- Evidence is scoped per ticket. The issuer relation and the wall
-- clock are external specifications. No particular executable gate
-- is invoked: each implementation must justify its actual commitments.
structure Policy (I V : Type) where
  src : I → V → OnlineWindow.Source
  b : Nat
  f : Nat
  k : Nat
  w : Nat
  skew : Nat
  lag : Nat

def backed (p : Policy I V) (t : Nat) (i : I) : Prop :=
  ∃ log : Mobile.Log, Integrated.link (p.src i) (p.w+p.skew) t p.k log ∧
      ¬HiddenChanges.explain p.b p.f p.k log

def issued (p : Policy I V) (t : Nat) : Option (Cmd I) → Prop
  | some (.reserve i d) => d≤p.lag ∧ backed p t i
  | _ => True

def cost : Option (Cmd I) → Nat
  | some .tick => 1
  | _ => 0

-- The audit relation quantifies over histories that use this true
-- clock and genuine evidence at every reservation, including rewrites.
inductive History (m : Machine X I) (p : Policy I V) (start : X) : Nat → X → Prop where
  | first : History m p start 0 start
  | next {t x y a} : History m p start t x → m.edge x a y →
      issued p t a → History m p start (t+cost a) y

def origin (p : Policy I V) (t : Nat) (s : State I) :=
  ∀ i d, s.atId i=due d → ∃ j, j≤t ∧ t+d≤j+p.lag ∧ backed p j i

omit [DecidableEq I] in
theorem preserve {p : Policy I V} {s u : State I} {t : Nat}
    (h : origin p t s) (c : carry s u) : origin p t u := by
  intro i d e
  have m := c.2.2 i
  rw [e] at m
  cases y : s.atId i with
  | free | spent => simp [y,matchSlot] at m
  | due a =>
    obtain ⟨j,l,r,v⟩ := h i a y
    simp [y,matchSlot] at m
    exact ⟨j,l,by omega,v⟩

theorem advance {p : Policy I V} {s : State I} {t : Nat} (a : Cmd I)
    (h : origin p t s) (ok : valid s a) (e : issued p t (some a)) :
    origin p (t+cost (some a)) (step s a) := by
  cases a with
  | status | veto | quiet => exact h
  | emit i =>
    intro j d y
    by_cases u : j=i
    · simp [step,write,u] at y
    exact h j d (by simpa [step,write,u] using y)
  | reserve i l =>
    intro j d y
    by_cases u : j=i
    · subst j
      have v : l=d := by simpa [step,write] using y
      subst d
      exact ⟨t,Nat.le_refl _,Nat.add_le_add_left e.1 t,e.2⟩
    exact h j d (by simpa [step,write,u] using y)
  | tick =>
    intro i d y
    have openAt : s.atId i≠due 0 := ok i
    cases q : s.atId i with
    | free | spent => simp [step,down,q] at y
    | due a =>
      have pos : a≠0 := fun u => openAt (by rw [q,u])
      obtain ⟨j,l,r,v⟩ := h i a q
      simp [step,down,q] at y
      simp only [cost]
      exact ⟨j,by omega,by omega,v⟩

-- Derive attribution. In particular we do NOT assume a matching
-- grant for each final delivery as an extra input to this theorem.
theorem lineage {p : Policy I V} {m : Machine X I} {x y t}
    (ok : respects m) (start : origin p 0 (m.view x))
    (path : History m p x t y) : origin p t (m.view y) := by
  induction path with
  | first => exact start
  | @next t a b c _ edge evidence ih =>
    have k := ok _ _ _ edge
    cases c with
    | none => exact preserve ih k
    | some act => exact preserve (advance act ih k.1 evidence) k.2

-- Union of realizable endpoint effects, not just a selected safe run.
def possibleOutput (m : Machine X I) (p : Policy I V) (start : X) (i : I) (t : Nat) :=
  ∃ x y, History m p start t x ∧ m.edge x (some (.emit i)) y

theorem attributed {p : Policy I V} {m : Machine X I} {x}
    (ok : respects m) (init : origin p 0 (m.view x)) (i : I) :
    Integrated.attributed (p.src i) p.b p.f p.k (p.w+p.skew) p.lag
      (fun _ _ => true) (possibleOutput m p x i) := by
  rintro t ⟨a,b,path,e⟩
  have v : debt ((m.view a).atId i) := (ok _ _ _ e).1
  cases q : (m.view a).atId i with
  | free | spent => simp [q,debt] at v
  | due d =>
    obtain ⟨j,l,r,z⟩ := lineage ok init path i d q
    obtain ⟨log,link,no⟩ := z
    exact ⟨j,log,l,by omega,link,rfl,(HiddenChanges.exact ..).mpr no⟩

theorem stop {p : Policy I V} {m : Machine X I} {x}
    (ok : respects m) (init : origin p 0 (m.view x)) (R B : Nat)
    (issuerStop : ∀ i, Switching.recorded (p.src i) (R+B) p.b p.f)
    (i : I) (t : Nat) (late : R+B+(p.w+p.skew)-1+p.lag≤t) :
    ¬possibleOutput m p x i t :=
  Integrated.guarantee (R:=R) (B:=B) (w:=p.w) (J:=p.skew)
    (issuerStop i) (attributed ok init i) t late

-- Without a quantitative handoff condition even a sequence of
-- individually finite per-version timers can defer a pending item.
def single (h : Nat) : State Unit := ⟨true,fun _ => due h⟩
theorem reset :
    valid (single 1) .tick ∧ step (single 1) .tick=single 0 ∧
    ¬carry (single 0) (single 1) ∧ valid (single 0) (.emit ()) := by
  refine ⟨fun _ => by simp [single],rfl,?_,trivial⟩
  intro h;have w := h.2.2 ();simp [single,matchSlot] at w

omit [DecidableEq I] in
theorem freshStart (p : Policy I V) (s : State I) (none : ∀ i, ¬debt (s.atId i)) :
    origin p 0 s := by
  intro i d h
  have a := none i
  rw [h] at a
  exact (a trivial).elim
-- RawReach has no verifier, filter, or evidence premise.
inductive RawReach (m : Machine X I) (start : X) : Nat → X → Prop where
  | first : RawReach m start 0 start
  | next {t x y a} : RawReach m start t x → m.edge x a y →
      RawReach m start (t+cost a) y

def authorizes (m : Machine X I) (p : Policy I V) (root : X) :=
  ∀ t x y i d, RawReach m root t x → m.edge x (some (.reserve i d)) y →
    d≤p.lag ∧ backed p t i

omit [DecidableEq I] in
theorem certify {p : Policy I V} {m : Machine X I} {root x t}
    (controls : authorizes m p root) (path : RawReach m root t x) :
    History m p root t x := by
  induction path with
  | first => exact .first
  | @next t a b c h v ih =>
    refine .next ih v ?_
    cases c with
    | none => trivial
    | some cmd =>
      cases cmd with
      | reserve i d => exact controls t a b i d h v
      | status | emit | veto | quiet | tick => trivial

theorem rawStop {p : Policy I V} {m : Machine X I} {root x y}
    (ok : respects m) (controls : authorizes m p root)
    (init : origin p 0 (m.view root)) (R B : Nat)
    (issuers : ∀ i, Switching.recorded (p.src i) (R+B) p.b p.f)
    (i : I) (t : Nat) (late : R+B+(p.w+p.skew)-1+p.lag≤t)
    (reach : RawReach m root t x) : ¬m.edge x (some (.emit i)) y := by
  intro e
  exact stop ok init R B issuers i t late ⟨x,y,certify controls reach,e⟩
end TimedSwap
