import StrictContact
/- What can an internal observer certify about the whole implementation?
   good may be a universal property of all executions, not the observed one.
   Same observation includes every accessible internal channel at decision time. -/
namespace Inside
variable {W O : Type}

def Pure (see : W → O) (good : W → Prop) :=
  ∀ x y, see x=see y → (good x ↔ good y)

def Sound (see : W → O) (good : W → Prop) (p : O → Bool) :=
  ∀ x, p (see x)=true → good x

def Robust (see : W → O) (good : W → Prop) (o : O) :=
  ∀ y, see y=o → good y

-- Semantic existence, not a computability claim.
noncomputable def maximum (see : W → O) (good : W → Prop) : O → Bool := by
  classical
  exact fun o => decide (Robust see good o)

theorem valid (see : W → O) (good : W → Prop) :
    Sound see good (maximum see good) := by
  classical
  intro x h; unfold maximum at h
  exact of_decide_eq_true h x rfl

theorem maximal {see : W → O} {good : W → Prop} {p : O → Bool}
    (s : Sound see good p) (x : W) (a : p (see x)=true) :
    maximum see good (see x)=true := by
  classical
  unfold maximum
  apply decide_eq_true
  intro y e
  exact s y (by rw [e];exact a)

theorem exactIff (see : W → O) (good : W → Prop) :
    (∃ p : O → Bool, ∀ w, p (see w)=true ↔ good w) ↔ Pure see good := by
  constructor
  · rintro ⟨p,h⟩ x y e;rw [← h x,← h y,e]
  intro u
  refine ⟨maximum see good,fun w => ⟨valid see good w,?_⟩⟩
  intro k
  classical
  unfold maximum
  apply decide_eq_true
  intro y h
  exact (u y w h).mpr k

-- Repeated internal reasoning, extra agents, self-editing and fixed coins
-- cannot refine a fiber if every new transcript is derived from that fiber.
def update {M : Type} (step : Nat → O → M → M) (start : O → M) (o : O) : Nat → M
  | 0 => start o
  | t+1 => step t o (update step start o t)

theorem derived {M : Type} (see : W → O) (step : Nat → O → M → M)
    (start : O → M) (x y : W) (h : see x=see y) :
    update step start (see x) = update step start (see y) := by rw [h]

theorem noInternalSeal {M : Type} {see : W → O} {good : W → Prop} {x y : W}
    (same : see x=see y) (bad : ¬good y)
    (step : Nat → O → M → M) (start : O → M) (accept : (Nat → M) → Bool)
    (h : ∀ w, accept (update step start (see w))=true → good w) :
    accept (update step start (see x))=false := by
  rw [derived see step start x y same]
  exact Bool.eq_false_iff.mpr (fun e => bad (h y e))

def Early (see : Nat → W → O) (good : W → Prop) :=
  ∃ p : Nat → O → Bool, (∀ t, Sound (see t) good (p t)) ∧
    ∀ x, good x → ∃ t, p t (see t x)=true

-- see t is the entire accessible prefix, not a sample from the future.
theorem finiteIff (see : Nat → W → O) (good : W → Prop) :
    Early see good ↔ ∀ x, good x → ∃ t, Robust (see t) good (see t x) := by
  classical
  constructor
  · rintro ⟨p,h,k⟩ x hx
    obtain ⟨t,a⟩ := k x hx
    exact ⟨t,fun y e => h t y (by rw [e]; exact a)⟩
  intro h
  refine ⟨fun t => maximum (see t) good,fun t => valid _ _,?_⟩
  intro x hx
  obtain ⟨t,k⟩ := h x hx
  exact ⟨t,by unfold maximum;exact decide_eq_true k⟩

-- Even observing the eventual bad event perfectly is not always enough
-- for finite positive certification. none = clean forever, some d = failure at d.
def clean (w : Option Nat) := w=none
def record (w : Option Nat) (i : Nat) := decide (w=some i)
def past (t : Nat) (w : Option Nat) (i : Nat) := decide (i≤t) && record w i

theorem fullDecides : Pure record clean := by
  intro x y e
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j => have k := congrFun e j; simp [record] at k
  | some i =>
    cases y with
    | none => have k := congrFun e i; simp [record] at k
    | some j => simp [clean]

theorem noEarly : ¬ Early past clean := by
  intro h
  obtain ⟨t,p⟩ := (finiteIff ..).mp h none rfl
  have e : past t (some (t+1))=past t none := by
    funext i
    by_cases a : i≤t
    · simp [past,record,a,show t+1≠i by omega]
    · simp [past,a]
  have b := p (some (t+1)) e
  simp [clean] at b
end Inside
