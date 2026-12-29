namespace RCC18.Resource

/- All costs and time are measured in integer units. For q positive this
   lower cut says liminf N(t)/t >= p/q, not eventual exact saturation. -/
def Sustains (N : Nat → Nat) (p q : Nat) : Prop :=
  ∀ k : Nat, ∃ T : Nat, ∀ t, T ≤ t → p*t*k ≤ q*N t*k + t

def Clock (N : Nat → Nat) : Prop :=
  N 0 = 0 ∧ ∀ s t, s ≤ t → N s ≤ N t

theorem monotoneRate {N F : Nat → Nat} {p q : Nat} (h : Sustains N p q)
    (dom : ∀ t, N t ≤ F t) : Sustains F p q := by
  intro k
  obtain ⟨T,hT⟩ := h k
  exact ⟨T,fun t ht => Nat.le_trans (hT t ht)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dom t))) _)⟩

theorem boundedDeficit {N : Nat → Nat} {p q : Nat} (d : Nat)
    (h : ∀ t, p*t ≤ q*N t + d) : Sustains N p q := by
  refine fun k => ⟨d*k,fun t ht => ?_⟩
  have b := Nat.mul_le_mul_right k (h t)
  rw [Nat.add_mul] at b
  omega

/- A necessary inequality even with arbitrary finite initial tokens a.
   No positivity of the unit charge c is needed. -/
theorem cut {N : Nat → Nat} {p q : Nat} (a b c : Nat)
    (h : Sustains N p q) (budget : ∀ t, c*N t ≤ b*t+a) :
    c*p ≤ q*b := by
  apply Nat.le_of_not_lt
  intro bad
  let k := c+1
  obtain ⟨T,hT⟩ := h k
  let t := T + q*a*k + 1
  have hl := Nat.mul_le_mul_left c (hT t (by unfold t;omega))
  rw [Nat.mul_add c _ t, show c*(p*t*k) = c*p*t*k by ac_rfl,
    show c*(q*N t*k) = q*(c*N t)*k by ac_rfl] at hl
  have hu := Nat.mul_le_mul_right k (Nat.mul_le_mul_left q (budget t))
  rw [Nat.mul_add q _ a,Nat.add_mul,←Nat.mul_assoc q b] at hu
  have lo := Nat.mul_le_mul_right k (Nat.mul_le_mul_right t
    (show q*b+1 ≤ c*p from bad))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_comm t k,
    show k*t = c*t+t by unfold k;rw [Nat.succ_mul]] at lo
  have big : q*a*k < t := by unfold t;omega
  omega

/- Linear production, one initial reserve per row, common startup delay.
   After startup the credits are bankable. -/
def Fits {J : Type} (a b c : J → Nat) (lag : Nat) (N : Nat → Nat) : Prop :=
  Clock N ∧ ∀ j t, c j * N t ≤ b j * (t-lag) + a j

def beat (p q lag t : Nat) := p*(t-lag)/q

theorem divMono {x y d : Nat} (le : x ≤ y) : x/d ≤ y/d := by
  by_cases h : 0<d
  · rw [Nat.le_div_iff_mul_le h,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_div_le _ _) le
  · simp [show d=0 by omega]

theorem beatClock (p q lag : Nat) : Clock (beat p q lag) := by
  constructor
  · simp [beat]
  · intro s t st
    exact divMono (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right st lag))

theorem beatRate (p q lag : Nat) (pos : 0<q) :
    Sustains (beat p q lag) p q := by
  apply boundedDeficit (p*lag+q)
  intro t
  have l := Nat.mul_le_mul_left p (show t ≤ t-lag+lag by omega)
  rw [Nat.mul_add] at l
  have h := Nat.mod_add_div (p*(t-lag)) q
  have v := Nat.mod_lt (p*(t-lag)) pos
  unfold beat
  omega

theorem beatFits {J : Type} (a b c : J → Nat) (lag p q : Nat)
    (pos : 0<q) (rows : ∀ j, c j*p ≤ q*b j) :
    Fits a b c lag (beat p q lag) := by
  refine ⟨beatClock p q lag,fun j t => ?_⟩
  let u := t-lag
  suffices c j * (p*u/q) ≤ b j * u from Nat.le_trans this (Nat.le_add_right _ _)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    q * (c j * (p*u/q)) = c j * (q * (p*u/q)) := by ac_rfl
    _ ≤ c j * (p*u) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = c j*p*u := (Nat.mul_assoc _ _ _).symm
    _ ≤ q*b j*u := Nat.mul_le_mul_right _ (rows j)
    _ = q*(b j*u) := Nat.mul_assoc _ _ _

theorem target {J : Type} (a b c : J → Nat) (lag p q : Nat) (pos : 0<q) :
    (∃ N, Fits a b c lag N ∧ Sustains N p q) ↔ ∀ j, c j*p ≤ q*b j := by
  constructor
  · rintro ⟨N,⟨_,h⟩,rate⟩ j
    exact cut (a j) (b j) (c j) rate (fun t => Nat.le_trans (h j t)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
  · exact fun h => ⟨_, beatFits a b c lag p q pos h, beatRate p q lag pos⟩

/- Sharp integer capacity threshold, with oversupply less than one unit. -/
theorem minimum (d q : Nat) (pos : 0<q) :
    let m := (d+(q-1))/q
    (∀ b, m ≤ b ↔ d ≤ q*b) ∧ q*m < d+q := by
  dsimp only
  constructor
  · intro b
    rw [Nat.div_le_iff_le_mul pos,Nat.mul_comm q b]
    omega
  · have := Nat.mul_div_le (d+(q-1)) q
    omega

theorem inverse {J : Type} (a b c : J → Nat) (lag p q : Nat) (pos : 0<q) :
    (∃ N, Fits a b c lag N ∧ Sustains N p q) ↔
      ∀ j, (c j*p+(q-1))/q ≤ b j := by
  rw [target a b c lag p q pos]
  exact forall_congr' (fun j => ((minimum (c j*p) q pos).1 (b j)).symm)

theorem maximum {J : Type} (a b c : J → Nat) (lag : Nat) (j : J)
    (pos : 0<c j) (least : ∀ i, c i*b j ≤ c j*b i) :
    (Fits a b c lag (beat (b j) (c j) lag) ∧
      Sustains (beat (b j) (c j) lag) (b j) (c j)) ∧
    ∀ N, Fits a b c lag N → ∀ p q, 0<q → Sustains N p q → c j*p ≤ q*b j := by
  exact ⟨⟨beatFits a b c lag _ _ pos least,beatRate _ _ _ pos⟩,
    fun N ok p q h r => (target a b c lag p q h).mp ⟨N,ok,r⟩ j⟩

/- If all marginal charges vanish, one locally finite policy exceeds
   every finite rational rate, not just a different policy for each p. -/
theorem noCharge {J : Type} (a b : J → Nat) (lag : Nat) :
    Fits a b (fun _ => 0) lag (fun t => t*t) ∧
      ∀ p, Sustains (fun t => t*t) p 1 := by
  refine ⟨⟨⟨by rfl,fun _ _ h => Nat.mul_le_mul h h⟩,by simp⟩,
    fun p k => ⟨p,fun t ht => ?_⟩⟩
  simpa only [Nat.one_mul] using Nat.le_trans
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_right t ht)) (Nat.le_add_right _ t)

/- Prefix feasibility for a variable-cost chain. The executable search is
   parameterized by an actual decision procedure and a finite count ceiling. -/
def search (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if test (n+1) then n+1 else search test n

theorem searchSpec (test : Nat → Bool) (z : test 0 = true) (n : Nat) :
    search test n ≤ n ∧ test (search test n) = true ∧
      ∀ i, i ≤ n → test i = true → i ≤ search test n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,z,fun _ h _ => h⟩
  | succ n ih =>
    rw [search]
    split
    · rename_i pass
      exact ⟨Nat.le_refl _,pass,fun _ h _ => h⟩
    · rename_i fail
      refine ⟨Nat.le.step ih.1,ih.2.1,fun i le ok => ih.2.2 i ?_ ok⟩
      have : i ≠ n+1 := by intro e; exact fail (e ▸ ok)
      omega

def Allowed (test : Nat → Nat → Bool) (limit N : Nat → Nat) : Prop :=
  Clock N ∧ ∀ t, N t ≤ limit t ∧ test t (N t) = true

def best (test : Nat → Nat → Bool) (limit : Nat → Nat) (t : Nat) :=
  search (test t) (limit t)

theorem allHorizons (test : Nat → Nat → Bool) (limit : Nat → Nat) (u : Clock limit)
    (zero : ∀ t, test t 0 = true)
    (bank : ∀ s t, s ≤ t → ∀ n, test s n = true → test t n = true) :
    Allowed test limit (best test limit) ∧
    ∀ N, Allowed test limit N → ∀ t, N t ≤ best test limit t := by
  have spec (t : Nat) := searchSpec (test t) (zero t) (limit t)
  refine ⟨⟨⟨?_,?_⟩,fun t => ⟨(spec t).1,(spec t).2.1⟩⟩,
    fun N h t => (spec t).2.2 (N t) (h.2 t).1 (h.2 t).2⟩
  · exact Nat.eq_zero_of_le_zero (Nat.le_trans (spec 0).1 (Nat.le_of_eq u.1))
  · exact fun s t st => (spec t).2.2 _ (Nat.le_trans (spec s).1 (u.2 s t st))
      (bank s t st _ (spec s).2.1)

theorem profile (test : Nat → Nat → Bool) (limit : Nat → Nat) (u : Clock limit)
    (zero : ∀ t, test t 0 = true)
    (bank : ∀ s t, s ≤ t → ∀ n, test s n = true → test t n = true)
    (p q : Nat) :
    (∃ N, Allowed test limit N ∧ Sustains N p q) ↔
      Sustains (best test limit) p q := by
  have e := allHorizons test limit u zero bank
  exact ⟨fun ⟨N,h,r⟩ => monotoneRate r (e.2 N h),fun h => ⟨_,e.1,h⟩⟩

/- Two methods with cost vectors (1,3) and (3,1). Each row taken
   separately suggests rate 1, but no legal mixture can exceed 1/2. -/
def Mixed (N : Nat → Nat) : Prop :=
  ∃ X Y, Clock X ∧ Clock Y ∧ ∀ t,
    N t = X t + Y t ∧ X t + 3*Y t ≤ t ∧ 3*X t + Y t ≤ t

theorem coupled (p q : Nat) :
    (∃ N, Mixed N ∧ Sustains N p q) ↔ 2*p ≤ q := by
  constructor
  · rintro ⟨N,⟨X,Y,_,_,h⟩,r⟩
    have b := cut 0 1 2 r (fun t => by have := h t;omega)
    omega
  · intro h
    let f := beat 1 4 0
    have e : ∀ t, f t = t/4 := by simp [f,beat]
    let N := fun t => f t + f t
    refine ⟨N,⟨f,f,beatClock ..,beatClock ..,fun t => ?_⟩,
      boundedDeficit (N:=N) (3*p) (fun t => ?_)⟩
    · unfold N;rw [e];omega
    · have l := Nat.mul_le_mul_left p (show t ≤ 2*N t+3 by unfold N;rw [e];omega)
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_comm p 3] at l
      have := Nat.mul_le_mul_right (N t) h
      omega

end RCC18.Resource

#print axioms RCC18.Resource.monotoneRate
#print axioms RCC18.Resource.boundedDeficit
#print axioms RCC18.Resource.cut
#print axioms RCC18.Resource.divMono
#print axioms RCC18.Resource.beatClock
#print axioms RCC18.Resource.beatRate
#print axioms RCC18.Resource.beatFits
#print axioms RCC18.Resource.target
#print axioms RCC18.Resource.minimum
#print axioms RCC18.Resource.inverse
#print axioms RCC18.Resource.maximum
#print axioms RCC18.Resource.noCharge
#print axioms RCC18.Resource.searchSpec
#print axioms RCC18.Resource.allHorizons
#print axioms RCC18.Resource.profile
#print axioms RCC18.Resource.coupled
