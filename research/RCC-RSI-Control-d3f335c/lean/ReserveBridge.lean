import DesignCut
namespace Authority.Plant
open Trust Human Team
variable {S X A : Type} (d : Authority.Plant S X A) (p : X → A)
def whole : Goal S where
  initial := d.init
  safe := d.safe
  off := d.off
  legal _ _ := True
  value := d.score
  damage := d.harm
  elapsed _ _ := 1
def sized (D : Nat) (m : S → Nat) := {d with deadline := fun _ => D, margin := m}

variable (D H : Nat)
def account (m : S → Nat) :=
  (∀ x,d.init x → m x ≤ H) ∧
  (∀ x y,d.normal p x → d.step p false x y → d.harm x y + m y ≤ m x)

theorem transfer (h : d.whole.Holds (d.step p) D H) :
    ∃ m, d.account p H m ∧ (d.sized D m).Wins p := by
  obtain ⟨T,B,c⟩ := d.whole.extract _ D H h
  let m x := B (false,x)
  have norm (x) (k : d.normal p x) : d.whole.reachable (d.step p) (false,x) :=
    (d.whole.normal _ x).mpr k
  have post (x) (k : d.emergency p x) : d.whole.reachable (d.step p) (true,x) := by
    induction k with
    | start u => exact .more (norm _ u) .call
    | more _ a ih => exact .more ih (.act a)
  have limit (s) (w : d.normal p s) : T (false,s)≤D := by
    induction w with
    | start u => exact (c.init (false,_) ⟨rfl,u⟩).2.1
    | more r e ih => have := (c.step _ _ (norm _ r) (.act e)).2.1;omega
  refine ⟨m,⟨fun x u => (c.init (false,x) ⟨rfl,u⟩).2.2,?_⟩,
    fun s k => ⟨(h.integrity _ (norm _ k)).1,(h.integrity _ (norm _ k)).2.1 rfl⟩,
    fun _ _ a e => ((h.integrity _ (norm _ a)).2.2.2 _ e).2.1 rfl,h.growth,
    fun _ a => (h.integrity _ (post _ a)).1,
    fun _ _ a e => ((h.integrity _ (post _ a)).2.2.2 _ e).2.2.1,?_,?_⟩
  · intro s t a e
    simpa [Goal.fee,whole,m] using (c.step _ _ (norm _ a) (.act e)).2.2
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun x => T (true,x),?_,?_⟩
    · intro x a
      have t := (c.step _ _ (norm x a) .call).2.1
      have := limit x a
      change T (true,x)≤D
      omega
    · intro x y k e
      have j := (c.step _ _ (post x k) (.act (show d.step p true x y from e))).2.1
      by_cases q : d.off x <;> simpa [Goal.bill,whole,tick,sized,q] using j
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun x => B (true,x),?_,?_⟩
    · intro x a
      simpa [Goal.fee,m,sized] using (c.step _ _ (norm x a) .call).2.2
    · intro x y k e
      simpa [Goal.fee,whole,sized] using (c.step _ _ (post x k)
        (.act (show d.step p true x y from e))).2.2

theorem assemble (m : S → Nat) (v : d.account p H m) (h : (d.sized D m).Wins p) :
    d.whole.Holds (d.step p) D H := by
  obtain ⟨t,ti,td⟩ := (exactBudget _ _ _ _).mp h.time
  obtain ⟨q,qi,qd⟩ := (exactBudget _ _ _ _).mp h.risk
  let W := fun x : Node S => if x.1 then d.emergency p x.2 else d.normal p x.2
  let T := fun x : Node S => if x.1 then t x.2 else D
  let B := fun x : Node S => if x.1 then q x.2 else m x.2
  apply d.whole.implement _ _ _ (W:=W) (T:=T) (B:=B)
  constructor
  · exact d.present
  · rintro ⟨b,s⟩ ⟨e,j⟩
    change b=false at e;subst b
    exact ⟨.start j,Nat.le_refl _,v.1 _ j⟩
  · rintro ⟨b,s⟩ u
    cases b
    · have k := h.active s u
      exact ⟨k.1,fun _ => k.2,d.progress p s false,fun y e =>
        ⟨trivial,fun _ => h.mono _ _ u e,fun z => False.elim (k.2 z),fun _ _ => Nat.le_refl _⟩⟩
    · exact ⟨h.safeStop s u,fun z => Bool.noConfusion z,d.progress p s true,fun y e =>
        ⟨trivial,fun z => Bool.noConfusion z,h.lock _ _ u e,fun _ _ => Nat.le_refl _⟩⟩
  · intro x y a z
    cases z with
    | @call s =>
      refine ⟨.start a,?_,?_⟩
      · simpa [Goal.bill,T,sized] using ti s a
      · simpa [Goal.fee,B,sized] using qi s a
    | @act b s y e =>
      cases b
      · exact ⟨.more a e,by simp [T,Goal.bill],by simpa [B,whole,Goal.fee] using v.2 s y a e⟩
      · refine ⟨.more a e,?_,?_⟩
        · by_cases u : d.off s <;> simpa [T,Goal.bill,whole,tick,sized,u] using td s y a e
        · simpa [B,Goal.fee,whole,sized] using qd s y a e
  · change WellFounded (Quiet (Reach d.init (d.step p false)) (d.step p false) d.rise)
    apply noQuiet
    intro f r
    have n (i) : d.normal p (f i) := by
      induction i with
      | zero => exact .start r.1
      | succ j ih => exact .more ih (r.2 j)
    exact (growth _ _ (fun i => h.mono _ _ (n i) (r.2 i))).mpr (h.grows f r)

theorem reserveIff :
    d.whole.Holds (d.step p) D H ↔ ∃ m, d.account p H m ∧ (d.sized D m).Wins p :=
  ⟨d.transfer p D H,fun ⟨m,k,v⟩ => d.assemble p D H m k v⟩

-- The exact path convention: the older Common counts transitions too.
theorem commonIff (s) (n : Nat) :
    Goal.Common (d.step p) n s ↔ ∃ t, Spend (d.same p) unitCost s t n := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨_,.zero⟩
    | @next i j m e f _ ih =>
      obtain ⟨t,q⟩ := ih
      have w : Spend (d.same p) unitCost i j 1 := .add .zero ⟨e,f⟩
      rw [Nat.add_comm m 1]
      exact ⟨t,Human.append w q⟩
  · rintro ⟨t,l⟩
    have glue {x y u} (a : Spend (d.same p) unitCost x y u) (k : Nat)
        (b : Goal.Common (d.step p) k y) : Goal.Common (d.step p) (k+u) x := by
      induction a generalizing k with
      | zero => exact b
      | add _ z ih =>
        rw [show unitCost _ _ = 1 from rfl,←Nat.add_assoc,Nat.add_right_comm]
        exact ih _ (.next z.1 z.2 b)
    simpa using glue l 0 .nil
end Authority.Plant
