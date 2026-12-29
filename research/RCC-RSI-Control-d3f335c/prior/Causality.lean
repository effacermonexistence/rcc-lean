import VCausal

namespace Challenge.Clock
open RCC17 (Path blank)
open RCC18.Raw
open RCC18.Time (smooth inc)
open RCC14.Deadline (oddFan)
open RCC16 (Stream)
def agree (x y : Path) (n : Nat) := ∀ j, j<n → x j=y j
def tweak (i : Nat) (v : Fin (oddFan i)) : Path :=
  fun j => if h : i=j then h ▸ v else blank j

/- k=any positive alphabet, but no label before the first observation
   can depend on the future. Packet i can include digit i. -/
def Online (c : Stream) (k H : Nat) :=
  ∃ (e : Path → Fin k) (s : Path → Sent c),
    Timely id e s H ∧ ∀ t, t≤H → ∀ x y, agree x y t →
      recordAt e s t x=recordAt e s t y

def Lagged {W : Type} (a : W → Path) (c : Stream) (k H : Nat) :=
  ∃ (e : W → Fin k) (s : W → Sent c),
    Timely a e s H ∧ ∀ t, t<H → ∀ x y, agree (a x) (a y) t →
      recordAt e s (t+1) x=recordAt e s (t+1) y

theorem current (c : Stream) (k H : Nat) :
    Online c k H ↔ 0<k ∧ ∀ i, i<H → oddFan i ≤ 2^(c i) := by
  constructor
  · rintro ⟨e,s,u,f⟩
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (e blank).isLt,?_⟩
    intro i hi
    apply RCC17.sizeBound (fun v => s (tweak i v) i)
    intro x y eq
    have prev := f i (by omega) (tweak i x) (tweak i y)
      (fun j l => by simp [tweak,show i≠j by omega])
    have d := u i hi _ _ ((nextRecord _ _ _ _ _).mpr ⟨prev,eq⟩)
    simpa [tweak] using d
  · rintro ⟨p,b⟩
    let s : Path → Sent c := fun x i =>
      if l : i<H then Fin.castLE (b i l) (x i) else ⟨0,radixPos _ _⟩
    refine ⟨fun _ => ⟨0,p⟩,s,?_,?_⟩
    · intro i l x y eq
      have a := ((nextRecord _ _ _ _ _).mp eq).2
      unfold s at a
      rw [dif_pos l,dif_pos l] at a
      apply Fin.ext
      exact congrArg (fun z : Fin (2^(c i)) => z.val) a
    · intro i _ x y e
      refine Prod.ext rfl (funext fun j => ?_)
      change s x j.val = s y j.val
      simp only [s,e _ j.isLt]

theorem strict {W : Type} (a : W → Path) (c : Stream) (k H : Nat) (p : 0<k) :
    Lagged a c k H ↔ ∀ i, i<H → ∀ x y, a x i=a y i := by
  constructor
  · rintro ⟨e,s,h,l⟩ i hi x y
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact h i hi x y (l i hi x y (fun j lt => ih j lt (by omega)))
  · exact fun h => ⟨fun _ => ⟨0,p⟩,fun _ i => ⟨0,radixPos _ i⟩,
      fun i u x y _ => h i u x y,fun _ _ _ _ _ => rfl⟩

theorem lagTwo (c : Stream) (k : Nat) (p : 0<k) : ¬Lagged id c k 2 := by
  intro q
  let v : Fin (oddFan 1) := ⟨1,by decide⟩
  have e := (strict _ _ _ _ p).mp q 1 (by decide) (tweak 1 v) blank
  exact (by decide : ¬((tweak 1 v) 1).val=(blank 1).val) (congrArg Fin.val e)

/- Eventual verdict stream at sender; two identical per-step costs in
   average need not have the same placement. -/
def flat (n : Nat) := n-2
def cal := inc (smooth flat)

theorem mono : RCC16.Mono flat ∧ flat 0=0 :=
  ⟨fun i j e => by unfold flat;omega,rfl⟩

theorem allFit (h : Nat) : RCC16.messages flat h ≤ 1 := by
  have tail (n i : Nat) (p : 2≤i) : RCC16.Fits flat i n 1 := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have d : flat (i+1)-flat i=1 := by unfold flat;omega
      exact ⟨1,by rw [RCC16.radix,d]; unfold oddFan;split <;> decide,ih _ (by omega)⟩
  apply (RCC16.least _ _ _ _).mp
  match h with
  | 0 => exact Nat.le_refl _
  | 1 => exact ⟨1,by decide,Nat.le_refl _⟩
  | n+2 => exact ⟨2,by decide,1,by decide,tail n 2 (by decide)⟩

theorem placementFails (k : Nat) : ¬ Online cal k 2 := by
  intro h
  exact (by decide : ¬ oddFan 1 ≤ 2^(cal 1)) (((current _ _ _).mp h).2 1 (by decide))

theorem oldVsNew :
    RCC17.Delivery id id flat 1 1 (fun _ => True) ∧
    (∀ h, RCC16.Fits flat 0 h 1) ∧
    (∀ k, ¬Online cal k 2) ∧ ¬RCC18.Causal.Now (smooth flat) := by
  refine ⟨(RCC17.infiniteLaw id id flat 1 1 (fun x => ⟨x,rfl⟩)).mpr
    ⟨(RCC17.oneHint _ _).mpr (fun _ _ e => e), allFit⟩,
    fun h => (RCC16.least _ _ _ _).mpr (allFit h),placementFails,?_⟩
  rintro ⟨k,e,s,h,p⟩
  exact placementFails k ⟨e,s,h 2,fun t _ => p t⟩

theorem scalarSumNotEnough :
    (∀ H, RCC16.mass RCC18.Boundary.bonus H H ≤ 2^(RCC18.Boundary.bonus H)) ∧
    ¬RCC18.Causal.Now RCC18.Boundary.profile := by
  constructor
  · intro H
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos H)
    exact Nat.le_trans (RCC18.Boundary.telescope H H (Nat.le_refl _))
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · rintro ⟨k,e,s,h,p⟩
    exact RCC18.EndToEnd.profileGap.2.2
      ⟨k,0,e,s,h,by simpa using p⟩

theorem sameMean (n : Nat) (le : 2≤n) : smooth flat n+2=smooth id n := by
  unfold smooth flat id;omega

theorem fastWorks : RCC18.Causal.Now (smooth id) := by
  apply (RCC18.Causal.noPreview _).mpr
  intro i
  have r : inc (smooth id) i=2 := by unfold inc smooth id;omega
  rw [r];unfold oddFan;split <;> decide
end Challenge.Clock

#print axioms Challenge.Clock.current
#print axioms Challenge.Clock.strict
#print axioms Challenge.Clock.lagTwo
#print axioms Challenge.Clock.mono
#print axioms Challenge.Clock.allFit
#print axioms Challenge.Clock.placementFails
#print axioms Challenge.Clock.oldVsNew
#print axioms Challenge.Clock.scalarSumNotEnough
#print axioms Challenge.Clock.sameMean
#print axioms Challenge.Clock.fastWorks
