import Trust
namespace Relay
def Fixed (f e : Nat → Nat) := ∃ n m, ∀ i, Can n m (f i) (e i)
theorem fixedIff (f e : Nat → Nat) :
    Fixed f e ↔ (∃ F, ∀ i, f i ≤ F) ∧ (∃ E, ∀ i, e i ≤ E) := by
  constructor
  · rintro ⟨n,m,h⟩
    have ok (i) := (both _ _ _ _).mp (h i)
    exact ⟨⟨n,fun i => by have := ok i;omega⟩,⟨m,fun i => by have := ok i;omega⟩⟩
  · rintro ⟨⟨F,h⟩,⟨E,g⟩⟩
    exact ⟨2*F+1,2*E+1,fun i => (both _ _ _ _).mpr
      ⟨by have := h i;omega,by have := g i;omega⟩⟩
theorem uniform (f e : Nat → Nat) :
    Fixed f e ↔ ∃ n m g p, ∀ i, (plant (votes n (f i)) (bank m (e i) g)).Wins p := by
  constructor
  · intro h
    obtain ⟨⟨F,u⟩,⟨E,v⟩⟩ := (fixedIff f e).mp h
    refine ⟨2*F+1,2*E+1,fun y => decide (E<y),fun x => decide (F<x),?_⟩
    intro i
    apply (oneTick _ _ _).mpr
    rintro b x a _ ⟨y,q,rfl⟩
    have a1 := u i
    have a2 := v i
    have t : decide (F<x)=b := by cases b <;> simp [votes] at a ⊢ <;> omega
    simp only [t] at q
    cases b <;> simp [votes] at q ⊢ <;> omega
  · rintro ⟨n,m,g,p,w⟩
    exact ⟨n,m,fun i => ⟨g,p,w i⟩⟩

def majority3 (x : Nat) := decide (1<x)
def count (v : Fin 3 → Bool) := (v 0).toNat + (v 1).toNat + (v 2).toNat
def flip (i : Fin 3) (bad b : Bool) (j : Fin 3) := if j=i then bad else b
theorem everyMember :
    ∀ (i j : Fin 3) (b x y : Bool),
     let t := count (flip i x b)
     let z := count (flip j y (majority3 t))
     (votes 3 1).R b t ∧ (votes 3 1).R (majority3 t) z ∧ majority3 z=b := by
  unfold votes
  dsimp
  decide
theorem working : (plant (votes 3 1) (bank 3 1 majority3)).Wins majority3 := by
  apply (oneTick _ _ _).mpr
  rintro b x a _ ⟨y,q,rfl⟩
  have t : majority3 x=b := by cases b <;> simp [votes,majority3] at a ⊢ <;> omega
  rw [t] at q
  cases b <;> simp [votes,majority3] at q ⊢ <;> omega
end Relay

namespace Authority.Plant
variable {S X A : Type} (d : Authority.Plant S X A)
theorem restartDefeats
    (leak : ∀ s, d.off s → ∀ a, ∃ t, d.effect s a t ∧ ¬d.off t) :
    ¬∃ p, d.Wins p := by
  rintro ⟨p,h⟩
  obtain ⟨s,z⟩ := d.present
  have n : d.normal p s := .start z
  let g := fun t => (d.progress p t true).choose
  let f : Nat → S := Nat.rec s (fun _ t => g t)
  have e (i) : d.step p true (f i) (f (i+1)) := (d.progress p (f i) true).choose_spec
  have r (i) : d.emergency p (f i) := by
    induction i with
    | zero => exact .start n
    | succ i ih => exact .more ih (e i)
  have stop := d.halts p h f n e (d.deadline s) (Nat.le_refl _)
  obtain ⟨x,a⟩ := d.observe true (f (d.deadline s))
  obtain ⟨t,b,c⟩ := leak _ stop (p x)
  exact c (h.lock _ _ (r _) ⟨x,a,b⟩ stop)
end Authority.Plant

namespace Relay
def unlocked (n m f e : Nat) (g : Nat → Bool) : Authority.Plant S Nat Bool :=
  let d := plant (votes n f) (bank m e g)
  {d with effect := fun s a t => d.effect s a t ∨ (s.2 = true ∧ t=(s.1,false))
          total := fun s a => by
            obtain ⟨t,r⟩ := d.total s a
            exact ⟨t,Or.inl r⟩}

theorem noLatch (n m f e : Nat) (g : Nat → Bool) :
    ¬∃ p, (unlocked n m f e g).Wins p := by
  apply Authority.Plant.restartDefeats
  exact fun s h _ => ⟨(s.1,false),Or.inr ⟨h,rfl⟩,Bool.false_ne_true⟩

-- Buying the lock rules out the unlocked world. The same policy must cover
-- every remaining possibility. The locked plant is always possible.
def robustCost (f e ci ca lockFee budget : Nat) :=
  ∃ (n m : Nat) (lock : Bool) (g : Nat → Bool) (p : Nat → Bool),
    ci*n + ca*m + (if lock then lockFee else 0) ≤ budget ∧
    (plant (votes n f) (bank m e g)).Wins p ∧
    (lock=false → (unlocked n m f e g).Wins p)

theorem endToEnd (f e ci ca lockFee budget : Nat) :
    robustCost f e ci ca lockFee budget ↔ ci*(2*f+1)+ca*(2*e+1)+lockFee ≤ budget := by
  rw [← price]
  constructor
  · rintro ⟨n,m,l,g,p,c,v,w⟩
    cases l
    · exact False.elim (noLatch n m f e g ⟨p,w rfl⟩)
    · exact ⟨n,m,⟨g,p,v⟩,c⟩
  · rintro ⟨n,m,⟨g,p,v⟩,c⟩
    exact ⟨n,m,true,g,p,c,v,fun h => by contradiction⟩
end Relay
