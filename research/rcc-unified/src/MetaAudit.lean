-- Worlds may encode entire histories, all latent labels and adversarial strategies.
namespace Audit
variable {W Q A D : Type}
inductive Tree (Q A D : Type) where
 | finish (d : D)
 | test (q : Q) (next : A → Tree Q A D)
variable (reply : W → Q → A → Prop) (safe : W → D → Prop)
variable (fee : Q → Nat) (price : D → Nat)

def Works : Tree Q A D → W → Nat → Prop
 | .finish d,w,k => price d ≤ k ∧ safe w d
 | .test q next,w,k => fee q ≤ k ∧ ∀ a, reply w q a →
     Works (next a) w (k - fee q)

def Within : Tree Q A D → Nat → Prop
 | .finish _,_ => True
 | .test _ _,0 => False
 | .test _ next,t+1 => ∀ a, Within (next a) t

def Feasible (B : W → Prop) (k : Nat) : Nat → Prop
 | 0 => ∃ d, ∀ w, B w → price d ≤ k ∧ safe w d
 | t+1 => (∃ d, ∀ w, B w → price d ≤ k ∧ safe w d) ∨
    ∃ q, (∀ w, B w → fee q ≤ k) ∧ ∀ a,
     Feasible (fun w => B w ∧ reply w q a) (k - fee q) t

theorem adaptiveIff (B : W → Prop) (k t : Nat) :
 Feasible reply safe fee price B k t ↔
 ∃ tr : Tree Q A D, Within tr t ∧ ∀ w, B w → Works reply safe fee price tr w k := by
 induction t generalizing B k with
 | zero =>
   constructor
   · intro h
     rw [Feasible] at h
     obtain ⟨d,hd⟩ := h
     exact ⟨.finish d, by simp [Within], by simpa [Works] using hd⟩
   · rintro ⟨tr,limit,h⟩
     cases tr with
     | finish d => rw [Feasible]; exact ⟨d, by simpa [Works] using h⟩
     | test q f => simp [Within] at limit
 | succ t ih =>
   rw [Feasible]
   constructor
   · rintro (⟨d,hd⟩ | ⟨q,hq,next⟩)
     · exact ⟨.finish d, by simp [Within], by simpa [Works] using hd⟩
     · have hx := fun a => (ih _ _).mp (next a)
       let f := fun a => Classical.choose (hx a)
       have hf := fun a => Classical.choose_spec (hx a)
       refine ⟨.test q f, by rw [Within]; exact fun a => (hf a).1, ?_⟩
       intro w hw
       rw [Works]
       exact ⟨hq w hw, fun a ha => (hf a).2 w ⟨hw,ha⟩⟩
   · rintro ⟨tr,lim,h⟩
     cases tr with
     | finish d => exact Or.inl ⟨d,by simpa [Works] using h⟩
     | test q f =>
       simp only [Works] at h
       rw [Within] at lim
       exact Or.inr ⟨q, fun w hw => (h w hw).1, fun a =>
        (ih _ _).mpr ⟨f a,lim a,fun w hw => (h w hw.1).2 a hw.2⟩⟩

-- Exact audit of a property without a privileged label source.
theorem identifiable {O : Type} (obs : W → O) (claim : W → Bool) :
 (∃ check : O → Bool, ∀ w, check (obs w) = claim w) ↔
 (∀ w v, obs w = obs v → claim w = claim v) := by
 classical
 constructor
 · rintro ⟨p,h⟩ w v he
   rw [← h w,← h v,he]
 · intro h
   refine ⟨fun o => decide (∃ v, obs v = o ∧ claim v = true), ?_⟩
   intro w
   apply Bool.eq_iff_iff.mpr
   simp only [decide_eq_true_eq]
   exact ⟨fun ⟨v,e,z⟩ => (h w v e.symm).trans z, fun z => ⟨w,rfl,z⟩⟩

theorem hiddenConflict (w v : W)
 (same : ∀ q, ∃ a, reply w q a ∧ reply v q a)
 (conflict : ∀ d, safe w d → ¬safe v d)
 (tr : Tree Q A D) (k : Nat) :
 Works reply safe fee price tr w k → ¬Works reply safe fee price tr v k := by
 induction tr generalizing k with
 | finish d =>
   simp only [Works]
   exact fun h g => conflict d h.2 g.2
 | test q f ih =>
   simp only [Works]
   obtain ⟨a,l,r⟩ := same q
   exact fun h g => ih a _ (h.2 a l) (g.2 a r)
end Audit
#print axioms Audit.adaptiveIff
#print axioms Audit.identifiable
#print axioms Audit.hiddenConflict
