-- Information states may include the entire past and all possible evolving worlds.
namespace Renewal
variable {S D : Type}
variable (safe : S → D → Prop) (step : S → D → S → Prop)

inductive Reach (p : S → D) (root : S) : S → Prop
 | init : Reach p root root
 | more {s t} : Reach p root s → step s (p s) t → Reach p root t

def Valid (p : S → D) (root : S) :=
 ∀ s, Reach step p root s → safe s (p s) ∧ ∃ t, step s (p s) t

theorem renewableIff (root : S) [Nonempty D] :
 (∃ p, Valid safe step p root) ↔
 ∃ keep : S → Prop, keep root ∧ ∀ s, keep s →
   ∃ d, safe s d ∧ (∃ t, step s d t) ∧ ∀ t, step s d t → keep t := by
 classical
 constructor
 · rintro ⟨p,h⟩
   refine ⟨Reach step p root, .init, fun s hs => ?_⟩
   exact ⟨p s,(h s hs).1,(h s hs).2,fun _ ht => .more hs ht⟩
 · rintro ⟨keep,h0,h⟩
   have hx : ∀ s, ∃ d, keep s → safe s d ∧ (∃ t, step s d t) ∧ ∀ t, step s d t → keep t := by
     intro s
     by_cases hs : keep s
     · obtain ⟨d,hd⟩ := h s hs
       exact ⟨d,fun _ => hd⟩
     · exact ⟨Classical.choice (inferInstance : Nonempty D),fun hk => False.elim (hs hk)⟩
   let p := fun s => Classical.choose (hx s)
   have hp := fun s => Classical.choose_spec (hx s)
   refine ⟨p,fun s hs => ?_⟩
   have inv : keep s := by
     induction hs with
     | init => exact h0
     | more _ transition ih => exact (hp _ ih).2.2 _ transition
   exact ⟨(hp _ inv).1,(hp _ inv).2.1⟩
end Renewal
#print axioms Renewal.renewableIff
