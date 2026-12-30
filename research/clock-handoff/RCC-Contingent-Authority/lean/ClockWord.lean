import Characteristic
import Info
namespace Meter.Clock
open Drain Drain.Machine
variable {K V Y : Type} (f : Nat → K)
def eye : Eye K := fun t _ => f t
-- The word of u is f(u),f(u-1),...,f(1). There is no observation at 0.
def embeds (u t : Nat) := u≤t ∧ ∀ j,j<u → f (u-j)=f (t-j)
def pair (C : Pool) (t h : Nat) :=
  ∃ u a v b,C u a ∧ C v b ∧ b≤h ∧ embeds f u t ∧ embeds f u v

theorem shift {u v d} (e : embeds f u v) :
    embeds f (u-d) (v-d) := by
  have := e.1
  exact ⟨by omega,fun i a => by rw [Nat.sub_sub,Nat.sub_sub];exact e.2 _ (by omega)⟩

theorem fromPair {C t h} (a : pair f C t h) : Good (eye f) C t h := by
  induction t using Nat.strongRecOn generalizing C h with
  | ind t ih =>
    obtain ⟨u,i,v,j,x,y,w,e,g⟩ := a
    by_cases z : u=0
    · subst u;exact .settled ⟨_,x⟩
    have n : eye f u i=eye f t h := e.2 0 (by omega)
    have m : eye f v j=eye f t h := (g.2 0 (by omega)).symm.trans n
    refine .advance ?_ ?_
    · intro d c l
      exact ⟨Nat.le_trans (l.2 _ _ x n).1 e.1,Nat.le_trans (l.2 _ _ y m).2 w⟩
    intro d c l
    obtain ⟨s,b⟩ := l.2 _ _ x n
    obtain ⟨r,k⟩ := l.2 _ _ y m
    apply ih _ (by have := l.1;have := e.1;omega)
    refine ⟨u-d,i-c,v-d,j-c,?_,?_,by omega,shift f e,shift f g⟩
    · unfold post;rw [Nat.sub_add_cancel s,Nat.sub_add_cancel b];exact ⟨x,n⟩
    unfold post;rw [Nat.sub_add_cancel r,Nat.sub_add_cancel k];exact ⟨y,m⟩

def charge (C : Pool) (q : K) (c : Nat) := ∃ i,C i c ∧ f i=q
def last (C : Pool) (q : K) := ∃ i,C 1 i ∧ f 1=q
-- A deterministic one-output probe, independent of the replacement.
-- Pay zero until a consistent old timer is down to its final tick.
def debit : Step K := fun C q d c => ¬zero C ∧ d=1 ∧
  (∃ j,charge f C q j) ∧
  ((last f C q ∧ Info.Least (charge f C q) c) ∨ (¬last f C q ∧ c=0))

theorem valid : Valid (eye f) (debit f) := by
  constructor
  · rintro C q _ c ⟨b,rfl,_,z⟩
    refine ⟨Nat.le_refl _,?_⟩
    intro i j w a
    refine ⟨Nat.pos_of_ne_zero (fun e => b ⟨j,e ▸ w⟩),?_⟩
    rcases z with ⟨_,h⟩|⟨_,rfl⟩
    · exact h.2 j ⟨i,w,a⟩
    exact Nat.zero_le _
  intro C t h m a
  have e : ∃ j,charge f C (eye f t h) j := ⟨h,t,m,rfl⟩
  by_cases q : last f C (eye f t h)
  · obtain ⟨i,b⟩ := Info.attain _ e
    exact ⟨1,i,a,rfl,e,.inl ⟨q,b⟩⟩
  exact ⟨1,0,a,rfl,e,.inr ⟨q,rfl⟩⟩

theorem deterministic (P : Y → Belief V) :
    (probe (eye f) P (debit f)).unique := by
  rintro x q a ⟨⟩ _ _ c ⟨⟩ _ _ c' ⟨⟨_,rfl,_,h⟩,rfl⟩ ⟨⟨_,rfl,_,g⟩,rfl⟩
  have w : c=c' := by
    rcases h with ⟨b,l⟩|⟨b,l⟩ <;> rcases g with ⟨d,r⟩|⟨d,r⟩
    · exact Nat.le_antisymm (l.2 _ r.1) (r.2 _ l.1)
    · exact False.elim (d b)
    · exact False.elim (b d)
    · exact l.trans r.symm
  subst c';exact ⟨rfl,rfl,rfl,rfl⟩

theorem bump {u v} (h : embeds f u v) (z : f (u+1)=f (v+1)) :
    embeds f (u+1) (v+1) := by
  refine ⟨Nat.succ_le_succ h.1,?_⟩
  intro i e
  cases i with
  | zero => exact z
  | succ i => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub];exact h.2 _ (by omega)

theorem reads (P : Y → Belief V) {p x t h}
    (k : (probe (eye f) P (debit f)).Safe (eye f) p x t h)
    (on : ¬(probe (eye f) P (debit f)).quiet x) :
    pair f (current P x (p [])) t h := by
  induction k with
  | rest z => exact False.elim (on z)
  | @play p s t h live l costs _ ih =>
    let C := current P s (p [])
    obtain ⟨o,_,d,c,l,rfl⟩ := l
    have z := costs o _ d c ⟨l,rfl⟩
    obtain ⟨b,rfl,ex,q⟩ := l
    obtain ⟨_,_,u,w⟩ := z
    cases t with
    | zero => omega
    | succ t =>
      rcases q with ⟨⟨i,a,e⟩,⟨⟨v,m,j⟩,r⟩⟩|⟨n,rfl⟩
      · have vo : 0<v := Nat.pos_of_ne_zero (fun z => b ⟨c,z ▸ m⟩)
        obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt vo)
        exact ⟨1,i,v+1,c,a,m,w,bump f ⟨Nat.zero_le _,by simp⟩ e,
          bump f ⟨Nat.zero_le _,by simp⟩ (e.trans j.symm)⟩
      have l : debit f C (eye f (t+1) h) 1 0 := ⟨b,rfl,ex,.inr ⟨n,rfl⟩⟩
      have no : ¬zero (post (eye f) C (eye f (t+1) h) 1 0) := by
        rintro ⟨i,a,m⟩
        exact n ⟨i,a,m⟩
      obtain ⟨a,i,v,j,⟨d,g⟩,⟨r,k⟩,hh,y,m⟩ := ih o _ 1 0 ⟨l,rfl⟩ no
      exact ⟨a+1,i,v+1,j,d,r,hh,bump f y g,bump f m (g.trans k.symm)⟩

theorem characterization (P Q : Y → Belief V) :
    order (eye f) P Q ↔ ∀ z,∃ y,∀ v,Q z v →
      forced P v.s ∨ pair f (slice P y v.s) v.ticks v.harm := by
  constructor
  · intro h z
    obtain ⟨p,a⟩ := sufficesFor _ _ _ h _ _ _ _ _ (oldPass _ P (valid f)) z
    refine ⟨p [],?_⟩
    intro v l
    by_cases b : forced P v.s
    · exact .inl b
    exact .inr (reads f P (a v l) b)
  rintro h z
  obtain ⟨y,g⟩ := h z
  exact ⟨y,fun v b => (g v b).imp_right (fromPair f)⟩
end Meter.Clock
