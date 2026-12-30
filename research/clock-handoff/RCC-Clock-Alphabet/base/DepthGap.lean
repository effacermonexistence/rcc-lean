import Borders
namespace Meter.Depth
open Drain Drain.Machine Clock

variable {K W A O : Type}
-- This bound counts active transactions, not elapsed time. It is
-- imposed ONLY on the successful reference execution, including all
-- outcomes of the chosen controller, not on the rejecting experiment.
def short (M : Device K W A O) (k : Eye K) :
    Nat → Controller O A → W → Nat → Nat → Prop
  | 0,_,s,_,_ => M.quiet s
  | n+1,p,s,t,h => ¬M.quiet s → ∀ z x d c,M.fire s (k t h) (p []) z x d c →
      short M k n (tail p z) x (t-d) (h-c)

theorem paid (M : Device K W A O) (k : Eye K) {p s t h}
    (v : M.Safe k p s t h) (n) (u : t≤n) : short M k n p s t h := by
  induction v generalizing n with
  | rest q =>
    cases n with
    | zero => exact q
    | succ n => exact fun z => False.elim (z q)
  | @play p s t h _ l r _ ih =>
    cases n with
    | zero =>
      obtain ⟨_,_,_,_,e⟩ := l
      obtain ⟨_,a,b,_⟩ := r _ _ _ _ e;omega
    | succ n =>
      intro _ z x d c e
      obtain ⟨_,a,b,_⟩ := r _ _ _ _ e
      exact ih _ _ _ _ e _ (by omega)

def old (n : Nat) (_ : Unit) : Belief Unit :=
  fun u => 1≤u.ticks ∧ u.ticks≤n ∧ u.harm=0

def shallow (M : Device K W A O) (k : Eye K) (s : W) (n d : Nat) :=
  ∃ p,∀ i,1≤i → i≤n → M.Safe k p s i 0 ∧ short M k d p s i 0
def separates (k : Eye K) (n d : Nat) :=
  ∃ (S B C : Type) (M : Device K S B C) (s : S),
    M.unique ∧ shallow M k s n d ∧ ¬∃ p,M.Safe k p s (n+1) 0

section
variable (M : Device Bool W A O)
theorem bound (d : Nat) (p : Controller O A) (s : W)
    (l : ∀ i,1≤i → i≤d+1 →
      M.Safe (eye lastBit) p s i 0 ∧ short M (eye lastBit) d p s i 0)
    (t) (big : d+1<t) : M.Safe (eye lastBit) p s t 0 := by
  induction d generalizing p s t with
  | zero =>
    obtain ⟨a,b⟩ := l 1 (Nat.le_refl _) (Nat.le_refl _)
    exact .rest b (M.off _ a b)
  | succ d ih =>
    by_cases q : M.quiet s
    · exact .rest q (M.off _ (l 1 (by omega) (by omega)).1 q)
    have aux (i) (a : 1<i) (b : i≤d+2) :
        (∃ z x m c,M.fire s false (p []) z x m c) ∧
        ∀ z x m c,M.fire s false (p []) z x m c →
        (M.allow s false (p []) z x ∧ 0<m ∧ m≤i ∧ c≤0) ∧
        M.Safe (eye lastBit) (tail p z) x (i-m) (0-c) ∧
        short M (eye lastBit) d (tail p z) x (i-m) (0-c) := by
      obtain ⟨w,r⟩ := l i (by omega) b
      have e : eye lastBit i 0=false := by simp [eye,lastBit,show i≠1 by omega]
      cases w with
      | rest h => exact False.elim (q h)
      | play _ u k j =>
        rw [←e]
        exact ⟨u,fun z x m c h => ⟨k z x m c h,j z x m c h,r q z x m c h⟩⟩
    have atTwo := aux 2 (by omega) (by omega)
    have e : eye lastBit t 0=false := by simp [eye,lastBit,show t≠1 by omega]
    refine .play q (by rw [e];exact atTwo.1) ?_ ?_
    · rw [e]
      intro z x m c h
      obtain ⟨a,b,l,r⟩ := (atTwo.2 _ _ _ _ h).1
      exact ⟨a,b,by omega,r⟩
    intro z x m c h;rw [e] at h
    obtain ⟨⟨_,a,b,_⟩,w,_⟩ := atTwo.2 _ _ _ _ h
    by_cases u : m=2
    · subst m
      have y := M.expired _ w
      exact .rest y.1 y.2
    have u : m=1 := by omega
    subst m
    rw [Nat.zero_sub]
    apply ih _ _ _ _ (by omega)
    intro i y k
    have z₀ := ((aux (i+1) (by omega) (by omega)).2 z x 1 c h).2
    simpa only [Nat.add_sub_cancel,Nat.zero_sub] using z₀
end

theorem hard (n d) (lt : d<n) {M : Device Bool W A O} (s : W)
    (l : shallow M (eye lastBit) s n d) :
    ∃ p,M.Safe (eye lastBit) p s (n+1) 0 := by
  obtain ⟨p,u⟩ := l
  exact ⟨p,bound M d p s (fun i a b => u i a (by omega)) _ (by omega)⟩

theorem exactBit (n d : Nat) :
    separates (eye lastBit) n d ↔ n≤d := by
  constructor
  · rintro ⟨_,_,_,_,s,_,h,b⟩
    exact Nat.le_of_not_gt (fun x => b (hard _ _ x _ h))
  intro a
  let m := probe (eye lastBit) (old n) (debit lastBit)
  obtain ⟨r,w⟩ := oldPass _ (old n) (valid lastBit) ()
  refine ⟨_,_,_,m,.inl (),deterministic _ _,⟨r,?_⟩,?_⟩
  · intro i l k
    have u := w ⟨(),i,0⟩ ⟨l,k,rfl⟩
    exact ⟨u,paid _ _ u d (Nat.le_trans k a)⟩
  rintro ⟨p,v⟩
  have on : ¬m.quiet (.inl ()) := by
    rintro ⟨_,_,b,_⟩; exact Nat.not_succ_le_zero _ b
  obtain ⟨i,b,j,c,⟨l,u,_⟩,_,_,h,_⟩ := reads lastBit (old n) v on
  change 1≤i at l;change i≤n at u
  have e := h.2 (i-1) (by omega)
  change lastBit (i-(i-1))=lastBit (n+1-(i-1)) at e
  rw [show i-(i-1)=1 by omega] at e
  simp [lastBit,show n+1-(i-1)≠1 by omega] at e

def direct (n : Nat) : Device Nat Bool Unit Unit where
  quiet s := s=false
  secured _ := True
  fire s i _ _ x m c := s=true ∧ i≤n ∧ x=false ∧ m=1 ∧ c=0
  allow _ _ _ _ _ := True
theorem oneRead (n : Nat) : separates (eye id) n 1 := by
  refine ⟨_,_,_,direct n,true,?_,⟨fun _ => (),?_⟩,?_⟩
  · rintro _ _ _ ⟨⟩ _ _ _ ⟨⟩ _ _ _ ⟨_,_,rfl,rfl,rfl⟩ ⟨_,_,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro i a b
    constructor
    · refine .play (by simp [direct]) ⟨(),false,1,0,rfl,b,rfl,rfl,rfl⟩ ?_ ?_
      · rintro _ _ _ _ ⟨_,_,rfl,rfl,rfl⟩;exact ⟨trivial,by decide,a,Nat.zero_le _⟩
      rintro _ _ _ _ ⟨_,_,rfl,rfl,rfl⟩;exact .rest rfl trivial
    rintro _ _ _ _ _ ⟨_,_,rfl,rfl,rfl⟩;exact rfl
  rintro ⟨p,b⟩
  cases b with
  | rest h => cases h
  | play _ live =>
    obtain ⟨_,_,_,_,_,a,_⟩ := live;exact Nat.not_succ_le_self _ a
end Meter.Depth
