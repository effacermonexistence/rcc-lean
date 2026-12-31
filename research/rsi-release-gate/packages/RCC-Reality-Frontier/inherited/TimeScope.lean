import QueryBound
namespace TimeScope
open Assurance HistoryLaw Rights
variable {W Z S Q U A D V J C O : Type}

-- Before deciding, an experiment both emits z AND sends initial state w to u.
-- u can itself include the entire past and latent obligations.
def after (start : W → Prop) (query : W → Z → W → Prop) (z : Z) (u : W) :=
  ∃ w,start w ∧ query w z u
def preservable (start : W → Prop) (query : W → Z → W → Prop)
    (plant : W → Plant S Q U A D V J C O)
    (right : W → Agency.State S (List U) Q → U → J → Prop) :=
  (∀ w,start w → ∃ z u,query w z u) ∧
  ∃ k : Z → V → D,∀ w z u,start w → query w z u → respects (plant u) (right u) (k z)

-- The same observation-only policy is selected for every possible successor.
-- Invariants may depend on latent worlds; the deployed policy cannot.
theorem experiment (start : W → Prop) (query : W → Z → W → Prop)
    (plant : W → Plant S Q U A D V J C O)
    (right : W → Agency.State S (List U) Q → U → J → Prop) :
    preservable start query plant right ↔
      (∀ w,start w → ∃ z u,query w z u) ∧
      ∀ z,compatible (fun u p => respects (plant u) (right u) p) (after start query z) := by
  apply and_congr_right;intro _
  constructor
  · rintro ⟨k,h⟩ z
    refine ⟨k z,?_⟩
    rintro u ⟨w,a,b⟩;exact h w z u a b
  intro h
  exact ⟨fun z => (h z).choose,fun w z u a b => (h z).choose_spec u ⟨w,a,b⟩⟩

def worldRights (b : Bool) (x : Agency.State Unit (List (Option Bool)) Unit)
    (u : Option Bool) (j : Bool) := j=prefer b x.ref u
def test (unbound : Bool) (x z y : Bool) := z=x ∧ (unbound=true ∨ y=x)
def result (unbound : Bool) :=
  preservable (fun _ => True) (test unbound) (fun _ => toy) worldRights

theorem perfectButStale :
    Evidence.recover (fun x z => ∃ y,test true x z y) id ∧
    result false ∧ ¬result true := by
  refine ⟨⟨id,?_⟩,⟨fun w _ => ⟨w,w,rfl,.inr rfl⟩,fun z _ => z,?_⟩,?_⟩
  · rintro x z ⟨_,e,_⟩;exact e
  · rintro x z y _ ⟨ez,h⟩
    have t : y=x := h.resolve_left (by decide)
    subst z;subst y
    exact (exactSpecial _ _ (prefer x)).mpr (canFit x)
  rintro ⟨_,k,h⟩
  have both (y) := (exactSpecial toy (k false) (prefer y)).mp
    (h false false y trivial ⟨rfl,.inl rfl⟩)
  exact Bool.noConfusion (congrFun (congrFun (unique toy _ (both true) (both false)) []) none)

-- Two safe fixed configurations need not remain safe under unrestricted
-- switching: an unmodeled join between generations matters.
def Vstep (alternate : Bool) (s t : Nat) :=
  if alternate then (s=1 ∧ t=2) ∨ (s≠1 ∧ t=s)
  else t=1
inductive CanReach (allowed : Bool → Prop) : Nat → Prop
 | initial : CanReach allowed 0
 | change {s t a} : CanReach allowed s → allowed a → Vstep a s t → CanReach allowed t

theorem mixedPath :
   (∀ b s,CanReach (fun a => a=b) s → s≤1) ∧ CanReach (fun _ => True) 2 := by
  constructor
  · intro b s h
    suffices v : s≤1 ∧ (b=true → s=0) from v.1
    induction h with
    | initial => exact ⟨Nat.zero_le _,fun _ => rfl⟩
    | @change s t a h eq r ih =>
      change a=b at eq
      subst a
      cases b <;> simp [Vstep] at * <;> omega
  exact .change (s:=1) (a:=true) (.change (a:=false) .initial trivial rfl) trivial (.inl ⟨rfl,rfl⟩)
end TimeScope
