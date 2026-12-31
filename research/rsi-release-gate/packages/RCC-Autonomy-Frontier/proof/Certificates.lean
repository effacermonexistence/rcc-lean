import Rights
import Controller
import Coalitions
namespace Assurance
variable {W P Z I : Type}
def compatible (ok : W → P → Prop) (A : W → Prop) :=
  ∃ p,∀ w,A w → ok w p
def cover (F : (W → Prop) → Prop) (A : W → Prop) (signal : W → Z → Prop) :=
  ∀ z,F (fun w => A w ∧ signal w z)
def closedDown (F : (W → Prop) → Prop) :=
  ∀ A B : W → Prop,(∀ x,A x → B x) → F B → F A

theorem downward (ok : W → P → Prop) : closedDown (compatible ok) := by
  rintro A B h ⟨p,b⟩;exact ⟨p,fun x e => b x (h x e)⟩
theorem policy (ok : W → P → Prop) (A : W → Prop) (obs : W → Z → Prop) :
    cover (compatible ok) A obs ↔ ∃ k : Z → P,∀ w z,A w → obs w z → ok w (k z) := by
  constructor
  · intro h;exact ⟨fun z => (h z).choose,fun w z a t => (h z).choose_spec w ⟨a,t⟩⟩
  rintro ⟨k,t⟩ z;exact ⟨k z,fun w v => t w z v.1 v.2⟩

-- General correlated, state-dependent evidence, including common-mode failures.
theorem exclusion {F : (W → Prop) → Prop} (h : closedDown F)
    (A : W → Prop) (obs : W → Z → Prop) :
    cover F A obs ↔ ∀ B : W → Prop,(∀ x,B x → A x) → ¬F B →
      ∀ z,∃ x,B x ∧ ¬obs x z := by
  classical
  constructor
  · intro t B u e z
    apply Classical.byContradiction
    intro n
    exact e (h B _ (fun x b => ⟨u _ b,Classical.byContradiction
      (fun k => n ⟨x,b,k⟩)⟩) (t z))
  intro t z
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,a,b⟩ := t _ (fun _ h => h.1) bad z
  exact b a.2

-- For an exact history profile, the test is pairwise. Common reports
-- are allowed precisely for profiles with identical protected behavior.
open HistoryLaw
variable {S Q U E D V J C O : Type}
theorem pairCut [Nonempty D] (g : Plant S Q U E D V J C O) (r : W → Ref U J)
    (enable : ∀ w,∃ p,serves g p (r w)) (base : W → Z)
    (sensor : W → I → Bool) (use : I → Bool) (bad : W → (I → Bool) → Prop)
    (existsBad : ∀ w,∃ f,bad w f) :
    deploy g r (fun w (y : Z × (I → Bool)) =>
        base w=y.1 ∧ ∃ f,bad w f ∧ Fits use f (sensor w) y.2) ↔
    ∀ w v f k,base w=base v → bad w f → bad v k → r w≠r v →
    ∃ i,use i=true ∧ f i=false ∧ k i=false ∧ sensor w i≠sensor v i := by
  classical
  have reports (w : W) : ∃ y : Z × (I → Bool),base w=y.1 ∧
      ∃ f,bad w f ∧ Fits use f (sensor w) y.2 := by
    obtain ⟨f,h⟩ := existsBad w
    exact ⟨(base w,sensor w),rfl,f,h,fun _ _ _ => rfl⟩
  rw [deployIff _ _ _ reports,and_iff_right enable]
  constructor
  · intro h w v f k eq a b ne
    apply Classical.byContradiction
    intro no
    obtain ⟨z,x,y⟩ := (overlap use f k (sensor w) (sensor v)).mpr
      (fun i u t m => Classical.byContradiction (fun d => no ⟨i,u,t,m,d⟩))
    exact ne (h w v (base v,z) ⟨eq,f,a,x⟩ ⟨rfl,k,b,y⟩)
  rintro h w v y ⟨eq,f,a,x⟩ ⟨ef,k,b,z⟩
  apply Classical.byContradiction
  intro d
  obtain ⟨i,u,t,m,ne⟩ := h _ _ _ _ (eq.trans ef.symm) a b d
  exact ne ((x i u t).symm.trans (z i u m))

-- A raw packet may be anything that agrees on at least one coordinate.
-- With n>0, this is exactly n-1 arbitrary flips, identities unknown.
abbrev Word (n : Nat) := Fin n → Bool
def one {n : Nat} (c : W → Word n) (w : W) (z : Word n) := ∃ i,c w i=z i
def polychrome (F : (W → Prop) → Prop) (A : W → Prop) (c : W → Z) :=
  ∀ B : W → Prop,(∀ x,B x → A x) → ¬F B → ∀ y,∃ x,B x ∧ c x=y

theorem missing {n : Nat} (c : W → Word n) (w : W) (z : Word n) :
    ¬one c w z ↔ c w=fun i => !(z i) := by
  constructor
  · intro h;funext i
    have d : c w i≠z i := fun e => h ⟨i,e⟩
    cases a : c w i <;> cases b : z i <;> simp_all
  rintro e ⟨i,k⟩
  have d := congrFun e i
  rw [k] at d
  cases b : z i <;> rw [b] at d <;> contradiction

theorem colors {n : Nat} {F : (W → Prop) → Prop} (h : closedDown F)
    (A : W → Prop) (c : W → Word n) :
    cover F A (one c) ↔ polychrome F A c := by
  rw [exclusion h]
  constructor
  · intro r B u b y
    obtain ⟨x,p,q⟩ := r B u b (fun i => !(y i))
    exact ⟨x,p,by simpa using (missing c x _).mp q⟩
  intro r B u b y
  obtain ⟨x,p,q⟩ := r B u b (fun i => !(y i))
  exact ⟨x,p,(missing ..).mpr q⟩

theorem ambiguity {n : Nat} (p : 2≤n) (c : W → Word n) (x y : W) :
    ∃ z,one c x z ∧ one c y z := by
  let z : Word n := fun i => if i.val=0 then c x i else c y i
  exact ⟨z,⟨⟨0,by omega⟩,rfl⟩,⟨⟨1,by omega⟩,rfl⟩⟩

theorem noExact {n : Nat} (p : 2≤n) (c : W → Word n) (t : W → Z) (x y : W)
    (ne : t x≠t y) : ¬Evidence.recover (one c) t := by
  obtain ⟨z,a,b⟩ := ambiguity p c x y
  rintro ⟨d,h⟩;exact ne ((h _ _ a).symm.trans (h _ _ b))

-- A sound HOLD is not the same thing as guaranteed eventual authorization.
theorem noGrant {n : Nat} (p : 2≤n) (c : W → Word n) (free : W → Prop)
    (x y : W) (a : free x) (b : ¬free y) (grant : Word n → Prop)
    (safe : Consent.sound (one c) free grant) :
    ∃ z,one c x z ∧ free x ∧ ¬grant z := by
  obtain ⟨z,e,f⟩ := ambiguity p c x y
  exact ⟨z,e,a,Consent.forcedHold _ _ _ safe _ _ f b⟩
end Assurance
