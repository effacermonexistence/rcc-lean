import Causal
namespace Review
variable {W I B E : Type}
structure Model (W I B E : Type) where
  good : W → Prop
  obs : W → E
  code : W → I → B
  allow : W → (I → Prop) → Prop

namespace Model
variable (m : Model W I B E)
def Can (w : W) (r : I → B) := ∃ F, m.allow w F ∧ ∀ i, ¬ F i → r i = m.code w i
def Sound (g : E → (I → B) → Prop) := ∀ w r, m.Can w r → g (m.obs w) r → m.good w
def Complete (g : E → (I → B) → Prop) := ∀ w r, m.Can w r → m.good w → g (m.obs w) r
def must (e : E) (r : I → B) := ∀ w, m.obs w = e → m.Can w r → m.good w
def Exact := ∃ g, m.Sound g ∧ m.Complete g
theorem safe : m.Sound m.must := fun w _ h a => a w rfl h
theorem maximal {g} (h : m.Sound g) (e r) (a : g e r) : m.must e r := by
  intro w hw c
  exact h w r c (hw.symm ▸ a)
def Clash (w v : W) := ∃ F H, m.allow w F ∧ m.allow v H ∧
    ∀ i, ¬ F i → ¬ H i → m.code w i = m.code v i
theorem overlap (w v) : m.Clash w v ↔ ∃ r, m.Can w r ∧ m.Can v r := by
  classical
  constructor
  · rintro ⟨F,H,h,k,c⟩
    refine ⟨fun i => if F i then m.code v i else m.code w i,
      ⟨F,h,fun i a => if_neg a⟩, H,k,?_⟩
    intro i b
    by_cases a : F i
    · exact if_pos a
    · exact (if_neg a).trans (c i a b)
  · rintro ⟨r,⟨F,h,a⟩,H,k,b⟩
    exact ⟨F,H,h,k,fun i x y => (a i x).symm.trans (b i y)⟩
theorem criterion : m.Exact ↔ ∀ w v, m.good w → ¬ m.good v → m.obs w = m.obs v → ¬ m.Clash w v := by
  constructor
  · rintro ⟨g,s,c⟩ w v hw hv e k
    obtain ⟨r,a,b⟩ := (m.overlap w v).mp k
    exact hv (s v r b (e ▸ c w r a hw))
  · intro h
    refine ⟨m.must,m.safe,?_⟩
    intro w r a hw v e b
    exact Classical.byContradiction fun hv => h w v hw hv e.symm ((m.overlap w v).mpr ⟨r,a,b⟩)
def augment {J T : Type} (test : W → J → T) (pick : J → Prop) :
    Model W I B (E × (Subtype pick → T)) :=
  ⟨m.good,fun w => (m.obs w,fun j => test w j.val),m.code,m.allow⟩
theorem audits {J T : Type} (test : W → J → T) (pick : J → Prop) :
    (m.augment test pick).Exact ↔ ∀ w v, m.good w → ¬m.good v →
    m.obs w = m.obs v → m.Clash w v → ∃ j, pick j ∧ test w j ≠ test v j := by
  rw [criterion]
  constructor
  · intro h w v a b e k
    apply Classical.byContradiction
    intro z
    apply h w v a b _ k
    apply Prod.ext e
    exact funext fun j => Classical.byContradiction fun ne => z ⟨j.val,j.property,ne⟩
  · intro h w v a b e k
    obtain ⟨j,p,n⟩ := h w v a b (congrArg Prod.fst e) k
    exact n (congrFun (congrArg Prod.snd e) ⟨j,p⟩)
theorem silent {g} (h : m.Sound g) (w v : W) (bad : ¬m.good v)
    (e : m.obs w = m.obs v) (k : m.Clash w v) :
    ∃ r, m.Can w r ∧ ¬g (m.obs w) r := by
  obtain ⟨r,a,b⟩ := (m.overlap w v).mp k
  exact ⟨r,a,fun yes => bad (h v r b (e ▸ yes))⟩
end Model

-- Round i uses only witness i. Other outputs convey no evidence.
def panel (mobile : Bool) : Model Bool (Fin 3) Bool Unit :=
  ⟨fun w => w = true,fun _ => (),fun w _ => w,
    fun _ F => mobile = true ∨ ∃ j, ∀ i, F i → i = j⟩
def majority (_ : Unit) (r : Fin 3 → Bool) : Prop :=
  (r 0 && r 1 || r 0 && r 2 || r 1 && r 2) = true
theorem fixed : (panel false).Exact := by
  have aux : ∀ (w : Bool) (r : Fin 3 → Bool) (j : Fin 3),
      (∀ i, i ≠ j → r i = w) → (majority () r ↔ w = true) := by
    intro w r j h
    have u := h 0
    have v := h 1
    have z := h 2
    unfold majority
    revert u v z
    generalize r 0 = x
    generalize r 1 = y
    generalize r 2 = t
    clear h r
    revert x y t w j
    decide
  have eqv : ∀ w r, (panel false).Can w r → (majority () r ↔ w = true) := by
    rintro w r ⟨F,h,c⟩
    rcases h with nope | ⟨j,k⟩
    · cases nope
    · exact aux w r j fun i n => c i fun f => n (k i f)
  exact ⟨majority,fun w r c => (eqv w r c).mp,fun w r c => (eqv w r c).mpr⟩
theorem mobileFails : ¬(panel true).Exact := by
  intro h
  exact (panel true).criterion.mp h true false rfl (by change ¬ (false = true); decide) rfl
    ⟨fun _ => True,fun _ => True,Or.inl rfl,Or.inl rfl,fun _ n _ => (n trivial).elim⟩
theorem totalCapture (m : Model W I B E) (v : W) (bad : ¬m.good v)
    (all : m.allow v (fun _ => True)) {g} (h : m.Sound g) (r) : ¬g (m.obs v) r :=
  fun a => bad (h v r ⟨_,all,fun _ n => (n trivial).elim⟩ a)
#print axioms Model.safe
#print axioms Model.maximal
#print axioms Model.overlap
#print axioms Model.criterion
#print axioms Model.audits
#print axioms Model.silent
#print axioms fixed
#print axioms mobileFails
#print axioms totalCapture
end Review

namespace Review
open RCCGeneral
variable {S A O W I B E : Type}
-- s contains the public history, including the current proposed change.
structure Process (S A O W I B E : Type) where
  model : S → Model W I B E
  seen : S → E
  reports : S → I → B
  deploy : A → Prop
  possible : S → A → O → Prop
  next : S → A → O → S
namespace Process
variable (d : Process S A O W I B E)
def Fits (s : S) (w : W) :=
  (d.model s).obs w = d.seen s ∧ (d.model s).Can w (d.reports s)
def game : Game S A O where
  safe := fun s a => d.deploy a → (∃ w, d.Fits s w) ∧
    (d.model s).must (d.seen s) (d.reports s)
  possible := d.possible
  next := d.next
  gain := fun _ a _ => d.deploy a
theorem deployed {M} (p : Policy d.game M) (x : M) (w : W)
    (f : d.Fits (p.view x) w) (a : d.deploy (p.act x)) :
    (d.model (p.view x)).good w := (p.legal x a).2 w f.1 f.2
theorem progress (s : S) :
    (∃ (M : Type) (p : Policy d.game M) (x : M), p.view x = s ∧ ¬∃ f, Silent p f)
    ↔ Region d.game s := perpetual d.game s
-- In a trap every state still admits a bad explanation. For every viable
-- nondeployment, some response keeps the controller inside the trap.
theorem trap (T : S → Prop)
    (bad : ∀ s, T s → ∃ w, d.Fits s w ∧ ¬(d.model s).good w)
    (stay : ∀ s a, T s → ¬d.deploy a → (∃ o, d.possible s a o) →
      ∃ o, d.possible s a o ∧ T (d.next s a o))
    (s : S) (t : T s) : ¬Region d.game s := by
  rintro ⟨Z,z,h⟩
  obtain ⟨p⟩ := h s z
  clear z h
  induction p with
  | @step s a ok live hit rest ih =>
    obtain ⟨w,f,b⟩ := bad s t
    have n : ¬d.deploy a := fun yes => b ((ok yes).2 w f.1 f.2)
    obtain ⟨o,k,u⟩ := stay s a t n live
    exact ih o k n u
end Process
#print axioms Process.deployed
#print axioms Process.progress
#print axioms Process.trap
end Review
namespace Review
-- Exactly one useful coordinate per time, identity = time.
theorem rotating (F : Fin 3 → Prop) :
    ∃ mask : Fin 3 → Fin 3 → Prop,
      (∀ t i j, mask t i → mask t j → i = j) ∧ (∀ t, mask t t ↔ F t) :=
  ⟨fun t i => F t ∧ i = t,fun _ _ _ a b => a.2.trans b.2.symm,
    fun _ => ⟨fun a => a.1,fun a => ⟨a,rfl⟩⟩⟩
-- If the trusted observation is identical, even unanimous positive reports
-- force rejection in the rotating example.
theorem unanimous {g} (h : (panel true).Sound g) :
    ¬g () (fun _ => true) :=
  totalCapture (panel true) false (by change ¬(false = true); decide)
    (Or.inl rfl) h _
-- Guard against a bypass outside the trusted checker.
theorem bypass {W R : Type} (good : W → Prop) (allowed executed : W → R → Prop)
    (w : W) (r : R) (b : ¬good w) (a : allowed w r) (e : executed w r) :
    ¬(∀ v x, allowed v x → executed v x → good v) := fun h => b (h w r a e)
#print axioms rotating
#print axioms unanimous
#print axioms bypass
end Review
