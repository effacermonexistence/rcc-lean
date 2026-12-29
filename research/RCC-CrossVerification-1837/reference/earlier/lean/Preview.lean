import VInterface
namespace Challenge.Preview
open RCC17 (Path blank)
open RCC16 (Stream)
open RCC18.Raw (Sent radix)
open RCC14.Deadline (oddFan)
variable {K M L : Nat} {c : Stream}

def same (x y : Path) (t L : Nat) := ∀ i, t≤i → i<t+L → x i=y i
abbrev Decoder (c : Stream) (M : Nat) :=
  (t : Nat) → Fin M → Fin (radix c t) → Fin (oddFan t) × Fin M
def Exact (c : Stream) (K M L : Nat) :=
  ∃ (q : Nat → Path → Fin M) (s : Path → Sent c) (r : Fin K → Fin M) (D : Decoder c M),
   (∀ x, ∃ j, r j=q 0 x) ∧
   (∀ t x, D t (q t x) (s x t) = (x t, q (t+1) x)) ∧
   (∀ t x y, same x y 0 (t+L) → q t x=q t y) ∧
   (∀ t x y, same x y 0 (t+1+L) → s x t=s y t)
abbrev Cells (M : Nat) := Nat → Fin M → Path → Prop
def Goal (S : Cells M) (D : Decoder c M) (t) (q) (x : Path) (j) :=
  (D t q j).1=x t ∧ S (t+1) (D t q j).2 x
def Layers (c : Stream) (K M L : Nat) :=
  ∃ (S : Cells M) (r : Fin K → Fin M) (D : Decoder c M),
    (∀ t q x y, same x y t L → S t q x → S t q y) ∧
    (∀ x, ∃ j, S 0 (r j) x) ∧
    (∀ t q x, S t q x → ∃ j, Goal S D t q x j)
theorem forward : Exact c K M L → Layers c K M L := by
  rintro ⟨q,s,r,D,h0,step,f,_⟩
  let S : Cells M := fun t a x => ∃ y, q t y=a ∧ same y x t L
  refine ⟨S,r,D,?_,?_,?_⟩
  · rintro t a x z e ⟨y,p,u⟩
    exact ⟨y,p,fun i l b => (u i l b).trans (e i l b)⟩
  · intro x
    obtain ⟨j,e⟩ := h0 x
    exact ⟨j,x,e.symm,fun _ _ _ => rfl⟩
  · rintro t a x ⟨y,p,u⟩
    let z : Path := fun i => if i<t then y i else x i
    have prior : q t z=a := by
      rw [←p]
      apply f
      intro i _ b
      unfold z; split
      · rfl
      · exact (u i (by omega) (by omega)).symm
    refine ⟨s z t,?_⟩
    unfold Goal
    rw [←prior,step]
    exact ⟨by simp [z],z,rfl,fun i l _ => by simp [z,show ¬i<t by omega]⟩

noncomputable def pick {α : Type} (p : α → Prop) (ok : ∃ a,p a) := Classical.choose ok
theorem hit {α : Type} (p : α → Prop) (ok : ∃ a,p a) : p (pick p ok) :=
  Classical.choose_spec ok

theorem congrArgDepPick {α : Type} {p r : α → Prop} (e : p=r) (h : ∃ a,p a) (g : ∃ a,r a) :
    pick p h=pick r g := by subst r;rfl

theorem backward : Layers c K M L → Exact c K M L := by
  rintro ⟨S,r,D,locality,init,step⟩
  let first := fun x => pick (fun j => S 0 (r j) x) (init x)
  let domain := fun t x => {q : Fin M // S t q x}
  let send := fun t x (q : domain t x) =>
    pick (Goal S D t q.val x) (step t q.val x q.property)
  have choose (t x) (q : domain t x) : Goal S D t q.val x (send t x q) :=
    hit _ _
  let state := fun (t : Nat) (x : Path) => Nat.rec (motive:=fun i => domain i x)
    ⟨r (first x), hit (fun j => S 0 (r j) x) (init x)⟩
    (fun i a => ⟨(D i a.val (send i x a)).2,(choose i x a).2⟩) t
  let q := fun t x => (state t x).val
  let s : Path → Sent c := fun x t => send t x (state t x)
  have dist (t) (a) (x y) (p : same x y t L) : S t a x ↔ S t a y :=
    ⟨locality t a x y p,locality t a y x (fun i l b => (p i l b).symm)⟩
  have one (t x y) (e : q t x=q t y) (p : same x y 0 (t+1+L)) : s x t=s y t := by
    have eq : Goal S D t (q t x) x=Goal S D t (q t y) y := by
      rw [e]
      funext j;apply propext;unfold Goal
      rw [p t (by omega) (by omega),dist (t+1) _ x y (fun i _ b => p i (by omega) (by omega))]
    exact congrArgDepPick eq _ _
  have localQ (t x y) (p : same x y 0 (t+L)) : q t x=q t y := by
    induction t with
    | zero =>
      have eq : (fun j => S 0 (r j) x)=(fun j => S 0 (r j) y) :=
        funext fun j => propext (dist 0 _ x y (by simpa using p))
      exact congrArg r (congrArgDepPick eq (init x) (init y))
    | succ t ih =>
      have eq := ih (fun i l b => p i l (by omega))
      change (D t (q t x) (s x t)).2=(D t (q t y) (s y t)).2
      rw [one t x y eq p,eq]
  refine ⟨q,s,r,D,fun x => ⟨first x,rfl⟩,fun t x => Prod.ext (choose t x (state t x)).1 rfl,
    localQ,fun t x y h => one t x y (localQ t x y (fun i l b => h i l (by omega))) h⟩
theorem exactLayers : Exact c K M L ↔ Layers c K M L := ⟨forward,backward⟩
end Challenge.Preview

#print axioms Challenge.Preview.forward
#print axioms Challenge.Preview.hit
#print axioms Challenge.Preview.congrArgDepPick
#print axioms Challenge.Preview.backward
#print axioms Challenge.Preview.exactLayers
