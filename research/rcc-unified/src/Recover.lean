import UCB
import Agency
import Reality
namespace Recover
open UCB
variable {W S V A E : Type}
def real (p : Reality.Plant W S V A E) (D : W → Prop) (b : Bool) (f : V → A) :
    Game (W × S) Empty where
 seed x := D x.1 ∧ p.initial x.1 x.2
 ok x := (b = true → ∃ e t, p.step x.1 x.2 (f (p.view x.1 x.2)) e t) ∧
    ∀ e t,p.step x.1 x.2 (f (p.view x.1 x.2)) e t → p.permit x.1 x.2 e t
 edge x y := ∃ e, p.step x.1 x.2 (f (p.view x.1 x.2)) e y.2 ∧ y.1=x.1
 wait k := nomatch k
 sub k := nomatch k

theorem reality (p : Reality.Plant W S V A E) (D : W → Prop) (b : Bool) (f : V → A) :
 cert (real p D b f) ↔ ∀ w,D w → Reality.Safe p f w ∧ (b=true → Reality.Live p f w) := by
 rw [← boundary]
 constructor
 · intro h w d
   have lift (s) (r : Reality.Reach p f w s) : Reach (real p D b f) (w,s) := by
     induction r with
     | root i => exact .start ⟨d,i⟩
     | next _ e ih => exact .more ih ⟨_,e,rfl⟩
   exact ⟨fun s r => (h.1 _ (lift s r)).2,fun a s r => (h.1 _ (lift s r)).1 a⟩
 · intro h
   refine ⟨?_,fun k => nomatch k⟩
   intro x r
   have u : D x.1 ∧ Reality.Reach p f x.1 x.2 := by
     induction r with
     | start i => exact ⟨i.1,.root i.2⟩
     | more _ e ih =>
       obtain ⟨a,z,q⟩ := e
       rw [q]
       exact ⟨ih.1,.next ih.2 z⟩
   exact ⟨fun a => (h _ u.1).2 a _ u.2,(h _ u.1).1 _ u.2⟩

section
open Agency
variable {H Q U D J C O : Type}
variable (g : Model S H Q U A D V J C O) (p : V → D)
def human : Game (State S H Q) Unit where
 seed := g.init
 ok x := ∀ u,good g x u (p (g.view x.real u))
 edge x y := ∃ u a j o s,g.trans x.real u a (p (g.view x.real u)) j o s ∧ y=update g x u o s
 wait _ := pending g p
 sub _ _ _ h := by
   obtain ⟨u,a,j,o,s,r,_,e⟩ := h
   exact ⟨u,a,j,o,s,r,e⟩

theorem humanReach (x) : UCB.Reach (human g p) x ↔ Agency.Reach g p x := by
 constructor
 · intro r
   induction r with
   | start i => exact .initial i
   | more _ e ih =>
     obtain ⟨u,a,j,o,s,t,rfl⟩ := e
     exact .advance ih t
 · intro r
   induction r with
   | initial i => exact .start i
   | advance _ t ih => exact .more ih ⟨_,_,_,_,_,t,rfl⟩
theorem autonomy : cert (human g p) ↔ Agency.wins g p := by
 rw [← boundary]
 simp only [UCB.wins,humanReach,Agency.wins]
 exact ⟨fun h => ⟨h.1,h.2 ()⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
theorem synth : (∃ f,cert (human g f)) ↔ certificate g := by
 simp only [autonomy,synthesis]
end

section
open Moving
variable {I Z M : Type} (g : Moving.Plant W I V A Z) (p : Policy M I V A Z) (m : M) (B : W → Prop)
def mobile : Game (M × W) Unit where
 seed x := x.1=m ∧ B x.2
 ok x := admiss g 1 x.2 (p.choose x.1)
 edge := arc g p
 wait _ x y := askOnly p x ∧ arc g p x y
 sub _ _ _ h := h.2
theorem mobileReach (x) : UCB.Reach (mobile g p m B) x ↔ Seen g p m B x := by
 constructor
 · intro r
   induction r with
   | start i =>
     obtain ⟨e,t⟩ := i
     exact (show ∀ (x : M × W),x.1=m → B x.2 → Seen g p m B x from fun ⟨_,_⟩ a b => by cases a; exact .initial b) _ e t
   | more _ e ih => exact .more ih e
 · intro r
   induction r with
   | initial i => exact .start ⟨rfl,i⟩
   | more _ t ih => exact .more ih t

theorem moving : cert (mobile g p m B) ↔ recurring g p m B := by
 rw [← boundary]
 simp only [UCB.wins,mobileReach,recurring]
 exact ⟨fun h => ⟨h.1,h.2 ()⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
end
end Recover
