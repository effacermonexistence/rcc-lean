import UCB
namespace RefineUCB
open UCB
variable {S T K : Type} {g : Game S K} {m : Game T K}
-- g is concrete. A silent step can consume a finite implementation reserve.
structure Map (g : Game S K) (m : Game T K) where
 tag : S → T
 start : ∀ x,g.seed x → m.seed (tag x)
 reflect : ∀ x,Reach g x → m.ok (tag x) → g.ok x
 step : ∀ x y,Reach g x → g.edge x y → m.edge (tag x) (tag y) ∨ tag y=tag x
 rank : K → S → S → Prop
 wf : ∀ k,WellFounded (rank k)
 matchWait : ∀ k x y,Reach g x → g.wait k x y →
   m.wait k (tag x) (tag y) ∨ (tag y=tag x ∧ rank k y x)

variable (a : Map g m)
theorem lift (x) (r : Reach g x) : Reach m (a.tag x) := by
 induction r with
 | start i => exact .start (a.start _ i)
 | more u e ih =>
   rcases a.step _ _ u e with t|t
   · exact .more ih t
   · rw [t];exact ih

include a in
theorem transfer (h : cert m) : cert g := by
 obtain ⟨I,r,i,o,c,d⟩ := h
 have inv (x) (u : Reach m x) : I x := by
   induction u with
   | start j => exact i _ j
   | more _ e ih => exact c _ _ ih e
 let L := fun k => Prod.lex (α:=T) (β:=S) ⟨r k,(d k).1⟩ ⟨a.rank k,a.wf k⟩
 refine ⟨Reach g,fun k => InvImage (L k).rel (fun x => (a.tag x,x)),
  fun _ t => .start t,fun x u => a.reflect x u (o _ (inv _ (lift a x u))),
  fun _ _ u e => .more u e,fun k => ⟨InvImage.wf _ (L k).wf,?_⟩⟩
 intro x y u e
 change Prod.Lex (r k) (a.rank k) (a.tag y,y) (a.tag x,x)
 rcases a.matchWait k x y u e with v|⟨eq,t⟩
 · exact Prod.Lex.left _ _ ((d k).2 _ _ (inv _ (lift a x u)) v)
 · rw [eq];exact Prod.Lex.right _ t

theorem charged (c : S → S → Nat) (d : T → T → Nat) (b sl : Nat) (v : S → Nat)
 (first : ∀ x,g.seed x → v x ≤ sl)
 (account : ∀ x y,Reach g x → g.edge x y →
   (m.edge (a.tag x) (a.tag y) ∧ c x y + v y ≤ d (a.tag x) (a.tag y) + v x) ∨
   (a.tag y=a.tag x ∧ c x y + v y ≤ v x))
 (h : ∀ x n, Spend m d x n → n ≤ b) :
 ∀ x n,Spend g c x n → n ≤ b+sl := by
 obtain ⟨M,start,step⟩ := (reserve _ _ _).mp h
 apply (reserve _ _ _).mpr
 refine ⟨fun x => M (a.tag x) + v x,fun x u => Nat.add_le_add (start _ (a.start x u)) (first x u),?_⟩
 intro x y r t
 change c x y + (M (a.tag y)+v y) ≤ M (a.tag x)+v x
 rcases account x y r t with ⟨e,l⟩|⟨e,l⟩
 · have := step _ _ (lift a x r) e; omega
 · rw [e];omega
end RefineUCB
