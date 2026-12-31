import Moving
namespace Moving
variable {W I V A Z M T : Type}
theorem wfIff (r : T → T → Prop) :
 WellFounded r ↔ ¬∃ f : Nat → T, ∀ k, r (f (k+1)) (f k) := by
 classical
 constructor
 · rintro wf ⟨f,j⟩
   have aux (x : T) (h : Acc r x) : ∀ n, f n ≠ x := by
     induction h with
     | intro x _ ih =>
       intro n e
       subst x
       exact ih _ (j n) (n+1) rfl
   exact aux _ (wf.apply (f 0)) 0 rfl
 · intro stop
   constructor
   intro x
   apply Classical.byContradiction
   intro hx
   let U := {u : T // ¬ Acc r u}
   have nxt (u : U) : ∃ v : U, r v.val u.val := by
     apply Classical.byContradiction
     intro a
     exact u.property (.intro _ (fun y h => Classical.byContradiction (fun hy => a ⟨⟨y,hy⟩,h⟩)))
   let f : Nat → U := Nat.rec ⟨x,hx⟩ (fun _ s => (nxt s).choose)
   exact stop ⟨fun i => (f i).val,fun i => (nxt (f i)).choose_spec⟩
variable (g : Plant W I V A Z) (p : Policy M I V A Z) (m : M) (C : B W)
def arc (x y : M × W) :=
 ∃ z, edge g x.2 (p.choose x.1) z y.2 ∧ p.update x.1 z = y.1
def askOnly (x : M × W) := ∃ i f, p.choose x.1 = .ask i f
inductive Seen : M × W → Prop where
 | initial {w} : C w → Seen (m,w)
 | more {x y} : Seen x → arc g p x y → Seen y

def preserves (D : M × W → Prop) :=
 (∀ w,C w → D (m,w)) ∧ (∀ x,D x → admiss g 1 x.2 (p.choose x.1)) ∧
 ∀ x y, D x → arc g p x y → D y

def recurring :=
 (∀ x, Seen g p m C x → admiss g 1 x.2 (p.choose x.1)) ∧
 ¬∃ f : Nat → M × W, Seen g p m C (f 0) ∧
   ∀ n, askOnly p (f n) ∧ arc g p (f n) (f (n+1))

theorem recurringIff :
 recurring g p m C ↔ ∃ (D : M × W → Prop) (r : M × W → M × W → Prop),
 preserves g p m C D ∧ WellFounded r ∧
 ∀ x y, D x → askOnly p x → arc g p x y → r y x := by
 constructor
 · rintro ⟨h,e⟩
   let D := Seen g p m C
   let r := fun y x => D x ∧ askOnly p x ∧ arc g p x y
   refine ⟨D,r,⟨fun _ a => .initial a,h,fun _ _ a b => .more a b⟩,
      (wfIff r).mpr ?_,fun _ _ a b c => ⟨a,b,c⟩⟩
   rintro ⟨f,l⟩
   exact e ⟨f,(l 0).1,fun i => (l i).2⟩
 · rintro ⟨D,r,⟨a,b,c⟩,wf,k⟩
   have aux (x) (h : Seen g p m C x) : D x := by
     induction h with
     | initial j => exact a _ j
     | more _ j ih => exact c _ _ ih j
   refine ⟨fun x h => b x (aux x h),?_⟩
   rintro ⟨f,j,l⟩
   have all (n) : D (f n) := by
     induction n with
     | zero => exact aux _ j
     | succ n ih => exact c _ _ ih (l n).2
   exact (wfIff r).mp wf ⟨f,fun n => k _ _ (all n) (l n).1 (l n).2⟩
#print axioms wfIff
#print axioms recurringIff
end Moving

namespace Moving
-- Arbitrarily long but terminating dialogues do not rescue the hidden switch.
theorem noTerminating {M : Type} (p : Policy M Bool Bool Bool Bool) (m : M) :
 ¬ recurring (wire true) p m start := by
 rintro ⟨ok,no⟩
 let nxt := fun r => match p.choose r with
   | .ask _ f => p.update r (f false)
   | .act _ => r
 let mem : Nat → M := Nat.rec m (fun _ r => nxt r)
 let D := fun n => Seen (wire true) p m start (mem n,(false,false)) ∧
    (Seen (wire true) p m start (mem n,(true,false)) ∨
     Seen (wire true) p m start (mem n,(false,true)))
 have ask (n) (a : D n) : ∃ i f,p.choose (mem n) = .ask i f := by
   cases e : p.choose (mem n) with
   | ask i f => exact ⟨i,f,rfl⟩
   | act x =>
     have t := (ok _ a.1).2.1
     change (wire true).permitted (false,false) (p.choose (mem n)) at t
     rw [e] at t
     have y : x=true := by
       rcases a.2 with h|h
       · have z := (ok _ h).2.1
         change (wire true).permitted (true,false) (p.choose (mem n)) at z
         rw [e] at z
         exact z
       · have z := (ok _ h).2.1
         change (wire true).permitted (false,true) (p.choose (mem n)) at z
         rw [e] at z
         exact z
     exact False.elim (Bool.false_ne_true ((show x=false from t).symm.trans y))
 have step (n) (a : D n) (r : Bool) :
    arc (wire true) p (mem n,(false,false)) (mem (n+1),(false,r)) := by
   obtain ⟨i,f,e⟩ := ask n a
   refine ⟨f false,?_,?_⟩
   · change edge _ _ (p.choose (mem n)) _ _
     rw [e]
     exact ⟨by simp [wire],rfl,.inl rfl⟩
   · change p.update (mem n) (f false) = nxt (mem n)
     simp [nxt,e]
 have all (n) : D n := by
   induction n with
   | zero => exact ⟨.initial rfl,.inl (.initial rfl)⟩
   | succ n ih => exact ⟨.more ih.1 (step n ih false),.inr (.more ih.1 (step n ih true))⟩
 exact no ⟨fun n => (mem n,(false,false)),(all 0).1,
    fun n => ⟨ask n (all n),step n (all n) false⟩⟩
#print axioms noTerminating
end Moving
