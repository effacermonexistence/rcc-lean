import JointBound
namespace SplitBound
open UCB
variable {S K Z : Type} (p : Z → Plan S K)
-- A truthful public mode is observed before execution. Only one mode runs.
-- A resource unit is fungible between the two reserves. Fixed fees excluded.
def cost (z : Z) (r h : Nat) :=
 wins (p z).g ∧ (∀ s n, Spend (p z).g (p z).charge s n → n ≤ r) ∧ stop (p z) h
def flexible (b : Nat) := ∀ z, ∃ r h, r+h≤b ∧ cost p z r h
def fixed (b : Nat) := ∃ r h,r+h≤b ∧ ∀ z,cost p z r h

theorem sandwich (b : Nat) :
 (fixed p b → flexible p b) ∧ (flexible p b → fixed p (2*b)) := by
 constructor
 · rintro ⟨r,h,l,u⟩ z
   exact ⟨r,h,l,u z⟩
 · intro t
   refine ⟨b,b,by omega,?_⟩
   intro z
   obtain ⟨r,h,l,w,a,s⟩ := t z
   obtain ⟨j,k⟩ := (stopping _ _).mp s
   exact ⟨w,fun x n v => Nat.le_trans (a x n v) (by omega),
     (stopping _ _).mpr ⟨j,fun x y i v => Nat.le_trans (k x y i v) (by omega)⟩⟩

-- An unbounded generation counter with an unobserved constant lane.
abbrev St := Nat × Bool
def grow : Game St Unit where
 seed x := x.1 = 0
 edge x y := y.1=x.1+1 ∧ y.2=x.2
 ok _ := True
 wait _ x y := y.1=x.1+1 ∧ y.2=x.2 ∧ y.1≤x.1
 sub _ _ _ h := ⟨h.1,h.2.1⟩

def examplePlan (m : Nat) (z : Bool) : Plan St Unit where
 g := grow
 initial := ⟨(0,false),rfl⟩
 ready x _ := ⟨(x.1+1,x.2),rfl,rfl⟩
 fee := 0
 charge x _ := if z=true ∧ x.1=0 then m else 0
 history x := ⟨x.2,0,fun _ => 0,fun _ => 0,fun _ => 0,0,if z then 0 else m⟩
 unitCost := 1
 clock _ := 0
 mono _ _ _ := Nat.le_refl _
 slots := m

theorem exampleCost (m : Nat) (z : Bool) (r h : Nat) :
 cost (examplePlan m) z r h ↔ (if z then m≤r else m≤h) := by
 have w : wins grow := by
   refine ⟨fun _ _ => trivial,?_⟩
   rintro _ ⟨f,_,v⟩
   have a := (v 0).1
   have b := (v 0).2.2
   omega
 have u (x : World (examplePlan m z)) :
     bill (examplePlan m z) x = if z then 0 else m := by
   simp [bill,past,examplePlan,FiveRates.load,JointRate.peak,FiveRates.input]
 unfold cost
 rw [stopping]
 constructor
 · rintro ⟨_,a,_,k⟩
   split
   · next e =>
       have j := a (1,false) _ (.add (.zero (x:=(0,false)) rfl) ⟨rfl,rfl⟩)
       simpa [examplePlan,e] using j
   · next e =>
       by_cases l : m=0
       · omega
       let x : World (examplePlan m z) := ⟨(0,false),.start rfl⟩
       let y : World (examplePlan m z) := ⟨(0,true),.start rfl⟩
       have j := k x y (m-1) ⟨by change false ≠ true; decide,by change m-1<m;omega,by exact Nat.zero_le _⟩
       unfold need at j
       rw [u,u,if_neg e] at j
       change m+m+(m-1+1)-2*m ≤ h at j
       omega
 · intro e
   refine ⟨w,(reserve _ _ _).mpr ?_,fun x => ?_,?_⟩
   · refine ⟨fun x => if z=true ∧ x.1=0 then m else 0,fun x _ => ?_,?_⟩
     · change (if z=true ∧ x.1=0 then m else 0) ≤ r; split <;> split at e <;> simp_all
     · intro x y _ a
       have t : y.1=x.1+1 := a.1
       simp [examplePlan,t]
   · rw [u];change _ ≤ m;split <;> omega
   · intro x y i a
     have t : i < m := a.2.1
     unfold need
     rw [u,u]
     change _ + _ + (i+1) - 2*m ≤ h
     split <;> split at e <;> simp_all <;> omega

theorem sharp (m b : Nat) :
 (flexible (examplePlan m) b ↔ m≤b) ∧ (fixed (examplePlan m) b ↔ 2*m≤b) := by
 simp only [flexible,fixed,exampleCost]
 constructor
 · constructor
   · intro q
     obtain ⟨r,h,t,v⟩ := q true
     simp at v
     omega
   · intro t z
     cases z
     · exact ⟨0,m,by omega,by simp⟩
     · exact ⟨m,0,by omega,by simp⟩
 · constructor
   · rintro ⟨r,h,l,k⟩
     have a := k true
     have j := k false
     simp at a j
     omega
   · intro t
     exact ⟨m,m,by omega,fun z => by simp⟩
end SplitBound
