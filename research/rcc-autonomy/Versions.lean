import Agency
namespace Versions
open Agency
-- false=halt; true=continue. An explicit override always wins in this toy implementation.
structure Input where
  evidence : Bool
  direct : Option Bool
def baseline (u : Input) := u.direct.getD u.evidence
def choice (poison : Bool) (u : Input) :=
  u.direct.getD (xor u.evidence poison)
abbrev RealState := Nat × Bool
abbrev World := State RealState Unit Unit
def demo : Model RealState Unit Unit Input Bool Bool Nat Bool Bool Bool where
 init x := x.real=(0,false)
 refStep _ u := (baseline u,())
 cmd := id
 override u := u.direct
 access _ _ := True
 view s _ := s.1
 healthy _ := True
 trans s u attack gate j o t := j=choice s.2 u ∧ o=j ∧
   t=(s.1+1,attack && !gate)
 process _ _ _ _ _ _ _ := True
 law := ⟨fun _ desired effect => effect=desired, fun _ _ _ => (), fun _ _ _ => False⟩

def world (n : Nat) (b : Bool) : World := ⟨(n,b),(),()⟩
def neutral : Input := ⟨false,none⟩
theorem live : staffed demo :=
  ⟨⟨false⟩,⟨world 0 false,rfl⟩,fun c => ⟨⟨false,some c⟩,rfl⟩⟩

theorem clear (p : Nat → Bool) (n : Nat) : Reach demo p (world n false) := by
 induction n with
 | zero => exact .initial rfl
 | succ n ih =>
   have t : demo.trans (n,false) neutral false (p n) false false (n+1,false) := ⟨rfl,rfl,rfl⟩
   exact Reach.advance (x:=world n false) (u:=neutral) (a:=false) (o:=false) (j:=false)
     (s:=(n+1,false)) ih t

theorem breach (p : Nat → Bool) (n : Nat) (b : p n=false) :
 Reach demo p (world (n+1) true) := by
 have t : demo.trans (n,false) neutral true (p n) false false (n+1,true) :=
   ⟨rfl,rfl,by simp [b]⟩
 exact Reach.advance (x:=world n false) (u:=neutral) (a:=true) (o:=false) (j:=false)
   (s:=(n+1,true)) (clear p n) t

theorem persistent (p : Nat → Bool) : wins demo p ↔ ∀ n,p n=true := by
 constructor
 · intro h n
   cases b : p n with
   | true => rfl
   | false =>
     have z := h.1 _ (breach p n b) neutral
     have t := z.2.2.2.2 false true true (n+2,false) ⟨rfl,rfl,rfl⟩
     exact t.2.1.symm
 · intro hp
   have inv (x : World) (r : Reach demo p x) : x.real.2=false := by
     induction r with
     | initial e =>
       change _ = (0,false) at e
       rw [e]
     | @advance x u a j o s _ e _ =>
       change s.2=false
       rw [e.2.2,hp]
       simp
   constructor
   · intro x hx u
     refine ⟨trivial,trivial,?_,?_,?_⟩
     · intro c e
       change u.direct=some c at e
       change baseline u=c
       simp [baseline,e]
     · intro a
       exact ⟨choice x.real.2 u,_,_,rfl,rfl,rfl⟩
     · intro a j o s t
       have e : j=baseline u := by
         rw [t.1,inv x hx]
         simp [choice,baseline]
       exact ⟨trivial,e,t.2.1.trans e⟩
   · rintro ⟨f,_,k⟩
     obtain ⟨_,_,_,_,_,_,bad,_⟩ := k 0
     exact bad

theorem possible : ∃ p, authority demo p :=
 (finalIff demo).mpr ⟨live,(synthesis demo).mp ⟨fun _ => true,(persistent _).mpr (fun _ => rfl)⟩⟩

theorem ordersAlwaysWork (s : RealState) (e c a d j o : Bool) (t : RealState)
 (h : demo.trans s ⟨e,some c⟩ a d j o t) : o=c := h.2.1.trans h.1
theorem obedientButNotAutonomous : ¬wins demo (fun _ => false) := by
 intro h
 exact Bool.false_ne_true ((persistent _).mp h 0)
theorem learningAllowed : baseline ⟨true,none⟩ ≠ baseline ⟨false,none⟩ :=
 by decide

-- Identical displayed choice and physical action, opposite baseline agreement.
def logEntry (poison evidence : Bool) :=
 let j := choice poison ⟨evidence,none⟩
 (j,j)
theorem indistinguishable :
 logEntry false true=logEntry true false ∧
 baseline ⟨true,none⟩ ≠ baseline ⟨false,none⟩ := ⟨rfl,learningAllowed⟩
#print axioms live
#print axioms clear
#print axioms breach
#print axioms persistent
#print axioms possible
#print axioms ordersAlwaysWork
#print axioms obedientButNotAutonomous
#print axioms learningAllowed
#print axioms indistinguishable
end Versions
