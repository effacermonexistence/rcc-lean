import Drift
namespace Five
open DriftBits Drain.Queue Drain.Code LocalControl
-- A service tick can address one lane for free or both for one harm unit.
-- clock i is the number of transcript bits usable BEFORE pulse i.
-- Commands are fitted to each prefix; no future suffix may affect a past choice.
def Split (a b w p : Nat) (clock : Nat → Nat) :=
  (∀ i,i<w → clock i<need a b) ∧
  (∀ j,j<p → need a b≤clock (w+j))
abbrev Tape := List Bool → Word Bool
def Causal (clock : Nat → Nat) (start slots : Nat) (act : Tape) :=
  (∀ l,(act l).length = slots) ∧
  ∀ i,i<slots → ∀ l m : List Bool,l.take (clock (start+i))=m.take (clock (start+i)) →
    (act l)[i]?=(act m)[i]?

def service (a b w p H B : Nat) (clock : Nat → Nat) :=
  ∃ (d : Protocol) (first last : Tape),
    Causal clock 0 w first ∧ Causal clock w p last ∧
    ∀ i l,path i d none (reserve a b i) l → useful (first l ++ last l) B H i

def base (w H : Nat) := min w H + (w-H)/2
def capacity (w p H : Nat) := base w H + p

theorem prefixAgree {l m : List Bool} {i j : Nat}
    (e : l.take j=m.take j) (q : i≤j) : l.take i=m.take i := by
  have u := congrArg (List.take i) e
  simpa [List.take_take,Nat.min_eq_left q] using u

theorem sharedPrefix {a b w p : Nat} {clock : Nat → Nat} (splitAt : Split a b w p clock)
    {first : Tape} (valid : Causal clock 0 w first)
    {l m : List Bool} (same : l.take (a+b+1)=m.take (a+b+1)) :
    first l=first m := by
  apply List.ext_getElem
  · rw [valid.1,valid.1]
  intro i r s
  have j : i<w := by rw [valid.1] at r;exact r
  have q := splitAt.1 _ j
  unfold need at q
  have t := valid.2 i j l m (prefixAgree same (by rw [Nat.zero_add];omega))
  rw [List.getElem?_eq_getElem r,List.getElem?_eq_getElem s] at t
  exact Option.some.inj t

theorem limitLane (u v : Word Bool) (B H : Nat) (i : Bool)
    (k : useful (u++v) B H i) :
    B ≤ solo u i + min H (shared u) + v.length := by
  have f := (front ((trueDemand (L:=[i]) (by simp) _ _ _).mp k) (i:=i) (by simp))
  have q := charged [i] (by simp) v
  simp [target,solo,shared,List.count_append] at f
  simp [total,solo,shared] at q
  unfold solo shared;omega

theorem upperBound {a b w p H B : Nat} {clock : Nat → Nat} (splitAt : Split a b w p clock)
    (h : service a b w p H B clock) : B≤capacity w p H := by
  obtain ⟨d,u,v,g,f,c⟩ := h
  obtain ⟨l,m,x,y,s⟩ := common d a b
  have r := limitLane _ _ _ _ _ (c _ _ x)
  have t := limitLane _ _ _ _ _ (c _ _ y)
  rw [← sharedPrefix splitAt g s,f.1] at t
  rw [f.1] at r
  have z := charged [false,true] (by decide) (u l)
  rw [g.1] at z
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  unfold capacity base;omega

-- A blind word reaching base w H on *both* lanes, padded only by
-- a private command. It is not necessary to stop servicing while talking.
def frontWord (w H : Nat) : Word Bool :=
  List.replicate (min w H) none ++
  List.replicate ((w-H)/2) (some false) ++
  List.replicate (w-H-(w-H)/2) (some true)
theorem frontLen (w H : Nat) : (frontWord w H).length=w := by
  simp [frontWord];omega
theorem frontCovers (w H p B : Nat) (i : Bool) (e : B≤capacity w p H) :
    useful (frontWord w H ++ List.replicate p (some i)) B H i := by
  refine ⟨_,[],(List.append_nil _).symm,?_,?_⟩
  · simp [frontWord,shared,List.count_append,List.count_replicate];omega
  unfold capacity base at e
  cases i <;> simp [frontWord,shared,solo,List.count_append,List.count_replicate] <;> omega

theorem exactCapacity {a b w p H B : Nat} {clock : Nat → Nat} (splitAt : Split a b w p clock) :
    service a b w p H B clock ↔ B≤capacity w p H := by
  refine ⟨upperBound splitAt,?_⟩
  intro e
  refine ⟨alternate false (need a b),fun _ => frontWord w H,
    fun l => List.replicate p (some (readout a (l.take (need a b)))),
    ⟨fun _ => frontLen _ _,fun _ _ _ _ _ => rfl⟩,?_,?_⟩
  · refine ⟨fun _ => List.length_replicate,?_⟩
    intro i z l m same
    dsimp only
    rw [prefixAgree same (splitAt.2 i z)]
  intro i l h
  obtain ⟨f,g⟩ := decode _ _ _ _ h
  have t := List.take_of_length_le (show l.length≤need a b from Nat.le_of_eq f)
  dsimp only
  rw [t,g];exact frontCovers _ _ _ _ _ e

theorem tax (w p H : Nat) :
    capacity w p H + ((w-H)+1)/2 = w+p := by
  unfold capacity base;omega
end Five
