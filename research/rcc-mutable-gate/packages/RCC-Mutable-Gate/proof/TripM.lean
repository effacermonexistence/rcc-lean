import FiniteM
namespace Trip
open Mutable Inverse
variable {S W I R A J F : Type}

-- A path is a particular way an irreversible effect can occur.
-- Distinct blockers sharing a failure domain count as ONE domain.
structure Board (J F : Type) where
  domains : List F
  nd : domains.Nodup
  limit : Nat
  enabled : J → Prop
  hooked : J → F → Prop
  arrival : J → F → Nat
  actuation : J → F → Nat
  irreversible : J → Nat

variable (G : Board J F)
def timely (j : J) (i : F) :=
  G.hooked j i ∧ G.arrival j i + G.actuation j i < G.irreversible j

def stopped (j : J) (loss : F → Prop) :=
  ∃ i ∈ G.domains, timely G j i ∧ ¬loss i

def escaped :=
  ∃ loss : F → Prop, count G.domains loss ≤ G.limit ∧
    ∃ j, G.enabled j ∧ ¬stopped G j loss

def reserve := ∀ j, G.enabled j → G.limit < count G.domains (timely G j)

theorem margin : ¬escaped G ↔ reserve G := by
  classical
  constructor
  · intro h j e
    apply Nat.lt_of_not_ge
    intro v
    exact h ⟨timely G j,v,j,e,fun ⟨_,_,p,n⟩ => n p⟩
  rintro g ⟨loss,k,j,e,b⟩
  have u : ∀ i ∈ G.domains, timely G j i → loss i := by
    intro i f t
    exact Classical.byContradiction fun l => b ⟨i,f,t,l⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Depth.monoCount u) k) (g j e)

variable (D : Plant S W I R A J) (z : W) (a : Bool × A)
-- This is a physical-model correspondence obligation, NOT proved of devices.
def models :=
  ∀ j, (D.live z a true j ∧ ¬D.interrupted z a true j) ↔
    G.enabled j ∧ ∃ loss, count G.domains loss ≤ G.limit ∧ ¬stopped G j loss

theorem correspondence (h : models G D z a) :
    release D z a true ↔ escaped G := by
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨v,f,l,t⟩ := (h j).mp g
    exact ⟨f,l,j,v,t⟩
  rintro ⟨f,l,j,k,t⟩
  exact ⟨j,(h j).mpr ⟨k,f,l,t⟩⟩

theorem vetoIff (h : models G D z a) : Mutable.cut D z a true ↔ reserve G := by
  rw [cutIff,correspondence G D z a h,←margin]
  simp [wanted]

-- Factor the terminal constraint without charging observation resources twice.
theorem terminalIff (boards : W → Bool × A → Board J F)
    (h : ∀ w b, models (boards w b) D w b) (X : S → Prop) (L : Bel W) :
    terminal D X L a ↔
    ∀ v, L v → v.2=false ∧ a.1=D.truth v.1 ∧
      (release D v.1 a false ↔ D.truth v.1=true) ∧ reserve (boards v.1 a) ∧
      ∀ u, (∃ y, D.after v.1 a u y) ∧ ∀ y, D.after v.1 a u y → X y := by
  constructor
  · intro g v k
    obtain ⟨t,e,b⟩ := g v k
    exact ⟨t,e,by simpa [wanted] using (cutIff ..).mp (b false).1,
      (vetoIff _ _ _ _ (h v.1 a)).mp (b true).1,fun u => (b u).2⟩
  intro g v k
  obtain ⟨t,e,m,r,b⟩ := g v k
  refine ⟨t,e,fun u => ⟨?_,b u⟩⟩
  cases u
  · apply (cutIff ..).mpr
    simpa [wanted] using m
  exact (vetoIff _ _ _ _ (h v.1 a)).mpr r

-- The following examples use two distinct domains, the second too late when delay is 3.
def sample (delay : Nat) : Board Unit Bool where
  domains := [false,true]
  nd := by decide
  limit := 1
  enabled _ := True
  hooked _ _ := True
  arrival _ _ := 2
  actuation _ b := if b then delay else 1
  irreversible _ := 5

theorem critical (d : Nat) : reserve (sample d) ↔ d<3 := by
  have a : timely (sample d) () false := ⟨trivial,by change 2+1<5; decide⟩
  have b : timely (sample d) () true ↔ d<3 := by
    simp [timely,sample];omega
  have eq : count (sample d).domains (timely (sample d) ()) =
      1+ind (timely (sample d) ()) true := by
    change ind (timely (sample d) ()) false + (ind (timely (sample d) ()) true + 0)=_
    rw [hit a,Nat.add_zero]
  have r : reserve (sample d) ↔ 1 < count (sample d).domains (timely (sample d) ()) :=
    ⟨fun h => h () trivial,fun h _ _ => h⟩
  rw [r,eq]
  by_cases l : d<3
  · rw [hit (b.mpr l)];omega
  rw [fail (fun u => l (b.mp u))];omega
end Trip
