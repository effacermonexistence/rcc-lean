import Rotating
namespace Mutable.Window
open Rotation Endo.Example
abbrev Supply := Nat → List Nat
variable (lag : Nat → Nat) (P : Supply)
-- At commit g, any site of age at most lag(g) can own the update.
-- The protection list is chosen before the routing uncertainty.
def owner (g q : Nat) := g - min q (lag g)
def constrained (L : Law V Nat Bool) :=
  ∀ g v q,owner lag g q ∈ P g → L g v q=phase v.age
def covers := ∀ g q,owner lag g q ∈ P g
def guaranteed (T : Nat → Nat) :=
  ∀ L : Law V Nat Bool,constrained lag P L → secure B J (D T) L

-- A protected slot returns the specified phase. At unprotected slots
-- zero assurance is taken. No access to a future activation is required.
def testLaw : Law V Nat Bool := fun g v q =>
  if owner lag g q ∈ P g then phase v.age else !phase v.age

theorem freeze : constrained lag P (testLaw lag P) := by
  intro g v q k;simp [testLaw,k]

theorem joint (T : Nat → Nat) :
    guaranteed lag P T ↔ (∀ g,4*(g+1)≤T g) ∧ covers lag P := by
  constructor
  · intro ok
    obtain ⟨h,b⟩ := (exactLaw _ _).mp (ok _ (freeze lag P))
    refine ⟨h,?_⟩
    intro g q
    by_cases a : owner lag g q ∈ P g
    · exact a
    have z := b g q
    cases f : phase g <;> simp [testLaw,intact,a,f] at z
  rintro ⟨t,h⟩ L w
  exact (exactLaw _ _).mpr ⟨t,fun g q => w g _ q (h g q)⟩

def depth (g : Nat) := min g (lag g)
def rolling : Supply := fun g =>
  (List.range (depth lag g+1)).map (fun i => g-i)
theorem coveredAt (g i) :
    i ∈ rolling lag g ↔ i≤g ∧ g≤i+lag g := by
  simp only [rolling,List.mem_map,List.mem_range,depth]
  constructor
  · rintro ⟨n,a,rfl⟩;omega
  intro a;exact ⟨g-i,by omega,by omega⟩
theorem valid : covers lag (rolling lag) := by
  intro g q
  rw [coveredAt];unfold owner;omega
theorem least :
    covers lag P ↔ ∀ g i, i ∈ rolling lag g → i ∈ P g := by
  constructor
  · intro h g i u
    rw [coveredAt] at u
    have x := h g (g-i)
    rw [show owner lag g (g-i)=i by unfold owner;omega] at x;exact x
  intro h g q;exact h _ _ (valid lag g q)

theorem capacity (h : covers lag P) (g : Nat) :
    depth lag g + 1 ≤ (P g).length := by
  apply Nat.le_of_not_lt
  intro low
  obtain ⟨i,l⟩ := Drift.spare (d:=depth lag g)
    (l:=(P g).map (fun x => g-x)) (by rw [List.length_map];omega)
  have m := i.isLt
  unfold depth at m
  apply l
  exact List.mem_map.mpr ⟨g-i.val,(least lag P).mp h g _ ((coveredAt _ _ _).mpr
    (by omega)),by omega⟩

theorem frontier (T R : Nat → Nat) :
    (∃ S,guaranteed lag S T ∧ ∀ g,(S g).length≤R g) ↔
    (∀ g,4*(g+1)≤T g) ∧ ∀ g,depth lag g+1≤R g := by
  constructor
  · rintro ⟨S,h,r⟩
    obtain ⟨t,v⟩ := (joint _ _ _).mp h
    exact ⟨t,fun i => Nat.le_trans (capacity lag S v i) (r i)⟩
  rintro ⟨t,v⟩
  exact ⟨_,(joint _ _ _).mpr ⟨t,valid lag⟩,fun g => by simpa [rolling] using v g⟩

theorem constantLag (L R : Nat) :
    (∃ S,guaranteed (fun _ => L) S dates ∧ ∀ g,(S g).length≤R) ↔ L+1≤R := by
  rw [frontier _ _ (fun _ => R)]
  constructor
  · intro a;simpa [depth] using a.2 L
  intro h
  exact ⟨fun _ => Nat.le_refl _,fun g => by simp only [depth];omega⟩

theorem temporary (L : Nat) :
    guaranteed (fun _ => L) (rolling (fun _ => L)) dates ∧
    ∀ i,∀ g,i+L<g → i ∉ rolling (fun _ => L) g := by
  refine ⟨(joint _ _ _).mpr ⟨fun _ => Nat.le_refl _,valid _⟩,?_⟩
  intro i g h;rw [coveredAt];omega

theorem noStatic (s : List Nat) :
    ¬guaranteed lag (fun _ => s) dates := by
  intro h
  obtain ⟨i,a⟩ := Drift.spare (Nat.le_refl s.length)
  have x := ((joint _ _ _).mp h).2 i.val 0
  exact a (by simpa [owner] using x)
theorem unlimited (R : Nat) :
    ¬∃ S,guaranteed id S dates ∧ ∀ g,(S g).length≤R := by
  rw [frontier _ _ (fun _ => R)]
  intro h
  have u := h.2 R
  simp [depth] at u;omega
end Mutable.Window
