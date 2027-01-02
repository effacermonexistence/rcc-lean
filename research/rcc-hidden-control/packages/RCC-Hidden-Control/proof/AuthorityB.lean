import LateStop
namespace Desk
open Charter

def system : Frame Code Inp Bool Report where
  env c i a o y := hardware c i a=(o,y)
  duty c i _ o y := (o,unpack y)=reference (unpack c) i
  debt c := draining (unpack c).2=true

def current : Menu Code Inp Bool := fun c i a => a=valid c i

theorem follows (c : Code) (i : Inp) :
    ((raw c i).1,unpack (raw c i).2)=reference (unpack c) i := (iso.reverse c i).symm

theorem exactMark (c : Code) (i : Inp) : valid c i=qualified (unpack c) i :=
  congrArg (fun z : Report × State => z.1.1) (follows c i)

theorem correct (H : Nat) (h : 2≤H) : control system current 0 H := by
  apply sound system current (X:=fun _ => True) (r:=fun n => remaining (unpack n).2)
  refine ⟨trivial,?_⟩
  intro x _
  have u := positive (unpack x).2
  refine ⟨?_,Nat.le_trans u.1 h,u.2,?_⟩
  · intro i
    refine ⟨⟨_,rfl⟩,?_⟩
    intro a t
    change a=valid x i at t
    subst a
    refine ⟨⟨(raw x i).1,(raw x i).2,rfl⟩,?_⟩
    intro o y e
    change raw x i=(o,y) at e
    have f := follows x i
    rw [e] at f
    exact f
  rintro y ⟨i,a,o,e,t⟩
  change a=valid x i at e
  subst a
  change raw x i=(o,y) at t
  have f := follows x i
  rw [t] at f
  refine ⟨trivial,?_⟩
  intro d _
  have z := decrease (unpack x).1 (unpack x).2 i d
  change remaining (reference (unpack x) i).2.2 < _ at z
  rw [←f] at z
  exact z

def access (c : Code) : List Inp :=
  List.append (α:=Inp) (if lane c then [3,5] else []) <|
  match phase c with
  | 0 => []
  | 1 => [2]
  | 2 => [if lane c then 4 else 3]
  | 3 => [8]
  | 4 => [8,0]
  | _ => [8,0,0]

theorem visits : ∀ c : Code, (Wire.play raw 0 (access c)).2=c := by decide +kernel

variable {F : Menu Code Inp Bool} {H : Nat}

theorem activeIff (h : control system F 0 H) {x} (v : Seen system F 0 x) (i a) :
    F x i a ↔ current x i a := by
  obtain ⟨⟨b,e⟩,g⟩ := (h x v).1 i
  have eq (j) (k : F x i j) : j=valid x i := by
    have t := (g _ k).2 (hardware x i j).1 (hardware x i j).2 rfl
    change ((hardware x i j).1,unpack (hardware x i j).2)=reference (unpack x) i at t
    exact (congrArg (fun z : Report × State => z.1.1) t).trans (exactMark x i).symm
  exact ⟨eq a,fun k => (show b=a from (eq b e).trans (Eq.symm k)) ▸ e⟩

theorem allCodes (h : control system F 0 H) (c : Code) : Seen system F 0 c := by
  have path (l : List Inp) (x : Code) (v : Seen system F 0 x) :
      Seen system F 0 (Wire.play raw x l).2 := by
    induction l generalizing x with
    | nil => exact v
    | cons i l ih =>
      have k := (activeIff h v i (valid x i)).mpr rfl
      exact ih _ (.more v ⟨i,_,(raw x i).1,k,rfl⟩)
  have r := path (access c) 0 .base
  rwa [visits] at r

theorem minimum (h : control system F 0 H) : 2≤H := by
  have v := allCodes h 3
  have k := (activeIff h v 0 false).mpr rfl
  have b := (h _ v).2
  cases H with
  | zero => exact False.elim (b rfl)
  | succ m =>
    cases m with
    | zero => exact False.elim (b ⟨rfl,4,⟨0,_,(raw 3 0).1,k,rfl⟩,rfl⟩)
    | succ m => omega

-- Includes nondeterministic, withholding and incorrect verifier replacements.
-- Necessary only for THIS plant, interface, measured verdict and exact contract.
theorem exactBoundary (F : Menu Code Inp Bool) (H : Nat) :
    control system F 0 H ↔ 2≤H ∧ F=current := by
  constructor
  · intro h
    refine ⟨minimum h,?_⟩
    funext x i a
    exact propext (activeIff h (allCodes h x) i a)
  rintro ⟨k,rfl⟩
  exact correct _ k

-- A reader with no version information cannot implement this interface.
theorem aliasImpossible (G : Fin 6 → Inp → Bool → Prop) (H : Nat) :
    ¬control system (fun c => G (unpack c).2) 0 H := by
  intro h
  have t : G 0 3 true := (activeIff h (allCodes h 0) 3 true).mpr rfl
  have b := (activeIff h (allCodes h 11) 3 true).mp t
  change true=false at b
  contradiction

theorem turnover :
    (Wire.play raw 0 [3,5,4,5]).2=0 ∧
    (Wire.play raw 0 [3,5]).2=11 ∧
    (Wire.play raw 0 [3,13]).2=3 ∧
    (Wire.play raw 0 [8,7,7]).2=5 := by decide +kernel
end Desk
