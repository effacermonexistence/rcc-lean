import Carry
namespace Window.Residue
open Meter
variable {K : Type} (f : Nat → K) (C : Pool) (t h : Nat)

-- Position i is elapsed time i+1. Initial reading has already been made.
def test (L : List (Fin t)) := blocks f C t h (L.map (fun i => i.val+1))
def pending (L : List (Fin t)) (u v : Nat) :=
  pair C t h u v ∧ agrees f u v t 0 ∧ ∀ i,i∈L → agrees f u v t (i.val+1)
def residual (L : List (Fin t)) (U : Fin t → Prop) :=
  ∃ u v,pending f C t h L u v ∧ ∀ i,¬agrees f u v t (i.val+1) → U i

theorem future (L R : List (Fin t)) :
    ¬test f C t h (L++R) ↔ residual f C t h L (fun i => i∉R) := by
  classical
  unfold test blocks residual pending
  constructor
  · intro a
    apply Classical.byContradiction
    intro b
    apply a;intro u v x
    apply Classical.byContradiction
    intro e
    have m (i) (p : i∈L++R) : agrees f u v t (i.val+1) :=
      Classical.byContradiction fun z => e ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,p,rfl⟩),z⟩
    exact b ⟨u,v,⟨x,Classical.byContradiction fun z => e ⟨0,List.mem_cons_self,z⟩,
      fun i y => m i (List.mem_append.mpr (.inl y))⟩,
        fun i z y => z (m i (List.mem_append.mpr (.inr y)))⟩
  rintro ⟨u,v,⟨x,a,b⟩,z⟩ w
  obtain ⟨d,g,y⟩ := w _ _ x
  rcases List.mem_cons.mp g with rfl|j
  · exact y a
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp j
  exact (List.mem_append.mp m).elim (fun l => y (b _ l)) (z i y)

theorem iffSame (L R : List (Fin t)) :
    residual f C t h L=residual f C t h R ↔
    ∀ B,test f C t h (L++B) ↔ test f C t h (R++B) := by
  classical
  constructor
  · intro a B
    have v := future f C t h L B
    rw [a,← future] at v
    exact ⟨fun p => Classical.byContradiction fun z => v.mpr z p,
      fun q => Classical.byContradiction fun z => v.mp z q⟩
  intro a;funext U
  let B := (List.finRange t).filter (fun i => decide (¬U i))
  have e : U=(fun i => i∉B) := by
    funext i; simp [B,Cross.present]
  rw [e,← future,← future,a B]

-- Reachable residuals carry precisely the information needed for any
-- continuation; witnesses recover lists only by classical choice.
abbrev State := {r : (Fin t → Prop) → Prop // ∃ L,residual f C t h L=r}
def pack (L : List (Fin t)) : State f C t h := ⟨_,L,rfl⟩
noncomputable def reprL (s : State f C t h) := Classical.choose s.property
theorem correct (s : State f C t h) : residual f C t h (reprL f C t h s)=s.val :=
  Classical.choose_spec s.property
theorem nextEq {L R : List (Fin t)}
    (a : residual f C t h L=residual f C t h R) (i) :
    residual f C t h (L++[i])=residual f C t h (R++[i]) := by
  apply (iffSame _ _ _ _ _ _).mpr
  intro B
  rw [List.append_assoc,List.append_assoc]
  exact (iffSame _ _ _ _ _ _).mp a _

noncomputable def machine : Cross.Monitor t (State f C t h) :=
  ⟨pack f C t h [],fun s i => pack f C t h (reprL f C t h s++[i]),
    fun s => ¬s.val (fun _ => True)⟩

theorem run (L : List (Fin t)) (s : State f C t h) (R : List (Fin t))
    (a : s.val=residual f C t h R) :
    (L.foldl (machine f C t h).step s).val=residual f C t h (R++L) := by
  induction L generalizing R s with
  | nil => simpa using a
  | cons i L ih =>
    rw [List.foldl_cons]
    have d := nextEq f C t h ((correct f C t h s).trans a) i
    simpa using ih ((machine f C t h).step s i) (R++[i]) d

def accurate {S : Type} (M : Cross.Monitor t S) :=
  ∀ L,M.accepts (L.foldl M.step M.start) ↔ test f C t h L
theorem enough : accurate f C t h (machine f C t h) := by
  intro L
  have v := run f C t h L (machine f C t h).start [] rfl
  have d := future f C t h L []
  change (¬ (L.foldl _ _ : State f C t h).val (fun _ => True)) ↔ _
  simp only [List.nil_append] at v
  rw [v]
  simpa using not_congr d.symm

theorem necessary {S : Type} (M : Cross.Monitor t S) (a : accurate f C t h M) :
    ∃ e : State f C t h → S,∀ x y,e x=e y → x=y := by
  refine ⟨fun s => (reprL f C t h s).foldl M.step M.start,?_⟩
  intro x y w
  apply Subtype.ext
  rw [← correct f C t h x,← correct f C t h y,iffSame]
  intro B
  rw [← a,← a,List.foldl_append,List.foldl_append]
  change (reprL f C t h x).foldl M.step M.start=(reprL f C t h y).foldl M.step M.start at w
  rw [w]
end Window.Residue
