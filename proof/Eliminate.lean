import Info
namespace Audit
open Gap Info
variable {X S C A O : Type} (G : Game X C A O) (s : X → S) (k : Nat)
def Stage : Nat → Bel X → Prop
| 0 => fun B => ∀ x,B x → G.safe x
| n+1 => fun B => Stage n B ∧ ∀ c,feasible G s (Stage n) B c k

theorem desc (n B) (a : Stage G s k (n+1) B) : Stage G s k n B := a.1
theorem safe (n B) (a : Stage G s k n B) : ∀ x,B x → G.safe x := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih a.1

-- Shrinking the belief cannot spoil the previous prescription.
-- In particular a failing singleton-sensor block also obstructs every
-- larger block containing it, at the same elimination round.
theorem restrict (n) (B D : Bel X) (h : ∀ x,D x → B x)
    (a : Stage G s k n B) : Stage G s k n D := by
  induction n generalizing B D with
  | zero => exact fun x r => a _ (h x r)
  | succ n ih =>
    refine ⟨ih B D h a.1,?_⟩
    intro c
    obtain ⟨e,d,u,t⟩ := a.2 c
    refine ⟨e,d,fun x r => u x (h x r),?_⟩
    intro i
    refine ⟨fun x r => (t i).1 x ⟨h x r.1,r.2⟩,?_⟩
    intro o
    apply ih _ _ _ ((t i).2 o)
    rintro _ ⟨x,r,w⟩
    exact ⟨x,⟨h x r.1,r.2⟩,w⟩

theorem neverLost (l : Live G s k) (n) : Stage G s k n G.init := by
  obtain ⟨W,z,h⟩ := (dynamic G s k).mp l
  suffices a : ∀ B,W B → Stage G s k n B from a _ z
  induction n with
  | zero => exact fun B u => (h B u).1
  | succ n ih =>
    intro B u
    refine ⟨ih B u,?_⟩
    intro c
    obtain ⟨e,d,m,p⟩ := (h B u).2 c
    exact ⟨e,d,m,fun i => ⟨(p i).1,fun o => ih _ ((p i).2 o)⟩⟩

def stable (n) := ∀ B,Stage G s k n B → Stage G s k (n+1) B
theorem fixedWitness (n) (a : stable G s k n) (h : Stage G s k n G.init) :
    Live G s k :=
  (dynamic _ _ _).mpr ⟨Stage G s k n,h,fun B r =>
    ⟨safe _ _ _ _ _ r,(a B r).2⟩⟩

-- Any finite cover works; unnecessary repeated list entries are harmless.
theorem stabilize (L : List (Bel X)) (cover : ∀ B,B∈L) :
    ∃ n,n≤L.length ∧ stable G s k n := by
  classical
  let keep := fun n => L.filter (fun B => decide (Stage G s k n B))
  have mem (n B) : B∈keep n ↔ Stage G s k n B := by simp [keep,cover]
  have drop (i) (h : ¬stable G s k i) : (keep (i+1)).length < (keep i).length := by
    have eq : (keep i).filter (fun B => decide (Stage G s k (i+1) B))=keep (i+1) := by
      unfold keep
      rw [List.filter_filter]
      congr 1;funext B
      by_cases a : Stage G s k (i+1) B
      · simp [a,desc _ _ _ _ _ a]
      simp [a]
    have sub : (keep (i+1)).Sublist (keep i) := by rw [←eq];exact List.filter_sublist
    apply Nat.lt_of_not_ge
    intro bad
    have z := sub.eq_of_length (Nat.le_antisymm sub.length_le bad)
    apply h;intro B r;apply (mem _ _).mp;rw [z];exact (mem _ _).mpr r
  apply Classical.byContradiction
  intro no
  have bound (i) (l : i≤L.length+1) : (keep i).length+i≤L.length := by
    induction i with
    | zero => exact List.length_filter_le _ _
    | succ i ih =>
      have := drop i (fun t => no ⟨i,by omega,t⟩)
      have := ih (by omega);omega
  have := bound _ (Nat.le_refl _);omega

theorem liveIff (L : List (Bel X)) (cover : ∀ B,B∈L) :
    Stage G s k L.length G.init ↔ Live G s k := by
  constructor
  · intro a
    obtain ⟨n,b,z⟩ := stabilize G s k L cover
    apply fixedWitness G s k n z
    have pull (t) (l : n≤t) (y : Stage G s k t G.init) : Stage G s k n G.init := by
      induction l with
      | refl => exact y
      | step _ ih => exact ih y.1
    exact pull _ b a
  exact fun v => neverLost G s k v _
end Audit
