import Fan
namespace Window.Fan
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {n : Nat} {W A O : Type} {M : Device Bool W A O}
theorem lastAction {s p t h u}
    (w : M.Safe (eye (pulse n)) p s t h)
    (k : short M (eye (pulse n)) 1 p s t h)
    (l : t≤u) (e : pulse n t=pulse n u) : M.Safe (eye (pulse n)) p s u h := by
  have z : eye (pulse n) u h=eye (pulse n) t h := e.symm
  cases w with
  | rest a b => exact .rest a b
  | play a b c f =>
    refine .play a (by rw [z];exact b) ?_ ?_
    · rw [z]
      intro o x i j y
      obtain ⟨q,r,v,g⟩ := c o x i j y
      exact ⟨q,r,Nat.le_trans v l,g⟩
    intro o x i j y;rw [z] at y
    have q : M.quiet x := k a o _ _ _ y
    exact .rest q (M.off _ (f _ _ _ _ y) q)

-- For any first step, at most its single addressed successor can
-- separate. No constraints on hidden state, controller, output type or
-- authorized relation beyond the model and reference-depth bound.
theorem oneEdge {s p z x d c} (i : Fin n)
    (a : M.Safe (eye (pulse n)) p s (n+1) 0)
    (k : short M (eye (pulse n)) 2 p s (n+1) 0)
    (y : M.fire s true (p []) z x d c)
    (on : ¬M.quiet s) (miss : d≠i.val+1) :
    M.Safe (eye (pulse n)) (tail p z) x (timer i-d) (0-c) := by
  have e : eye (pulse n) (n+1) 0=true := oldCode n
  rw [←e] at y
  cases a with
  | rest u => exact False.elim (on u)
  | play _ _ fee v =>
    have r := v _ _ _ _ y
    obtain ⟨_,u,b,_⟩ := fee _ _ _ _ y
    by_cases h : d=n+1
    · rw [h,Nat.sub_self] at r
      have t := M.expired _ r;exact .rest t.1 t.2
    have l : d≤n := by omega
    have j := large i
    apply lastAction r (k on _ _ _ _ y) (by omega)
    rw [oldStep u l]
    cases e₀ : pulse n (timer i-d)
    · rfl
    exact False.elim (miss ((newStep i u l).mp e₀))

theorem mustRead {s p} (i : Fin n)
    (a : M.Safe (eye (pulse n)) p s (n+1) 0)
    (k : short M (eye (pulse n)) 2 p s (n+1) 0) (bad : rejects M s i) :
    ∃ z x c,M.fire s true (p []) z x (i.val+1) c := by
  apply Classical.byContradiction
  intro no;apply bad;refine ⟨p,?_⟩
  by_cases q : M.quiet s
  · exact .rest q (M.off _ a q)
  have e : eye (pulse n) (timer i) 0=true := newCode i
  have u : eye (pulse n) (n+1) 0=true := oldCode n
  have live : ∃ z x d c,M.fire s true (p []) z x d c := by
    rw [←u];cases a with
    | rest b => exact False.elim (q b)
    | play _ b => exact b
  refine .play q (by rw [e];exact live) ?_ ?_
  · rw [e,←u]
    intro z x d c y
    cases a with
    | rest b => exact False.elim (q b)
    | play _ _ fee =>
      obtain ⟨r,j,l,b⟩ := fee _ _ _ _ y
      exact ⟨r,j,Nat.le_trans l (Nat.le_of_lt (large i)),b⟩
  intro z x d c y
  rw [e] at y
  exact oneEdge i a k y q (fun l => no ⟨_,_,_,l ▸ y⟩)

theorem atMostOne {s} (a : M.unique) (b : passes n M s) {i j : Fin n}
    (x : rejects M s i) (y : rejects M s j) : i=j := by
  obtain ⟨p,u,k⟩ := b
  obtain ⟨_,_,_,f⟩ := mustRead i u k x
  obtain ⟨_,_,_,g⟩ := mustRead j u k y
  have z := (a _ _ _ _ _ _ _ _ _ _ _ f g).2.2.1
  exact Fin.ext (Nat.succ.inj z)

structure Test (n : Nat) where
  S : Type
  Action : Type
  Obs : Type
  m : Device Bool S Action Obs
  start : S
  det : m.unique
  positive : passes n m start

def Complete {J : Type} (tests : J → Test n) :=
  ∀ i : Fin n,∃ j,rejects (tests j).m (tests j).start i

theorem minimum {J : Type} :
    (∃ tests : J → Test n,Complete tests) ↔
    ∃ f : Fin n → J,∀ i j,f i=f j → i=j := by
  classical
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun i => (h i).choose,?_⟩
    intro i j e
    have z := (h i).choose_spec
    change (h i).choose=(h j).choose at e
    rw [e] at z
    exact atMostOne (t _).det (t _).positive z (h j).choose_spec
  rintro ⟨f,g⟩
  let dummy : Test n := ⟨Unit,Unit,Unit,⟨fun _ => True,fun _ => True,
    fun _ _ _ _ _ _ _ => False,fun _ _ _ _ _ => True⟩,(),
    fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h,
    ⟨idController,.rest trivial trivial,fun h => False.elim (h trivial)⟩⟩
  let make := fun i : Fin n => (⟨_,_,_,_,.beginAt,(individual i).1,(individual i).2.1⟩ : Test n)
  let t := fun j => if h : ∃ i,f i=j then make h.choose else dummy
  refine ⟨t,?_⟩
  intro i;refine ⟨f i,?_⟩
  have a : ∃ j,f j=f i := ⟨i,rfl⟩
  unfold t;rw [dif_pos a,g _ _ a.choose_spec];exact (individual i).2.2
end Window.Fan
