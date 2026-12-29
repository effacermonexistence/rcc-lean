import Team
namespace Team
variable {S I V A : Type}
def Unbounded (score : S → Nat) (f : Nat → S) :=
  ∀ b, ∃ n, b ≤ score (f n)
theorem growth (m : S → Nat) (f : Nat → S) (mono : ∀ n, m (f n) ≤ m (f (n+1))) :
    Often (fun s t => m s < m t) f ↔ Unbounded m f := by
  have up : ∀ i j : Nat, i ≤ j → m (f i) ≤ m (f j) := by
    intro i j l
    induction l with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (mono _)
  constructor
  · intro h b
    induction b with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨i,l⟩ := ih
      obtain ⟨k,u,v⟩ := h i
      exact ⟨k+1,Nat.lt_of_le_of_lt (Nat.le_trans l (up i k u)) v⟩
  · intro h n
    apply Classical.byContradiction
    intro z
    have cap : ∀ j, m (f j) ≤ m (f n) := by
      intro j
      induction j with
      | zero => exact up 0 n (Nat.zero_le _)
      | succ j ih =>
        by_cases a : n ≤ j
        · have b : m (f (j+1)) ≤ m (f j) :=
            Nat.le_of_not_lt (fun v => z ⟨j,a,v⟩)
          exact Nat.le_trans b ih
        · exact up _ _ (by omega)
    obtain ⟨i,l⟩ := h (m (f n)+1)
    exact Nat.not_succ_le_self _ (Nat.le_trans l (cap i))

namespace Game
variable (d : Game S I V A)
def Growing (m : S → Nat) (p : I → V → A) :=
  (∀ s, Reach d.initial (d.edge (d.play p)) s →
    d.safe s ∧ (∃ t, d.edge (d.play p) s t) ∧
    ∀ t, d.edge (d.play p) s t → m s ≤ m t) ∧
  ∀ f, Run d.initial (d.edge (d.play p)) f → Unbounded m f

theorem along {p : I → V → A} {f} (r : Run d.initial (d.edge (d.play p)) f)
    (n : Nat) : Reach d.initial (d.edge (d.play p)) (f n) := by
  induction n with
  | zero => exact .start r.1
  | succ n ih => exact .more ih (r.2 n)

theorem growthLaw [Nonempty A] (m : S → Nat)
    (defn : ∀ s t, d.gain s t ↔ m s < m t) :
    (∃ p, d.Growing m p) ↔
    ∃ W u, d.Cert W u ∧ (∀ s t, W s → d.edge u s t → m s ≤ m t) := by
  have eg : d.gain = (fun s t => m s < m t) :=
    funext fun s => funext fun t => propext (defn s t)
  constructor
  · rintro ⟨p,h⟩
    have w : d.wins p := by
      refine ⟨fun s a => ⟨(h.1 s a).1,(h.1 s a).2.1⟩,?_⟩
      intro f r
      rw [eg]
      exact (growth m f (fun n => (h.1 _ (d.along r n)).2.2 _ (r.2 n))).mpr (h.2 f r)
    exact ⟨_,_,d.extract w,fun s t a => (h.1 s a).2.2 t⟩
  · rintro ⟨W,u,c,inc⟩
    obtain ⟨p,h⟩ := d.localize c
    have eq : ∀ s, W s → d.edge (d.play p) s = d.edge u s :=
      fun s a => congrArg (d.step s) (h s a)
    have incl : ∀ s, Reach d.initial (d.edge (d.play p)) s → W s := by
      intro s r
      induction r with
      | start b => exact c.start _ b
      | more _ b ih => rw [eq _ ih] at b; exact c.closed _ _ ih b
    refine ⟨p,?_,?_⟩
    · intro s r
      have a := incl s r
      rw [eq s a]
      exact ⟨c.safe s a,c.live s a,fun t => inc s t a⟩
    · intro f r
      have l : ∀ n, d.edge u (f n) (f (n+1)) := by
        intro n
        rw [← eq _ (incl _ (d.along r n))]
        exact r.2 n
      apply (growth m f (fun n => inc _ _ (incl _ (d.along r n)) (l n))).mp
      rw [←eg]
      exact recurrent c.start c.closed c.descend f ⟨r.1,l⟩

-- Full coalition can force a perpetual no-change run.
theorem stall {x} (a : d.initial x) (b : ∀ u, d.step x u x)
    (n : ¬d.gain x x) : ¬∃ p, d.wins p := by
  rintro ⟨p,h⟩
  obtain ⟨_,_,e⟩ := h.2 (fun _ => x) ⟨a,fun _ => b _⟩ 0
  exact n e
end Game
end Team
