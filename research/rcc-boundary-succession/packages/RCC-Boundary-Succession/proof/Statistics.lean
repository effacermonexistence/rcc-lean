import LimitsAll
namespace Depth
open ReadGame Panel Inverse Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {x y : W} {T : List W} {b h r m t : Nat} {l : W → Nat}

def unanimous (y : W) (T : List W) (i : I) :=
  ∀ z ∈ y::T, C.read i z=C.read i y

omit [DecidableEq Y] in
theorem splitCounts (v : dispersed C s) (p : peers C x y T) (pos : 0<T.length) :
    count s (mixed C x y T)+count s (unanimous C y T)=count s (away C x y T) := by
  classical
  have must (i : I) (m : i ∈ s) (k : unanimous C y T i) : away C x y T i := by
    intro j g e
    have same := e.trans (k j g)
    obtain ⟨z,l⟩ := List.exists_mem_of_ne_nil T (by intro a;rw [a] at pos;contradiction)
    have zz : z ∈ y::T := List.mem_cons_of_mem _ l
    have ne : z≠y := by
      intro eq
      exact (List.nodup_cons.mp p.1).1 (eq ▸ l)
    exact v x y z (p.2 _ (List.mem_cons_self ..))
      (fun d => p.2 _ zz (congrArg C.value d.symm)) ne i m same
      (same.trans (k z zz).symm)
  clear v p
  induction s with
  | nil => rfl
  | cons i s ih =>
    have e := ih (fun j m => must _ (List.mem_cons_of_mem _ m))
    rw [cut (List.Perm.refl _),cut (List.Perm.refl _) (unanimous C y T),
      cut (List.Perm.refl _) (away C x y T)]
    by_cases a : unanimous C y T i
    · have o : ¬mixed C x y T i := fun k => k.2 a
      rw [fail o,hit a,hit (must i (by simp) a)];omega
    rw [fail a]
    by_cases w : away C x y T i
    · rw [hit w,hit (show mixed C x y T i from ⟨w,a⟩)];omega
    rw [fail w,fail (show ¬mixed C x y T i from fun j => w j.1)];omega

-- For positive slack this uses only cross agreements and monochromatic
-- unanimity frequencies. It does not use a tree or inspect location IDs.
noncomputable def compressedFee (s : List I) (b h : Nat) (x y : W) (T : List W) :=
  let left := s.length-weight (agreeCount C s x) (y::T)
  let discounted := left-(h+min b (count s (unanimous C y T)))
  (b+1-discounted+T.length-1)/T.length

theorem statistic (v : dispersed C s) (p : peers C x y T) (pos : 0<T.length) (b h : Nat) :
    price C s b h x y T=compressedFee C s b h x y T := by
  have e := hist C v p
  have k := splitCounts C v p pos
  have q : max (count s (mixed C x y T)-h) (count s (away C x y T)-(b+h))=
      s.length-weight (agreeCount C s x) (y::T)-(h+min b (count s (unanimous C y T))) := by omega
  unfold price fee compressedFee
  rw [q]

theorem positive (v : dispersed C s) (pos : 0<r) :
    can C s b h (2*b+h+1+r) ↔ enough C s b h ∧
    ∀ x y T, peers C x y T → 0<T.length → compressedFee C s b h x y T≤r := by
  rw [allSlack C v,priceForm]
  apply and_congr_right
  intro _
  constructor
  · intro a x y T p u
    rw [←statistic C v p u]
    exact a.2 _ _ _ p u
  intro a
  refine ⟨fun e => False.elim (by omega),?_⟩
  intro x y T p u
  rw [statistic C v p u]
  exact a _ _ _ p u

-- No favorable choice among permitted coordinates is needed.
-- At reachable certified states every permitted query is winning.
theorem policy (g : dispersed C s) (d : ready C s l b h)
    (v : bank C s l b h r t) (k : shield C s l b h r t)
    (clk : safe C l b r t) (time : m+1+t=2*b+h+1+r)
    (active : ¬close C b l) :
    (∃ i ∈ s, permitted C l b r t i) ∧
    ∀ i u, s.Perm (i::u) → (permitted C l b r t i ↔
      (∀ a, win C b m u (bump C l i a) h) ∧ (0<h → win C b m u l (h-1))) := by
  refine ⟨Depth.select C v k clk d active,?_⟩
  intro i u p
  have gg : dispersed C u :=
    fun x y z a f j b' mem => g _ _ _ a f j _ (p.mem_iff.mpr (List.mem_cons_of_mem _ mem))
  constructor
  · intro q
    exact ⟨fun a => run C gg (shift C p d a) (bankStep C v g p a)
      (shieldStep C k p g clk a) (spend C clk q a) (by omega),
      fun a => run C gg (discard C p d a) (bankHole C v p a)
      (shieldHole C k p a) clk (by omega)⟩
  exact fun w => mandatory C (by omega) w.1
end Depth
