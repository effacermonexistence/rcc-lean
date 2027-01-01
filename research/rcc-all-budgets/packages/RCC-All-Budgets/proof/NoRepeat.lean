import NoCopies
namespace Panel.Small
open Arrow Arrow.Trains ReadGame
open scoped Classical
abbrev Seat := Fin 6
abbrev Phase := Fin 3
def site (i : Seat) : Fin 12 := ⟨i.val,by omega⟩
def arrive (i : Seat) (d : Bool) (a : Phase) :=
  (a.val+(if d then i.val else 12-i.val))%3
def pulse (d : Bool) (a : Phase) : World 12 :=
  ⟨d,_,shifted (by decide : 0<12)
    (legalRegular (by decide : 3≤3) (by decide : 3∣12)) (3-a.val)⟩

theorem signal (i : Seat) (d : Bool) (a : Phase) (t : Fin 12) :
    (channel 12).read (site i) (pulse d a) t = decide (t.val%3=arrive i d a) := by
  let w := pulse d a
  change listen 12 (row 12 w.2.val d 0) i.val t.val = _
  rw [tap (by decide : 3≤12) w.2.property d _ i.val (by omega)]
  change regular 3 (t.val+(if d then 12-i.val else i.val)+(3-a.val)) = _
  unfold regular arrive
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte,decide_eq_decide] <;> omega

def matchAt (i : Seat) (a : Phase) : Phase :=
  ⟨(a.val+2*i.val)%3,by omega⟩
theorem paired (i : Seat) (a : Phase) :
    (channel 12).read (site i) (pulse true a)=
    (channel 12).read (site i) (pulse false (matchAt i a)) := by
  funext t
  rw [signal,signal]
  have e : arrive i true a = arrive i false (matchAt i a) := by
    unfold arrive matchAt
    simp only [Bool.false_eq_true, ↓reduceIte];omega
  rw [e]

-- For any three distinct sites, their matching graphs on the six
-- period-three worlds connect all positive phases through shared negatives.
theorem bridge : ∀ i j k : Seat, i≠j → i≠k → j≠k →
    ∀ a b : Phase, a=b ∨
      matchAt i a=matchAt j b ∨ matchAt i a=matchAt k b ∨
      matchAt j a=matchAt i b ∨ matchAt j a=matchAt k b ∨
      matchAt k a=matchAt i b ∨ matchAt k a=matchAt j b := by
  decide +kernel

variable {A : Type}
def extract (u : World 12 → A) (i : Seat) :=
  ∃ g : Frame 12 → A, ∀ x, g ((channel 12).read (site i) x)=u x

theorem common {u : World 12 → A} {i : Seat} (h : extract u i) (a : Phase) :
    u (pulse true a)=u (pulse false (matchAt i a)) := by
  obtain ⟨g,k⟩ := h
  exact (k _).symm.trans ((congrArg g (paired i a)).trans (k _))

theorem constant {u : World 12 → A} (i j k : Seat) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (f : extract u i) (g : extract u j) (h : extract u k) (a b : Phase) :
    u (pulse true a)=u (pulse true b) := by
  have eq {v w : Seat} (hv : extract u v) (hw : extract u w) (e : matchAt v a=matchAt w b) :
      u (pulse true a)=u (pulse true b) := by
    rw [common hv a,common hw b,e]
  rcases bridge i j k ij ik jk a b with e|e|e|e|e|e|e
  · rw [e]
  · exact eq f g e
  · exact eq f h e
  · exact eq g f e
  · exact eq g h e
  · exact eq h f e
  exact eq h g e

-- Stronger than distinct partitions: not even a common first statistic
-- on three sites plus ONE further clean raw response suffices.
theorem blocked {u : World 12 → A} (i j k : Seat) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (f : extract u i) (g : extract u j) (h : extract u k)
    (pick : A → Seat) (decode : A → Frame 12 → Bool) :
    ¬∀ x : World 12, decode (u x) ((channel 12).read (site (pick (u x))) x)=x.1 := by
  intro good
  let x := pulse true 0
  let z := pick (u x)
  let a := matchAt z 0
  let y := pulse false a
  let b : Phase := ⟨(a.val+12-2*i.val)%3,by omega⟩
  have back : matchAt i b=a := by
    apply Fin.ext
    change ((a.val+12-2*i.val)%3+2*i.val)%3=a.val
    omega
  have same : u x=u y := by
    have e := (constant i j k ij ik jk f g h 0 b).trans (common f b)
    rw [back] at e
    exact e
  have s := good y
  rw [← same,show (channel 12).read (site (pick (u x))) y=
      (channel 12).read (site (pick (u x))) x from (paired z 0).symm,good x] at s
  exact (by decide : true≠false) s
def menu := line (n:=12) 3 (by decide)

theorem six :
    menu=[4,5,2,3,0,1] ∧ menu.Nodup ∧ noCopies menu ∧
    (∀ m, can (channel 12) menu 1 0 m ↔ 5≤m) := by
  have g : 3≤12 := by decide
  have w : 2*3≤12 := by decide
  have v : enough (channel 12) menu 1 0 :=
    fun x y ne => lineGap g w x y ne
  refine ⟨by decide,(plain w).1,?_,?_⟩
  · intro i a j r e
    have := insideLine w i a
    have := insideLine w j r
    exact privatePair g i j (by omega) (by omega) e
  intro m
  rw [frontier g (by decide) _]
  exact ⟨And.right,fun h => ⟨v,h⟩⟩
end Panel.Small
