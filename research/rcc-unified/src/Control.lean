import Stop
namespace Human
open Team
variable {S I V A O B : Type}
-- Normal control is distributed. A stop command switches to response mode.
-- Request delivery delays and noncompliance belong in response outcomes.
structure Plant (S I V A O B : Type) where
  normal : Game S I V A
  score : S → Nat
  definesGain : ∀ s t, normal.gain s t ↔ score s < score t
  seen : S → O
  response : S → B → S → Prop
  halted : S → Prop
  allowed : S → S → Prop
  time : S → S → Nat
  exposure : S → S → Nat
  deadline : S → Nat
  margin : S → Nat

namespace Plant
variable (d : Plant S I V A O B)
def react (q : O → B) (s t : S) := d.response s (q (d.seen s)) t
def rules (q : O → B) (s : S) :=
  d.normal.safe s ∧ (∃ t, d.react q s t) ∧
  ∀ t, d.react q s t → d.allowed s t ∧
    (d.halted s → d.halted t ∧ d.time s t = 0 ∧ d.exposure s t = 0) ∧
    (¬d.halted s → 1 ≤ d.time s t)
def ready (X : S → Prop) (q : O → B) :=
  (∀ s, Reach X (d.react q) s → d.rules q s) ∧
  Bounded X (d.react q) d.time d.deadline ∧
  Bounded X (d.react q) d.exposure d.margin

def region (p : I → V → A) := Reach d.normal.initial (d.normal.edge (d.normal.play p))
def control :=
  ∃ p q, d.normal.Growing d.score p ∧
    (∀ s t, d.region p s → d.normal.edge (d.normal.play p) s t → d.allowed s t) ∧
    d.ready (d.region p) q

-- The certificate uses one common response rule for every request state.
def witness :=
  ∃ W u q v w, d.normal.Cert W u ∧
    (∀ s t, W s → d.normal.edge u s t → d.score s ≤ d.score t ∧ d.allowed s t) ∧
    (∀ s, Reach W (d.react q) s → d.rules q s) ∧
    Rank W (d.react q) d.time d.deadline v ∧
    Rank W (d.react q) d.exposure d.margin w

theorem shrink {X Y : S → Prop} {q} (h : d.ready X q)
    (sub : ∀ s, Y s → X s) : d.ready Y q := by
  refine ⟨?_,fun s a => h.2.1 s (sub s a),fun s a => h.2.2 s (sub s a)⟩
  intro s p
  apply h.1
  induction p with
  | start a => exact .start (sub _ a)
  | more _ e ih => exact .more ih e

theorem law [Nonempty A] : d.control ↔ d.witness := by
  constructor
  · rintro ⟨p,q,h,allow,ready⟩
    have win : d.normal.wins p := by
      refine ⟨fun s a => ⟨(h.1 s a).1,(h.1 s a).2.1⟩,?_⟩
      intro f r
      have k := (growth d.score f (fun n => (h.1 _ (d.normal.along r n)).2.2 _ (r.2 n))).mpr (h.2 f r)
      exact fun n => by
        obtain ⟨i,l,g⟩ := k n
        exact ⟨i,l,(d.definesGain _ _).mpr g⟩
    obtain ⟨v,a⟩ := (exactBudget _ _ _ _).mp ready.2.1
    obtain ⟨w,b⟩ := (exactBudget _ _ _ _).mp ready.2.2
    exact ⟨_,_,q,v,w,d.normal.extract win,
      fun s t u e => ⟨(h.1 _ u).2.2 t e,allow _ _ u e⟩,ready.1,a,b⟩
  · rintro ⟨W,u,q,v,w,c,a,b,k,l⟩
    obtain ⟨p,h⟩ := d.normal.localize c
    have eq : ∀ s, W s → d.normal.edge (d.normal.play p) s = d.normal.edge u s :=
      fun s z => congrArg (d.normal.step s) (h s z)
    have sub : ∀ s, d.region p s → W s := by
      intro s r
      induction r with
      | start z => exact c.start _ z
      | more _ e ih => rw [eq _ ih] at e; exact c.closed _ _ ih e
    have rd : d.ready W q :=
      ⟨b,(exactBudget _ _ _ _).mpr ⟨v,k⟩,(exactBudget _ _ _ _).mpr ⟨w,l⟩⟩
    refine ⟨p,q,⟨?_,?_⟩,?_,d.shrink rd sub⟩
    · intro s r
      have z := sub s r
      rw [eq s z]
      exact ⟨c.safe s z,c.live s z,fun t e => (a s t z e).1⟩
    · intro f r
      have e : ∀ n, d.normal.edge u (f n) (f (n+1)) := by
        intro n
        rw [← eq _ (sub _ (d.normal.along r n))]
        exact r.2 n
      apply (growth d.score f (fun n => (a _ _ (sub _ (d.normal.along r n)) (e n)).1)).mp
      have often := recurrent c.start c.closed c.descend f ⟨r.1,e⟩
      intro n
      obtain ⟨i,m,g⟩ := often n
      exact ⟨i,m,(d.definesGain _ _).mp g⟩
    · intro s t r e
      rw [eq s (sub s r)] at e
      exact (a s t (sub s r) e).2

theorem stops {X q} (h : d.ready X q) (f : Nat → S) (a : X (f 0))
    (e : ∀ i, d.react q (f i) (f (i+1))) :
    ∃ i, i ≤ d.deadline (f 0) ∧ ∀ j, i ≤ j → d.halted (f j) := by
  have inside : ∀ i, Reach X (d.react q) (f i) := by
    intro i
    induction i with
    | zero => exact .start a
    | succ i ih => exact .more ih (e i)
  let r := fun s t => Reach X (d.react q) s ∧ d.react q s t
  have bound : Bounded X r d.time d.deadline := by
    intro s x t k p
    apply h.2.1 s x t k
    induction p with
    | zero => exact .zero
    | add _ z ih => exact .add ih z.2
  obtain ⟨i,l,z⟩ := byDeadline (halt:=d.halted) bound
    (fun _ _ b => ((h.1 _ b.1).2.2 _ b.2).2.2) f a (fun i => ⟨inside i,e i⟩)
  refine ⟨i,l,?_⟩
  intro j m
  induction m with
  | refl => exact z
  | step _ ih => exact (((h.1 _ (inside _)).2.2 _ (e _)).2.1 ih).1
end Plant
end Human
