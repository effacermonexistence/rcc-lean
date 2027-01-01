import PrefixControl
namespace ProtectedGrowth
open Team Human PrefixControl
variable {S I V A O B : Type}
abbrev Feed (V : Type) := Horizon.Stream V
abbrev System (S I V A O B : Type) := Human.Plant S I (Feed V) A (Feed O) B

-- A resource constraint on observation, not a free wall clock.
-- Windows are checked for an entire indistinguishable class.
structure Limits (S I : Type) where
  normal : I → S → Nat → Prop
  response : S → Nat → Prop

variable (d : System S I V A O B) (l : Limits S I)

-- p and q describe the outputs. On every relevant state those
-- outputs must be realized by the first decision of local readers.
def operational :=
  ∃ p q, d.normal.Growing d.score p ∧
    (∀ s t, d.region p s → d.normal.edge (d.normal.play p) s t → d.allowed s t) ∧
    d.ready (d.region p) q ∧
    (∀ i, reads (d.region p) (d.normal.view i) (fun s => d.normal.play p s i) (l.normal i)) ∧
    reads (Reach (d.region p) (d.react q)) d.seen (fun s => q (d.seen s)) l.response

-- Local conditions plus response reserves. q is one common response
-- labelling, not a different function at each possible request state.
def certificate :=
  ∃ W u q v w,
    (∀ s, d.normal.initial s → W s) ∧
    (∀ s, W s → d.normal.safe s ∧ ∃ t, d.normal.edge u s t) ∧
    (∀ s t, W s → d.normal.edge u s t → W t ∧ d.score s ≤ d.score t ∧ d.allowed s t) ∧
    WellFounded (Quiet W (d.normal.edge u) d.normal.gain) ∧
    (∀ i, localTest W (d.normal.view i) (fun s => u s i) (l.normal i)) ∧
    (∀ s, Reach W (d.react q) s → d.rules q s) ∧
    Rank W (d.react q) d.time d.deadline v ∧
    Rank W (d.react q) d.exposure d.margin w ∧
    localTest (Reach W (d.react q)) d.seen (fun s => q (d.seen s)) l.response

theorem extract : operational d l → certificate d l := by
  rintro ⟨p,q,h,allow,ready,a,b⟩
  have win : d.normal.wins p := by
    refine ⟨fun s r => ⟨(h.1 s r).1,(h.1 s r).2.1⟩,?_⟩
    intro f r n
    have g := (growth d.score f (fun j => (h.1 _ (d.normal.along r j)).2.2 _ (r.2 j))).mpr (h.2 f r)
    obtain ⟨k,m,t⟩ := g n
    exact ⟨k,m,(d.definesGain ..).mpr t⟩
  obtain ⟨v,c⟩ := (exactBudget ..).mp ready.2.1
  obtain ⟨w,e⟩ := (exactBudget ..).mp ready.2.2
  have cert := d.normal.extract win
  exact ⟨d.region p,d.normal.play p,q,v,w,cert.start,win.1,
    fun s t y j => ⟨cert.closed _ _ y j,(h.1 _ y).2.2 _ j,allow _ _ y j⟩,
    cert.descend,fun i => (readIff ..).mp (a i),ready.1,c,e,(readIff ..).mp b⟩

theorem implement [Nonempty A] : certificate d l → operational d l := by
  rintro ⟨W,u,q,v,w,seed,safe,step,wf,cells,rules,time,energy,stop⟩
  have c : d.normal.Cert W u := by
    refine ⟨seed,fun s k => (safe s k).1,?_,fun s k => (safe s k).2,
      fun s t h e => (step s t h e).1,wf⟩
    intro i s t h g eq
    obtain ⟨n,ok⟩ := cells i s h
    exact (ok t g (congrArg (fun x => Horizon.view x n) eq.symm)).2
  obtain ⟨p,same⟩ := d.normal.localize c
  have matchEdge (s) (a : W s) :
      d.normal.edge (d.normal.play p) s = d.normal.edge u s :=
    congrArg (d.normal.step s) (same s a)
  have inside (s) (a : d.region p s) : W s := by
    induction a with
    | start e => exact seed _ e
    | more _ j ih =>
      rw [matchEdge _ ih] at j
      exact (step _ _ ih j).1
  have reserve : d.ready W q :=
    ⟨rules,(exactBudget ..).mpr ⟨v,time⟩,(exactBudget ..).mpr ⟨w,energy⟩⟩
  refine ⟨p,q,⟨?_,?_⟩,?_,d.shrink reserve inside,?_,?_⟩
  · intro s h
    have k := inside _ h
    rw [matchEdge s k]
    exact ⟨(safe s k).1,(safe s k).2,fun t j => (step _ _ k j).2.1⟩
  · intro f run
    have lift (n : Nat) : d.normal.edge u (f n) (f (n+1)) := by
      rw [←matchEdge _ (inside _ (d.normal.along run n))]
      exact run.2 n
    have again := recurrent c.start c.closed wf f ⟨run.1,lift⟩
    apply (growth d.score f (fun n =>
      (step _ _ (inside _ (d.normal.along run n)) (lift n)).2.1)).mp
    intro n
    obtain ⟨j,t,a⟩ := again n
    exact ⟨j,t,(d.definesGain ..).mp a⟩
  · intro s t h e
    rw [matchEdge _ (inside _ h)] at e
    exact (step s t (inside _ h) e).2.2
  · intro i
    apply (readIff ..).mpr
    intro s h
    obtain ⟨n,good⟩ := cells i s (inside _ h)
    refine ⟨n,?_⟩
    intro t a e
    dsimp only
    rw [same _ (inside _ h),same _ (inside _ a)]
    exact good t (inside _ a) e
  apply restrictReads ((readIff ..).mpr stop)
  intro s h
  induction h with
  | start e => exact .start (inside _ e)
  | more _ e ih => exact .more ih e

theorem exact [Nonempty A] : operational d l ↔ certificate d l :=
  ⟨extract d l,implement d l⟩

theorem legacy [Nonempty A] (h : certificate d l) : d.control ∧ d.witness := by
  obtain ⟨p,q,a,b,c,_⟩ := implement d l h
  have k : d.control := ⟨p,q,a,b,c⟩
  exact ⟨k,(d.law).mp k⟩

theorem sustainedStop [Nonempty A] (h : certificate d l) :
    ∃ p q, d.normal.Growing d.score p ∧
      (∀ i, reads (d.region p) (d.normal.view i) (fun s => d.normal.play p s i) (l.normal i)) ∧
      reads (Reach (d.region p) (d.react q)) d.seen (fun s => q (d.seen s)) l.response ∧
      Human.Bounded (d.region p) (d.react q) d.exposure d.margin ∧
      ∀ f : Nat → S, d.region p (f 0) → (∀ i, d.react q (f i) (f (i+1))) →
        ∃ i, i≤d.deadline (f 0) ∧ ∀ j, i≤j → d.halted (f j) := by
  obtain ⟨p,q,a,_,c,m,n⟩ := implement d l h
  exact ⟨p,q,a,m,n,c.2.2,d.stops c⟩
end ProtectedGrowth
