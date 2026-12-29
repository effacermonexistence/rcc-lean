import Memory
namespace Replace.Plant
open Team
variable {S I : Type} (d : Plant S I) (D H : Nat)
-- Specification memory must be a function of actual reachable state.
-- No trusted device has to store this decoder.
def Graph (U : S → Prop) (read : S → Bool) (x : Node S) :=
  U x.1 ∧ x.2=read x.1
def Transport (U : S → Prop) (read : S → Bool) :=
  (∀ s,d.initial s → U s ∧ read s=false) ∧
  ∀ s c t,U s → d.move s c t → U t ∧ read t=d.flag (s,read s) c

theorem recoverTransport (h : d.Control D H) :
    ∃ U read, d.Transport U read ∧ d.reach=Graph U read := by
  obtain ⟨read,spec⟩ := d.recover h
  let U := fun s => d.reach (s,read s)
  have into (s b) (r : d.reach (s,b)) : U s ∧ read s=b :=
    ⟨by unfold U;rw [spec s b r];exact r,spec s b r⟩
  refine ⟨U,read,⟨fun s v => into s false (.start ⟨v,rfl⟩),
    fun s c t a e => into t _ (.more a ⟨c,e,rfl⟩)⟩,?_⟩
  funext x
  obtain ⟨s,b⟩ := x
  apply propext
  constructor
  · exact fun r => ⟨(into s b r).1,(into s b r).2.symm⟩
  · rintro ⟨v,p⟩
    change b=read s at p
    rw [p];exact v

-- The invariant may be taken to be precisely the reachable region.
theorem graphLaw :
    d.Control D H ↔ ∃ U read v w, d.Transport U read ∧
      d.Seal D H (Graph U read) v w := by
  constructor
  · intro h
    obtain ⟨U,read,t,r⟩ := d.recoverTransport D H h
    obtain ⟨W,v,w,q⟩ := (d.characterization D H).mp h
    refine ⟨U,read,v,w,t,?_⟩
    rw [←r]
    have inside (x) (a : d.reach x) : W x := by
      induction a with
      | start b => exact (q.init _ b).1
      | more _ e ih => exact (q.step _ _ ih e).1
    exact ⟨fun x a => ⟨.start a,(q.init _ a).2⟩,
      fun x a => q.guard _ (inside x a),
      fun x y a e => ⟨.more a e,(q.step _ _ (inside _ a) e).2⟩,
      Subrelation.wf (fun e => ⟨inside _ e.1,e.2⟩) q.growthRank,q.exitRank⟩
  · rintro ⟨U,a,v,w,_,q⟩
    exact (d.characterization D H).mpr ⟨_,v,w,q⟩

-- Both command histories may suffer errors. A common possible resulting
-- concrete state is enough to rule out exact worst-case transfer.
theorem collision {U read} (h : d.Transport U read) (x y t : S) (c k : Cmd)
    (a : U x) (b : U y) (e : d.move x c t) (f : d.move y k t) :
    d.flag (x,read x) c=d.flag (y,read y) k :=
  ((h.2 _ _ _ a e).2).symm.trans (h.2 _ _ _ b f).2

-- The stored distinction may be distributed. No assumption of nominal device overlap.
theorem lockTransfer (h : d.Control D H) (s t : S)
    (r : d.reach (s,true)) (p : d.off s=true) (e : d.move s .idle t) :
    d.off t=true :=
  (h.steps _ (t,true) r ⟨.idle,e,rfl⟩).1 p rfl
end Replace.Plant
