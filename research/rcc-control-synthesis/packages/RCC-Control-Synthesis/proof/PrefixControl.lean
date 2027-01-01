import OriginSpine
namespace PrefixControl
open Spine Horizon OriginSpine
variable {S V A : Type}

-- A timing constraint may depend on true state. A decision can only
-- be made where it actually meets the constraint on the whole cell.
def reads (W : S → Prop) (sig : S → Stream V) (u : S → A) (whenOK : S → Nat → Prop) :=
  ∃ f : Rule V A, ∀ s, W s → ∃ n, whenOK s n ∧ first f (sig s) n (u s)
def localTest (W : S → Prop) (sig : S → Stream V) (u : S → A) (whenOK : S → Nat → Prop) :=
  ∀ s, W s → ∃ n, ∀ t, W t → view (sig t) n=view (sig s) n →
    whenOK t n ∧ u s=u t

theorem readIff (W : S → Prop) (sig : S → Stream V) (u : S → A)
    (whenOK : S → Nat → Prop) :
    reads W sig u whenOK ↔ localTest W sig u whenOK := by
  constructor
  · rintro ⟨f,h⟩ s a
    obtain ⟨n,_,k⟩ := h s a
    refine ⟨n,?_⟩
    intro t b e
    obtain ⟨m,ok,y⟩ := h t b
    have r := unique (transport e k) y
    exact ⟨r.1.symm ▸ ok,r.2⟩
  intro h
  by_cases nonempty : ∃ s,W s
  · obtain ⟨s,z⟩ := nonempty
    let d := passive (fun x : {x // W x} => sig x.val)
      (fun x n a => whenOK x.val n ∧ a=u x.val) ⟨⟨s,z⟩⟩
    have can : certificate d := by
      apply (cell ..).mpr
      intro x
      obtain ⟨n,b⟩ := h _ x.property
      exact ⟨n,u x.val,fun t => b _ t.property⟩
    obtain ⟨f,g⟩ := synthesize d can
    refine ⟨f,?_⟩
    intro x a
    have r : good d f ⟨x,a⟩ := g.1.1 _ (.start trivial)
    obtain ⟨_,n,b,k,_⟩ := r.1
    have pair : whenOK x n ∧ b=u x := r.2 _ _ k _ rfl
    exact ⟨n,pair.1,pair.2 ▸ k⟩
  exact ⟨fun _ _ => none,fun s a => False.elim (nonempty ⟨s,a⟩)⟩

theorem restrictReads {W X : S → Prop} {sig : S → Stream V} {u : S → A}
    {cost : S → Nat → Prop} (h : reads W sig u cost)
    (incl : ∀ s,X s → W s) : reads X sig u cost := by
  obtain ⟨f,b⟩ := h
  exact ⟨f,fun s a => b s (incl s a)⟩

abbrev Occurrence (L : Language V) := {p : Bool × Stream V // L p.1 p.2}
def ask (L : Language V) (whenOK : Nat → Prop) (live : ∃ b x, L b x) :=
  passive (fun s : Occurrence L => s.val.2)
    (fun s n a => whenOK n ∧ a=s.val.1)
    (by obtain ⟨b,x,h⟩ := live;exact ⟨⟨(b,x),h⟩⟩)

theorem onlineIff (L : Language V) (live : ∃ b x, L b x) :
    certificate (ask L (fun _ => True) live) ↔ online L := by
  rw [ask,cell,Horizon.each]
  constructor
  · intro h b x ok near
    obtain ⟨n,a,s⟩ := h ⟨(b,x),ok⟩
    obtain ⟨z,g,e⟩ := near n
    have p : a=b := (s ⟨(b,x),ok⟩ rfl).2
    have q : a=(!b) := (s ⟨(!b,z),g⟩ e).2
    have k := p.symm.trans q
    cases b <;> contradiction
  intro h s
  obtain ⟨n,k⟩ := Classical.not_forall.mp (h _ _ s.property)
  refine ⟨n,s.val.1,?_⟩
  intro t g
  refine ⟨trivial,?_⟩
  apply Classical.byContradiction
  intro ne
  have neq : t.val.1=(!s.val.1) := by
    cases a : s.val.1 <;> cases b : t.val.1 <;> simp_all
  exact k ⟨_,neq ▸ t.property,g⟩

theorem fixedIff (L : Language V) (live : ∃ b x, L b x) (N : Nat) :
    certificate (ask L (fun n => n=N) live) ↔ byN L N := by
  rw [ask,cell,Horizon.common]
  constructor
  · rintro h ⟨x,y,u,v,e⟩
    obtain ⟨n,a,g⟩ := h ⟨(true,x),u⟩
    have l := g ⟨(true,x),u⟩ rfl
    obtain ⟨rfl,rfl⟩ := l
    exact Bool.noConfusion (g ⟨(false,y),v⟩ e.symm).2
  intro no s
  refine ⟨N,s.val.1,?_⟩
  rintro ⟨⟨b,y⟩,v⟩ e
  rcases s with ⟨⟨a,x⟩,u⟩
  refine ⟨rfl,?_⟩
  change a=b
  cases a <;> cases b
  · rfl
  · exact False.elim (no ⟨y,x,v,u,e⟩)
  · exact False.elim (no ⟨x,y,u,v,e.symm⟩)
  rfl

theorem retryIff (L : Language V) (live : ∃ b x, L b x) :
    realizable (ask L (fun _ => True) live) ↔
    RetryBoundary.repairable L ∧ RetryBoundary.repairable (RetryBoundary.dual L) := by
  rw [Spine.exact,onlineIff,RetryBoundary.split]

theorem parents :
    offline PromiseGap.original ∧
    ¬certificate (ask PromiseGap.original (fun _ => True) ⟨_,_,PromiseGap.realLoss⟩) :=
  ⟨PromiseGap.completeLog,fun h => PromiseGap.notOnline ((onlineIff ..).mp h)⟩
end PrefixControl
