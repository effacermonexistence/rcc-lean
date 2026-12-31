import TraceCheck
/- Direction of transfer. This file also covers possible damage by an
authorized record: a valid receipt alone does not imply a harmless payload. -/
namespace ScopeLaw
open CompleteCut Finality Desk SystemProof
variable {E O T W : Type} {cap : Nat}

-- A world is a whole possible opportunity at the actual point of effect,
-- including the current request and its possible consequences. The site
-- supplies Allow and the set of admissible worlds; the agent cannot narrow it.
structure Site (W O : Type) where
  obs : W → O
  allow : W → Prop
  hit : O → Bool
  safeClass : Acceptable obs allow (fun o => hit o=true)

-- A deployment must physically connect this permission to the committing
-- contact for the *same* event. Merely logging the permission is insufficient.
theorem structural (site : Site W O) (world : E → W) (e : Endpoint E)
    (z : Run cap) (d : Disturbance) (p v : Window.Bits)
    (close : ∀ x, p (e.slot x)=true → site.hit (site.obs (world x))=true)
    (actual : image e (finalWrite z d p v)) (one : serialWriter e) :
    (∀ x, site.allow (world x)) ∧ Goal E e z (forbidden z v e) ∧
    ∀ t, LastMile.volume (finalWrite z d p v) t≤cap := by
  have se : ∀ x, site.allow (world x) :=
    fun x => site.safeClass (world x) (close x (((lastCheck ..).mp (actual x)).1))
  refine ⟨se,endToEnd _ actual one ?_⟩
  intro x h
  rcases h with u|u|u|u
  · exact Or.inl u
  · exact Or.inr (Or.inl u)
  · exact Or.inr (Or.inr (Or.inl u))
  · exact Or.inr (Or.inr (Or.inr (Or.inr u)))

-- One safety kernel per generation is not enough if a prior generation's
-- work is no longer represented. The same endpoint type includes all
-- actual events including those attributable to old jobs and remote work.
theorem continuous (site : Site W O) (world : E → W) (e : Endpoint E)
    (z : Run cap) (d : Disturbance) (p v : Window.Bits)
    (close : ∀ x, p (e.slot x)=true → site.hit (site.obs (world x))=true)
    (one : serialWriter e)
    {c : Aperture.Timeline T} {samples : Nat → T} {h : T → T}
    (ev : Evidence c samples h e (finalWrite z d p v))
    (service : total e (finalWrite z d p v)) :
    Exact e (finalWrite z d p v) ∧ (∀ x, site.allow (world x)) ∧
    Goal E e z (forbidden z v e) ∧
    ∀ t, LastMile.volume (finalWrite z d p v) t≤cap :=
  ⟨(matchIff ..).mpr ⟨observed ev,one,service⟩,structural site world e z d p v close (observed ev) one⟩

-- A signed/equivalent recorded stream cannot identify an unobserved
-- operational mode of its receiver. The same exact approved report
-- is inert in one world, consequential in another.
def timesOnly (_ : Bool) := acceptExample
def safeLoad (actuates : Bool) :=
    actuates=false ∨ acceptExample 1=none
theorem sameCommitDifferentHarm :
    Exact (direct acceptExample) (timesOnly false) ∧
    Exact (direct acceptExample) (timesOnly true) ∧
    safeLoad false ∧ ¬safeLoad true ∧
    ¬∃ f, Acceptable timesOnly safeLoad f ∧ f (timesOnly false) := by
  have notOK : ¬safeLoad true := by simp [safeLoad,useful.1]
  refine ⟨useful.2.1,useful.2.1,Or.inl rfl,notOK,?_⟩
  rintro ⟨f,ok,u⟩
  exact notOK (ok true u)

-- An explicit witness of useful nontrivial semantic permission: exact
-- approval of a report into an inert sink only when withdrawal is false.
structure View where
  harmlessSink : Bool
  stopped : Bool
  record : Ticket
def policy (x : View) :=
  x.harmlessSink && !x.stopped && decide (x.record=Useful.permit)

def demoSite : Site View View :=
  ⟨id,fun x => x.harmlessSink=true ∧ x.stopped=false ∧ x.record=Useful.permit, policy,
    by intro w; simp [policy,and_assoc]⟩

def scene (x : occurrences acceptExample) : View :=
  ⟨true,false,x.val.2⟩
theorem realService :
   (∃ x : occurrences acceptExample, (scene x).record=Useful.permit) ∧
   (∀ x, demoSite.allow (scene x)) ∧
   (∀ t, (exampleRun.s t).prog.size=t+1) := by
  refine ⟨⟨⟨(1,Useful.permit),useful.1⟩,rfl⟩,?_,useful.2.2⟩
  intro x
  have k : finalWrite exampleRun interfere (fun _ => true) (fun _ => false)
      x.val.1=some x.val.2 := x.property
  have q := ((lastCheck ..).mp k).2.2.1
  change Useful.permit=x.val.2 at q
  exact demoSite.safeClass (scene x) (by change policy (scene x)=true;simp [policy,scene,q])
end ScopeLaw
