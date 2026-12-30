import ScheduleTail
namespace Drain.Queue
variable {I : Type} [DecidableEq I]
structure Job (I : Type) where
  demand : I → Nat
  reserve : Nat
def mandatory (w : Job I) (i : I) := w.demand i-w.reserve
def fits (L : List I) (B : Job I → Prop) (D : Nat) :=
  ∃ p : Word I,p.length≤D ∧ ∀ w,B w → serves L p w.demand w.reserve

omit [DecidableEq I] in
theorem inc {L : List I} {f g : I → Nat} (h : ∀ i,i∈L → f i≤g i) :
    total L f≤total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h i (by simp)) (ih (fun _ a => h _ (List.mem_cons_of_mem i a)))
omit [DecidableEq I] in
theorem gap {L : List I} {f g : I → Nat} (h : ∀ i,i∈L → f i≤g i)
    {a} (e : a∈L) : total L f+g a≤total L g+f a := by
  induction L with
  | nil => cases e
  | cons i l ih =>
    rw [cons,cons]
    have u := h i (by simp)
    have k : ∀ j,j∈l → f j≤g j := fun _ a => h _ (List.mem_cons_of_mem _ a)
    rcases List.mem_cons.mp e with rfl|m
    · have := inc k;omega
    have := ih k m;omega

-- f is any common lower bound on the required per-lane serial counts.
omit [DecidableEq I] in
def floorAt (L : List I) (B : Job I → Prop) (f : I → Nat) :=
  (∀ i,i∈L → ∀ w,B w → mandatory w i≤f i) ∧
  ∀ i,i∈L → f i=0 ∨ ∃ w,B w ∧ mandatory w i=f i

theorem frontier {L : List I} (nd : L.Nodup) {B : Job I → Prop}
    {f} (s : floorAt L B f) (D : Nat) :
    fits L B D ↔ total L f≤D ∧
       ∀ i,i∈L → ∀ w,B w → total L f+w.demand i≤D+f i := by
  constructor
  · rintro ⟨p,l,h⟩
    have b (i) (u : i∈L) : f i≤solo p i := by
      rcases s.2 i u with z|⟨w,a,e⟩
      · rw [z];omega
      have k := (front (h w a) u).1;unfold mandatory at e;omega
    have a := inc b
    have c := charged L nd p
    refine ⟨by omega,?_⟩
    intro i u w e
    have := gap b u
    have := (front (h w e) u).2;omega
  rintro ⟨l,a⟩
  refine ⟨serial L f ++ List.replicate (D-total L f) none,?_,?_⟩
  · rw [List.length_append,(accounting L f).1,List.length_replicate];omega
  intro w e
  apply late
  intro i u
  have k := s.1 i u w e
  have z := a i u w e
  unfold mandatory at k;omega

omit [DecidableEq I] in
theorem existsFloor {L : List I} {B : Job I → Prop} {D : Nat}
    (b : ∀ i,i∈L → ∀ w,B w → w.demand i≤D) :
    ∃ f,floorAt L B f := by
  classical
  have a (i) : ∃ n,(i∈L → ∀ w,B w → mandatory w i≤n) ∧
      (n=0 ∨ ∃ w,B w ∧ mandatory w i=n) := by
    by_cases u : i∈L
    · let P := fun n => n=0 ∨ ∃ w,B w ∧ mandatory w i=n
      obtain ⟨n,e,k⟩ := Human.largest P (.inl rfl) D (by
        rintro _ (rfl|⟨w,x,rfl⟩)
        · exact Nat.zero_le _
        exact Nat.le_trans (Nat.sub_le _ _) (b i u _ x))
      exact ⟨n,fun _ w x => k _ (.inr ⟨w,x,rfl⟩),e⟩
    exact ⟨0,fun x => False.elim (u x),.inl rfl⟩
  exact ⟨fun i => (a i).choose,fun i h => (a i).choose_spec.1 h,
    fun i _ => (a i).choose_spec.2⟩

-- Extreme load in one lane, irreversible solo work in every other.
def peak (L : List I) (a : I) (f : I → Nat) (w : Job I) :=
  total L (fun i => if i=a then w.demand i else f i)
theorem equation {L : List I} (nd : L.Nodup) {a} (u : a∈L) (f) (w) :
    peak L a f w+f a=total L f+w.demand a := by
  unfold peak
  induction L with
  | nil => cases u
  | cons i l ih =>
    obtain ⟨k,q⟩ := List.nodup_cons.mp nd
    rw [cons,cons]
    rcases List.mem_cons.mp u with rfl|m
    · rw [if_pos rfl]
      have eq : (l.map (fun j => if j=a then w.demand j else f j))=l.map f := by
        apply List.map_congr_left
        intro j b;exact if_neg (fun e : j=a => k (e ▸ b))
      unfold total;rw [eq];omega
    have r : i≠a := by intro e;subst a;exact k m
    rw [if_neg r]
    have := ih q m;omega
end Drain.Queue
