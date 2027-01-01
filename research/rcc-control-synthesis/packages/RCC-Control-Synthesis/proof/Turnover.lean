import OnlineWindow
namespace Turnover
open Mobile WindowBudget

/- Multiple changes of the persistent-fault group. Here a group is
   persistent only within one authenticated configuration segment.
   Each row refers to one issuance epoch of one decision scope. -/
abbrev View := List Log
def plausible (b f : Nat) (v : View) := ∀ x, x∈v → possible b f x
def grant (b f : Nat) (v : View) := v.any (allow b f)

theorem exact (b f : Nat) (v : View) :
    grant b f v=true ↔ ¬plausible b f v := by
  classical
  simp [grant,List.any_eq_true,Mobile.exact,plausible]

def slots (v : View) := v.map List.length
def allNames (v : View) : Row := v.flatten.flatten
def budget (b f : Nat) (lengths : List Nat) :=
  lengths.length*b + lengths.sum*f

theorem splitNames (x : Log) (xs : View) :
    allNames (x::xs) = x.flatten ++ allNames xs := by
  simp [allNames]

theorem cost (b f w : Nat) (rest : List Nat) :
    budget b f (w::rest)=(b+w*f)+budget b f rest := by
  simp only [budget,List.length_cons,List.sum_cons,Nat.add_mul,Nat.succ_mul]
  omega

theorem upper (b f : Nat) (v : View) (p : plausible b f v) :
    size (allNames v) ≤ budget b f (slots v) := by
  induction v with
  | nil => simp [slots,budget,allNames,size,ids]
  | cons x xs ih =>
    have h := ceiling (p x (by simp))
    have k := ih (fun y t => p y (by simp [t]))
    have sub : allNames (x::xs) ⊆ ids x.flatten ++ ids (allNames xs) := by
      intro i m
      rw [splitNames] at m
      simpa only [List.mem_append,member] using m
    have a := sizeBound _ _ sub
    rw [List.length_append] at a
    change size (allNames (x::xs)) ≤ budget b f (x.length::slots xs)
    rw [cost];unfold size at h k;omega

-- Construction on an arbitrary row of distinct requested identities.
-- Splitting into arbitrary chunks neither assumes nor reveals truth.
theorem arrange (b f w : Nat) (row : Row) (pos : 0<w)
    (low : row.length≤b+w*f) :
    ∃ x : Log, x.length=w ∧ x.flatten=row ∧ possible b f x := by
  obtain ⟨l,s,t⟩ := spreadOK f (row.drop b) w
  have h := t (by rw [List.length_drop];omega)
  cases e : spread f (row.drop b) w with
  | nil => rw [e,List.length_nil] at l;omega
  | cons first more =>
    rw [e] at h s l
    refine ⟨(row.take b ++ first)::more,l,?_,row.take b,by rw [List.length_take];omega,?_⟩
    · rw [List.flatten_cons,List.append_assoc,←List.flatten_cons,h,List.take_append_drop]
    intro r v;rcases List.mem_cons.mp v with rfl|m
    · exact ⟨first,s first (by simp),List.Subset.refl _⟩
    exact ⟨r,s r (by simp [m]),fun {_} h => List.mem_append_right _ h⟩

theorem fill (b f : Nat) (lengths : List Nat) (names : Row)
    (positive : ∀ k, k∈lengths → 0<k)
    (low : names.length≤budget b f lengths) :
    ∃ v, slots v=lengths ∧ allNames v=names ∧ plausible b f v := by
  induction lengths generalizing names with
  | nil =>
    have n : names=[] := by simpa [budget] using low
    exact ⟨[],rfl,by simp [allNames,n],by simp [plausible]⟩
  | cons w ws ih =>
    rw [cost] at low
    obtain ⟨a,ea,ya,pa⟩ := arrange b f w (names.take (b+w*f))
      (positive w (by simp)) (by rw [List.length_take];omega)
    obtain ⟨v,e,y,p⟩ := ih (names.drop (b+w*f))
      (fun k m => positive k (by simp [m])) (by rw [List.length_drop];omega)
    refine ⟨a::v,?_,?_,?_⟩
    · change a.length::slots v=w::ws;rw [ea,e]
    · rw [splitNames,ya,y,List.take_append_drop]
    intro z t;rcases List.mem_cons.mp t with rfl|u
    · exact pa
    exact p z u

def objective (n r b f : Nat) (lengths : List Nat) (use : View → Prop) :=
  ∀ v, slots v=lengths → allNames v ⊆ List.range n →
    (plausible b f v → ¬use v) ∧ (n-r≤size (allNames v) → use v)

-- Even having the entire segmented transcript cannot overcome an
-- overlap with the mandatory-service set. For the converse, grant is
-- computable; a uniform threshold also suffices in the strict regime.
theorem frontier (n r b f : Nat) (lengths : List Nat)
    (pos : ∀ k, k∈lengths → 0<k) :
    (∃ use, objective n r b f lengths use) ↔
      lengths.length*b+lengths.sum*f<n-r := by
  constructor
  · rintro ⟨use,h⟩
    apply Nat.lt_of_not_ge;intro e
    obtain ⟨v,l,k,bad⟩ := fill b f lengths (List.range (n-r)) pos
      (by rw [List.length_range];exact e)
    have g : allNames v ⊆ List.range n := by
      rw [k];intro i w;exact List.mem_range.mpr (Nat.lt_of_lt_of_le
        (List.mem_range.mp w) (Nat.sub_le _ _))
    have t := h v l g
    exact t.1 bad (t.2 (by rw [k,standard];omega))
  intro lim;refine ⟨fun x => grant b f x=true,?_⟩
  intro v l _
  refine ⟨fun h y => (exact ..).mp y h,?_⟩
  intro h;apply (exact ..).mpr;intro bad
  have m := upper b f v bad
  rw [l] at m
  exact Nat.not_lt_of_le (Nat.le_trans h m) lim

-- If every reconfiguration can split the fault domain unnoticed,
-- requiring soundness against every segmentation reduces exactly
-- to a per-epoch test: singleton segments are admissible.
def robust (b f : Nat) (x : Log) :=
  ∀ v : View, v.flatten=x → grant b f v=true

theorem singleton (b f : Nat) (r : Row) :
    possible b f [r] ↔ size r ≤ b+f := by
  constructor
  · intro bad;exact oneRow bad (by simp)
  intro h
  have small : ((ids r).drop b).length ≤ f := by
    rw [List.length_drop];unfold size at h;omega
  refine ⟨(ids r).take b,by rw [List.length_take];omega,?_⟩
  intro u m;have e : u=r := by simpa using m
  refine ⟨_,small,?_⟩
  rw [List.take_append_drop,e]
  exact fun {_} t => (member ..).mpr t

theorem hiddenReset (b f : Nat) (x : Log) :
    robust b f x ↔ ∃ r, r∈x ∧ b+f<size r := by
  classical
  constructor
  · intro h
    let v := x.map (fun r => [r])
    have left : v.flatten=x := by
      clear h;unfold v;clear v;induction x with
      | nil => rfl
      | cons a t ih => simp [ih]
    apply Classical.byContradiction;intro no
    apply (exact ..).mp (h v left)
    intro xs g;obtain ⟨r,t,rfl⟩ := List.mem_map.mp g
    exact (singleton ..).mpr (Nat.le_of_not_lt (fun lt => no ⟨r,t,lt⟩))
  rintro ⟨r,m,high⟩ v rfl
  obtain ⟨part,t,w⟩ := List.mem_flatten.mp m
  apply (exact ..).mpr;intro p
  exact Nat.not_le_of_lt high (oneRow (p part t) w)
end Turnover
