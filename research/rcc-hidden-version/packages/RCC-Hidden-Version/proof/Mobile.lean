import Sink
/- Each row is one issuance epoch, with one decision scope across rows.
Names are opaque naturals. Repeated receipts for the same name in a row
are ignored. There is no identity creation rule in the protected core. -/
namespace Mobile
abbrev Row := List Nat
abbrev Log := List Row

def ids : Row → Row
  | [] => []
  | x::xs => if x ∈ ids xs then ids xs else x::ids xs

theorem member (i : Nat) (x : Row) : i∈ids x ↔ i∈x := by
  induction x generalizing i with
  | nil => simp [ids]
  | cons j xs h =>
    rw [ids]
    split
    · next p =>
        rw [List.mem_cons,h]
        exact ⟨Or.inr,fun z => z.elim (fun e => e.symm ▸ (h j).mp p) id⟩
    · simp [h]

theorem once (x : Row) : (ids x).Nodup := by
  induction x with
  | nil => simp [ids]
  | cons i xs ih => rw [ids];split <;> simp_all

theorem shorter {x y : Row} (u : x.Nodup) (v : x ⊆ y) : x.length ≤ y.length := by
  induction x generalizing y with
  | nil => simp
  | cons i xs h =>
    have inside : i∈y := v (by simp)
    have pair := List.nodup_cons.mp u
    have rest : xs ⊆ y.erase i := by
      intro k t
      have ne : k≠i := fun e => pair.1 (e ▸ t)
      exact (List.mem_erase_of_ne ne).mpr (v (by simp [t]))
    have b := h pair.2 rest
    rw [List.length_erase_of_mem inside] at b
    have c := List.length_pos_of_mem inside
    simp only [List.length_cons];omega

def size (x : Row) := (ids x).length
theorem sizeBound (x y : Row) (h : x ⊆ y) : size x ≤ y.length :=
  shorter (once x) (fun {i} p => h ((member i x).mp p))
theorem countSize (x y : Row) (h : x ⊆ y) : size x ≤ size y :=
  sizeBound x (ids y) (fun {i} v => (member i y).mpr (h v))
theorem standard (q : Nat) : size (List.range q)=q := by
  have a := sizeBound _ _ (List.Subset.refl (List.range q))
  have b := shorter (y:=ids (List.range q)) List.nodup_range
    (fun {i} h => (member ..).mpr h)
  rw [List.length_range] at a b
  exact Nat.le_antisymm a b

-- A window is explainable after shutdown if one persistent set plus
-- a possibly different transient set on EACH row accounts for it.
def fits (b : Row) (f : Nat) (xs : Log) :=
  ∀ r, r∈xs → ∃ m : Row, m.length≤f ∧ r ⊆ b++m
def possible (b f : Nat) (xs : Log) :=
  ∃ p : Row, p.length≤b ∧ fits p f xs
def outside (r p : Row) := (ids r).filter (fun i => decide (i∉p))

theorem residual (p : Row) (f : Nat) (r : Row) :
    (∃ m : Row, m.length≤f ∧ r ⊆ p++m) ↔ (outside r p).length≤f := by
  constructor
  · rintro ⟨m,mf,cover⟩
    have contained : outside r p ⊆ m := by
      intro i h
      obtain ⟨t,w⟩ := List.mem_filter.mp h
      exact (List.mem_append.mp (cover ((member i r).mp t))).resolve_left (of_decide_eq_true w)
    exact Nat.le_trans (shorter (List.Nodup.sublist List.filter_sublist (once r)) contained) mf
  intro h
  refine ⟨outside r p,h,?_⟩
  intro i t
  by_cases e : i∈p
  · exact List.mem_append_left _ e
  exact List.mem_append_right _
    (List.mem_filter.mpr ⟨(member i r).mpr t,decide_eq_true e⟩)

def subsets : Row → List Row
  | [] => [[]]
  | i::r => let a := subsets r; a ++ a.map (fun v => i::v)

theorem filtered (r p : Row) : r.filter (fun i => decide (i∈p)) ∈ subsets r := by
  induction r with
  | nil => simp [subsets]
  | cons i xs h =>
    rw [subsets,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
    exact List.mem_append_left _ h

def rejectable (b f : Nat) (xs : Log) : Bool :=
  (subsets (ids xs.flatten)).any fun p =>
    decide (p.length≤b) && xs.all (fun r => decide ((outside r p).length≤f))

theorem executable (b f : Nat) (xs : Log) :
    rejectable b f xs=true ↔ possible b f xs := by
  simp only [rejectable,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨p,_,a,z⟩
    exact ⟨p,a,fun r h => (residual p f r).mpr (z r h)⟩
  rintro ⟨p,a,h⟩
  let keep := (ids xs.flatten).filter (fun i => decide (i∈p))
  have within : keep ⊆ p := fun {_} t => of_decide_eq_true (List.mem_filter.mp t).2
  have uniq : keep.Nodup := List.Nodup.sublist List.filter_sublist (once xs.flatten)
  refine ⟨keep,filtered _ _,Nat.le_trans (shorter uniq within) a,?_⟩
  intro r t
  obtain ⟨m,q,v⟩ := h r t
  apply (residual ..).mp
  refine ⟨m,q,?_⟩
  intro i j
  rcases List.mem_append.mp (v j) with yes|yes
  · have all := List.mem_flatten.mpr ⟨r,t,j⟩
    exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨(member ..).mpr all,decide_eq_true yes⟩)
  exact List.mem_append_right _ yes

def allow (b f : Nat) (x : Log) := !(rejectable b f x)
theorem exact (b f : Nat) (xs : Log) :
    allow b f xs=true ↔ ¬possible b f xs := by
  rw [← executable];simp [allow]

theorem maximal (b f : Nat) (policy : Log → Prop) :
    (∀ x, possible b f x → ¬policy x) ↔
    ∀ x, policy x → allow b f x=true := by
  constructor
  · exact fun k x yes => (exact ..).mpr (fun w => k x w yes)
  exact fun k x w yes => (exact ..).mp (k x yes) w
end Mobile
