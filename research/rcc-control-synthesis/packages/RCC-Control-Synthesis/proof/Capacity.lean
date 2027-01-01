import Mobile
namespace WindowBudget
open Mobile

theorem gather {p : Row} {f : Nat} {xs : Log} (h : fits p f xs) :
    ∃ a : Row, a.length≤xs.length*f ∧ xs.flatten ⊆ p++a := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,b,t⟩ := h x (by simp)
    obtain ⟨u,k,q⟩ := ih (fun r w => h r (by simp [w]))
    refine ⟨m++u,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul];omega
    intro i yes
    rw [List.flatten_cons] at yes
    rw [List.mem_append,List.mem_append]
    rcases List.mem_append.mp yes with a|a
    · exact (List.mem_append.mp (t a)).imp_right Or.inl
    exact (List.mem_append.mp (q a)).imp_right Or.inr

theorem ceiling {b f : Nat} {xs : Log} (p : possible b f xs) :
    size xs.flatten ≤ b+xs.length*f := by
  obtain ⟨a,u,t⟩ := p
  obtain ⟨v,l,k⟩ := gather t
  have h := sizeBound _ _ k
  rw [List.length_append] at h;omega

def spread (f : Nat) (x : Row) : Nat → Log
  | 0 => []
  | n+1 => x.take f :: spread f (x.drop f) n

theorem spreadOK (f : Nat) (x : Row) (n : Nat) :
    (spread f x n).length=n ∧
    (∀ r, r∈spread f x n → r.length≤f) ∧
    (x.length≤n*f → (spread f x n).flatten=x) := by
  induction n generalizing x with
  | zero =>
    simp only [spread,List.length_nil,List.flatten_nil,Nat.zero_mul]
    simp
  | succ n ih =>
    obtain ⟨l,s,t⟩ := ih (x.drop f)
    refine ⟨by simp [spread,l],?_,?_⟩
    · intro r u;rw [spread,List.mem_cons] at u
      rcases u with rfl|z
      · simp;omega
      exact s _ z
    intro enough
    rw [Nat.succ_mul] at enough
    rw [spread,List.flatten_cons,t (by rw [List.length_drop];omega),List.take_append_drop]

-- All names are below q. The first row uses up to b persistent
-- identities plus an initial chunk of at most f transients.
theorem sharp (b f w q : Nat) (pos : 0<w) (enough : q≤b+w*f) :
    ∃ xs : Log, xs.length=w ∧ xs.flatten=List.range q ∧ possible b f xs := by
  let p := (List.range q).take b
  let rest := (List.range q).drop b
  have lim : p.length≤b := by simp [p];omega
  have small : rest.length≤w*f := by simp [rest];omega
  obtain ⟨l,m,k⟩ := spreadOK f rest w
  have flat := k small
  cases h : spread f rest w with
  | nil => rw [h,List.length_nil] at l;omega
  | cons a more =>
    rw [h] at l m flat
    refine ⟨(p++a)::more,l,?_,p,lim,?_⟩
    · rw [List.flatten_cons,List.append_assoc,←List.flatten_cons,flat]
      exact List.take_append_drop .. 
    intro r e
    rcases List.mem_cons.mp e with rfl|u
    · exact ⟨a,m a (by simp),List.Subset.refl _⟩
    exact ⟨r,m r (by simp [u]),fun {_} h => List.mem_append_right _ h⟩

def thresholdSafe (b f w q : Nat) :=
  ∀ xs : Log, xs.length=w → possible b f xs → size xs.flatten<q

theorem pooledIff (b f w q : Nat) (pos : 0<w) :
    thresholdSafe b f w q ↔ b+w*f<q := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge;intro m
    obtain ⟨xs,k,t,p⟩ := sharp b f w q pos m
    have bad := h xs k p
    rw [t,standard] at bad;omega
  intro k x l p
  have z := ceiling p;rw [l] at z;omega

-- Count only identity sets achievable with the fixed roster.
def valid (n w : Nat) (xs : Log) := xs.length=w ∧ xs.flatten ⊆ List.range n

-- Normal service specification is deliberately strong: accept every
-- dispersion over w epochs with at least n-r distinct live names.
def solves (n r b f w : Nat) (policy : Log → Prop) :=
  ∀ xs, valid n w xs →
    (possible b f xs → ¬policy xs) ∧ (n-r≤size xs.flatten → policy xs)

theorem serviceIff (n r b f w : Nat) (pos : 0<w) :
    (∃ policy, solves n r b f w policy) ↔ b+w*f<n-r := by
  constructor
  · rintro ⟨policy,h⟩
    apply Nat.lt_of_not_ge;intro lim
    obtain ⟨x,k,e,m⟩ := sharp b f w (n-r) pos lim
    have v : valid n w x := by
      refine ⟨k,?_⟩;rw [e];intro i t
      exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp t) (Nat.sub_le _ _))
    have a := h x v
    exact a.1 m (a.2 (by rw [e,standard];omega))
  intro test
  refine ⟨fun x => allow b f x=true,?_⟩
  intro x v
  constructor
  · exact fun p ok => (Mobile.exact ..).mp ok p
  intro minCount;apply (Mobile.exact ..).mpr
  intro p
  have k := ceiling p;rw [v.1] at k;omega

-- A different observation contract gives a different frontier:
-- one same-epoch burst of n-r is required instead of all dispersions.
def burst (n r b f w : Nat) (policy : Log → Prop) :=
  ∀ xs, valid n w xs →
    (possible b f xs → ¬policy xs) ∧ ((∃ row, row∈xs ∧ n-r≤size row) → policy xs)

theorem oneRow {xs : Log} {b f : Nat} (m : possible b f xs)
    {x : Row} (t : x∈xs) : size x≤b+f := by
  obtain ⟨p,k,u⟩ := m
  obtain ⟨a,d,g⟩ := u x t
  have h := sizeBound _ _ g
  rw [List.length_append] at h;omega

theorem burstIff (n r b f w : Nat) (pos : 0<w) :
    (∃ policy, burst n r b f w policy) ↔ b+f<n-r := by
  constructor
  · rintro ⟨p,h⟩
    apply Nat.lt_of_not_ge;intro low
    let a := List.range (n-r)
    let z : Log := a :: List.replicate (w-1) []
    have validZ : valid n w z := by
      refine ⟨by simp [z];omega,?_⟩
      intro i t
      obtain ⟨v,m,k⟩ := List.mem_flatten.mp t
      rcases List.mem_cons.mp m with e|e
      · change v=a at e;rw [e] at k
        exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp k) (Nat.sub_le _ _))
      have u := (List.mem_replicate.mp e).2;rw [u] at k;contradiction
    have b1 : possible b f z := by
      refine ⟨a.take b,by simp;omega,?_⟩
      intro v m
      rcases List.mem_cons.mp m with e|e
      · refine ⟨a.drop b,by simp [a];omega,?_⟩
        rw [e,List.take_append_drop];exact List.Subset.refl _
      rw [(List.mem_replicate.mp e).2]
      exact ⟨[],by simp,by simp⟩
    have b2 := h z validZ
    exact b2.1 b1 (b2.2 ⟨a,by simp [z],by rw [show a=List.range (n-r) from rfl,standard];omega⟩)
  intro k;refine ⟨fun x => allow b f x=true,?_⟩
  intro xs _
  refine ⟨fun bad yes => (Mobile.exact ..).mp yes bad,?_⟩
  rintro ⟨x,m,lo⟩;apply (Mobile.exact ..).mpr
  intro h;have u := oneRow h m;omega
end WindowBudget
