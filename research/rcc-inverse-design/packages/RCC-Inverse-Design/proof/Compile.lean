import InverseTree
namespace Blueprint
variable {I R A Z : Type}
variable (G : Game I R A Z)

-- If an alternative family generates the same upward closure, it can
-- replace the full family even with non-monotone installation constraints.
def generates (F K : Pool I → Prop) :=
  ∀ S, (∃ P, F P ∧ sub P S) ↔ ∃ P, K P ∧ sub P S

theorem prune (F K : Pool I → Prop) (small : ∀ P, K P → F P)
    (below : ∀ P, F P → ∃ Q, K Q ∧ sub Q P) : generates F K := by
  intro S
  constructor
  · rintro ⟨P,p,q⟩
    obtain ⟨Q,h,u⟩ := below _ p
    exact ⟨Q,h,fun j a => q j (u j a)⟩
  exact fun ⟨P,p,q⟩ => ⟨P,small P p,q⟩

-- A lower certificate accounts for EVERY root option, not just one proposed tree.
def deny : Nat → Z → Pool I → Prop
  | 0,z,_ => ∀ a, ¬G.goal z a
  | m+1,z,S => (∀ a, ¬G.goal z a) ∧ ∀ i, S i →
    ∃ r, G.allowed z i r ∧ deny m (G.update z i r) (minus S i)

theorem dual (n : Nat) (z : Z) (S : Pool I) : deny G n z S ↔ ¬win G n z S := by
  classical
  induction n generalizing z S with
  | zero => simp [deny,win]
  | succ n ih =>
    rw [deny,win]
    constructor
    · rintro ⟨a,d⟩ (⟨x,g⟩ | ⟨i,h,t⟩)
      · exact a x g
      obtain ⟨r,k,e⟩ := d _ h
      exact (ih ..).mp e (t r k)
    intro no
    refine ⟨fun a v => no (.inl ⟨a,v⟩),?_⟩
    intro i h
    apply Classical.byContradiction
    intro block
    refine no (.inr ⟨i,h,?_⟩)
    intro r a
    exact Classical.byContradiction fun k => block ⟨r,a,(ih ..).mpr k⟩

variable {W Y : Type} [DecidableEq Y] (C : ReadGame.System W I Y)

def reader (b : Nat) : Game I (Option Y) Bool ((W → Nat) × Nat) where
  allowed z _ r := r=none → 0<z.2
  update z i r := match r with
    | none => (z.1,z.2-1)
    | some a => (ReadGame.bump C z.1 i a,z.2)
  goal z a := ∀ x, z.1 x≤b → C.value x=a

omit [DecidableEq Y] in
theorem label (b : Nat) (l : W → Nat) :
    ReadGame.close C b l ↔ ∃ a, ∀ x, l x≤b → C.value x=a := by
  classical
  constructor
  · intro ok
    by_cases e : ∃ x, l x≤b
    · obtain ⟨x,p⟩ := e
      exact ⟨_,fun z q => ok z x q p⟩
    exact ⟨false,fun x q => False.elim (e ⟨x,q⟩)⟩
  exact fun ⟨a,f⟩ x y v w => (f x v).trans (f y w).symm

def stock (s : List I) : Pool I := fun i => i ∈ s

theorem removal {s t : List I} {i : I} (d : s.Nodup) (p : s.Perm (i::t)) :
    minus (stock s) i=stock t := by
  funext j
  apply propext
  have e := (List.nodup_cons.mp (p.nodup_iff.mp d)).1
  constructor
  · rintro ⟨m,v⟩
    exact (List.mem_cons.mp (p.mem_iff.mp m)).resolve_left v
  intro q
  exact ⟨p.mem_iff.mpr (List.mem_cons_of_mem _ q),by rintro rfl;exact e q⟩

theorem compile (b m h : Nat) (l : W → Nat) (s : List I) (d : s.Nodup) :
    ReadGame.win C b m s l h ↔ win (reader C b) m (l,h) (stock s) := by
  induction m generalizing s h l with
  | zero => exact label C b l
  | succ m ih =>
    rw [ReadGame.win,win]
    constructor
    · rintro (a|⟨i,t,p,u,v⟩)
      · exact .inl ((label ..).mp a)
      refine .inr ⟨i,p.mem_iff.mpr (List.mem_cons_self ..),?_⟩
      have e := (List.nodup_cons.mp (p.nodup_iff.mp d)).2
      rw [removal d p]
      rintro (_|r) q
      · exact (ih _ _ _ e).mp (v (q rfl))
      exact (ih _ _ _ e).mp (u r)
    rintro (a|⟨i,mem,k⟩)
    · exact .inl ((label ..).mpr a)
    obtain ⟨g,r,rfl⟩ := List.mem_iff_append.mp mem
    have p : (g++i::r).Perm (i::(g++r)) := List.perm_middle
    have e := (List.nodup_cons.mp (p.nodup_iff.mp d)).2
    rw [removal d p] at k
    refine .inr ⟨i,_,p,?_,?_⟩
    · exact fun y => (ih _ _ _ e).mpr (k (some y) (fun h => Option.noConfusion h))
    exact fun a => (ih _ _ _ e).mpr (k none (fun _ => a))

theorem recover (b m h : Nat) (s : List I) (d : s.Nodup) (U : Pool I) (p : sub (stock s) U) :
    ReadGame.can C s b h m ↔
      ∃ D, req (reader C b) m (fun _ => 0,h) U D ∧ sub D (stock s) :=
  (compile C b m h _ s d).trans (exactDemand _ _ _ _ _ p)

-- An optional multi-action target: survivors may admit overlapping actions.
def actions (ok : W → A → Prop) (b : Nat) :
    Game I (Option Y) A ((W → Nat) × Nat) where
  allowed := (reader C b).allowed
  update := (reader C b).update
  goal z a := ∀ w, z.1 w≤b → ok w a

theorem target [Inhabited A] (ok : W → A → Prop) (b m h : Nat)
    (U : Pool I) (permitted : Pool I → Prop) :
    (∃ S, sub S U ∧ permitted S ∧
      realizes (actions C ok b) (fun _ => 0,h) m S) ↔
    ∃ D, req (actions C ok b) m (fun _ => 0,h) U D ∧
      ∃ S, sub D S ∧ sub S U ∧ permitted S :=
  inverse _ _ _ _ _
end Blueprint
