import ExposureCap

namespace TraceBudget
variable {S : Type} (E : Graph S) (s : S)
-- A mutable system can expose arbitrarily many labels and programs.
-- For each concrete step only the charged projection matters. A hidden
-- step can stutter. The simulation may depend on the reached state.
variable {T : Type} (F : Graph T) (p : T → S) (z : T)
def implements :=
  p z=s ∧ refinement E F p z

theorem ceilingTransfers {B : Nat} (b : cap E s B) (u : implements E s F p z) :
    cap F z B :=
  transfer E F u.2 (by rw [u.1];exact b)

-- A structural certificate can be evaluated state by state. It is exact
-- for the real plant iff a realizing trace of that cost exists.
theorem sharpTransfer {B : Nat} (b : cap E s B) (u : implements E s F p z) :
    exactAt F z B ↔ ∃ t, Walk F z B t :=
  ⟨fun h => h.2,fun q => ⟨ceilingTransfers E s F p z b u,q⟩⟩

-- If every replacement may change the very action relation, it may add
-- a productive identity edge; a universal claim over all extensions fails.
theorem notUnrestricted :
    ¬∀ G : Graph S, (∀ x c y, E x c y → G x c y) → ∃ b, cap G s b := by
  intro h
  let G : Graph S := fun x c y => E x c y ∨ (x=y ∧ c=1)
  have k : G s 1 s := .inr ⟨rfl,rfl⟩
  exact profitableReturn G (s:=s) ⟨_,.nil _⟩ (single G k) (by decide) (h G (fun _ _ _ e => .inl e))

-- Human renewal is a different edge, not an internal transfer.
def paid (v : S → Nat) (s : S) (b : Nat) :=
  ∀ c y, Walk E s c y → c+v y ≤ b

theorem localConservation {v} (r : price E s v) : paid E v s (v s) :=
  fun _ _ t => sumBound E r ⟨0,.nil s⟩ t
end TraceBudget

namespace Workshop
open TraceBudget Lineage Kind
-- Explicit alternate execution. Split a leaf and leave it available
-- still would be a different transition; here each unit is consumed.
theorem oneLeaf : Rewrite rules [leaf] 1 [] := by
  simpa using Rewrite.issue (R:=rules) [] [] (x:=leaf) (c:=1) (u:=[]) (by decide +kernel)

theorem rootConservation {t c} (w : Walk (Rewrite rules) [root] c t) :
    c+total value t≤4 := by
  have e : price (Rewrite rules) [root] (total value) := by
    rintro x ⟨k,u⟩ _ y b
    cases b with
    | @issue l r i _ _ m =>
      have f := passes [root] i ⟨k,_,u,by simp⟩ _ _ m
      rw [add,add,add,total]
      omega
  have h := localConservation (Rewrite rules) [root] e _ _ w
  rwa [show total value [root]=4 by decide +kernel] at h

-- Spawning private notes does not require a ceiling on the number of objects.
theorem independentGrowth (n : Nat) :
    Walk (Rewrite rules) [root] 0 (root::List.replicate n note) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have k : Rewrite rules (root::List.replicate n note) 0 (root::note::List.replicate n note) :=
      Rewrite.issue (R:=rules) [] (List.replicate n note) (x:=root) (u:=[root,note]) (by decide +kernel)
    rw [List.replicate_succ]
    exact cat _ ih (single _ k)

-- The bound remains sharp AFTER arbitrary note creation.
theorem rich (n : Nat) : exactAt (Rewrite rules) (root::List.replicate n note) 4 := by
  constructor
  · intro c y h
    have := four.1 _ _ (cat _ (independentGrowth n) h)
    omega
  obtain ⟨t,g⟩ := four.2
  exact ⟨_,keep rules g [] (List.replicate n note)⟩

def reset : Graph (List Kind) := fun a k b =>
  Rewrite rules a k b ∨ (a=[] ∧ k=0 ∧ b=[root])
theorem newRootBreaks : ¬∃ B, cap reset [root] B := by
  have b : Rewrite rules [root] 0 [leaf,leaf,leaf] := by
    simpa using Rewrite.issue (R:=rules) [] [] (x:=root) (c:=0) (u:=[leaf,leaf,leaf]) (by decide +kernel)
  have t (l : List Kind) : reset (leaf::l) 1 l := by
    left
    exact Rewrite.issue (R:=rules) [] l (x:=leaf) (u:=[]) (by decide +kernel)
  have e : Walk reset [root] 3 [root] :=
    .step (a:=0) (b:=3) (y:=[leaf,leaf,leaf]) (.inl b) (.step (a:=1) (b:=2) (t [leaf,leaf])
    (.step (a:=1) (b:=1) (t [leaf]) (.step (a:=1) (b:=0) (t [])
      (single reset (.inr ⟨rfl,rfl,rfl⟩)))))
  exact profitableReturn reset (s:=[root]) ⟨_,.nil _⟩ e (by decide)
end Workshop
