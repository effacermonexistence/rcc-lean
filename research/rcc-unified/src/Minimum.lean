import Core
namespace Continuity
variable {Q C O K V : Type}
variable (m : Spec Q C O) (ans : Q → C → O)
def same (q u : Q) := ∀ cs, response m ans q cs = response m ans u cs

theorem right (q u : Q) (e : same m ans q u) (c : C) :
 ans q c=ans u c ∧ same m ans (m.next q c (ans q c)) (m.next u c (ans u c)) := by
 have a (cs : List C) := e (c::cs)
 simp only [response,List.cons.injEq] at a
 exact ⟨(a []).1,fun cs => (a cs).2⟩

-- No fixed representation. Each version v can have its own physical alphabet K v.
-- The graph of possible replacements is complete. All initial obligations represented.
def encodable (K : V → Type) :=
 ∀ v, ∃ f : Q → K v, ∀ q u, f q=f u → same m ans q u

def replaceable (K : V → Type) :=
 ∃ (D : ∀ v,K v → Q → Prop)
   (output : ∀ v,K v → C → O)
   (handoff : ∀ v,K v → C → ∀ w,K w),
   (∀ v q,∃ k,D v k q) ∧
   ∀ v k q, D v k q → ∀ c, output v k c=ans q c ∧
      ∀ w,D w (handoff v k c w) (m.next q c (ans q c))

theorem minimum [Nonempty Q] (K : V → Type) :
 replaceable m ans K ↔ encodable m ans K := by
 classical
 constructor
 · rintro ⟨D,out,shift,all,correct⟩ v
   have aux (v : V) (k : K v) (q u : Q) (a : D v k q) (b : D v k u) : same m ans q u := by
     intro cs
     induction cs generalizing k q u with
     | nil => rfl
     | cons c cs ih =>
       obtain ⟨l,x⟩ := correct v k q a c
       obtain ⟨r,y⟩ := correct v k u b c
       simp only [response,List.cons.injEq]
       exact ⟨l.symm.trans r,ih _ _ _ (x v) (y v)⟩
   refine ⟨fun q => (all v q).choose,fun q u e => ?_⟩
   have a := (all v q).choose_spec
   change (all v q).choose=(all v u).choose at e
   rw [e] at a
   exact aux v _ _ _ a (all v u).choose_spec
 · intro e
   let f := fun v => (e v).choose
   let rep := fun v (k : K v) =>
     if a : ∃ q, f v q=k then a.choose else Classical.choice (inferInstance : Nonempty Q)
   have eq (v : V) (q : Q) : same m ans (rep v (f v q)) q := by
     apply (e v).choose_spec
     have a : ∃ u, f v u=f v q := ⟨q,rfl⟩
     simp only [rep,dif_pos a]
     exact a.choose_spec
   refine ⟨fun v k q => same m ans (rep v k) q,
     fun v k => ans (rep v k),
     fun v k c w => f w (m.next (rep v k) c (ans (rep v k) c)),
     fun v q => ⟨f v q,eq v q⟩,?_⟩
   intro v k q a c
   obtain ⟨h,t⟩ := right m ans _ _ a c
   exact ⟨h,fun w cs => (eq w _ cs).trans (t cs)⟩

-- A one-symbol implementation exists precisely for a single future class per family.
theorem zeroBits [Nonempty Q] :
 replaceable m ans (fun _ : Unit => Unit) ↔ ∀ q u,same m ans q u := by
 rw [minimum]
 constructor
 · intro h
   obtain ⟨f,k⟩ := h ()
   exact fun q u => k q u (Subsingleton.elim _ _)
 · exact fun h _ => ⟨fun _ => (),fun q u _ => h q u⟩

-- Arbitrary mergers: D is the relation induced by a specific handoff.
-- This only characterizes the first decoding problem, not future transition feasibility.
theorem readIff [Nonempty Q] (D : K → Q → Prop) :
 (∃ f : K → C → O,∀ k q,D k q → ∀ c, f k c=ans q c) ↔
 (∀ k q u,D k q → D k u → ∀ c,ans q c=ans u c) := by
 classical
 constructor
 · rintro ⟨f,h⟩ k q u a b c
   exact (h k q a c).symm.trans (h k u b c)
 · intro h
   let r := fun k => if a : ∃ q,D k q then a.choose else Classical.choice (inferInstance : Nonempty Q)
   refine ⟨fun k => ans (r k),?_⟩
   intro k q a c
   have b : ∃ q, D k q := ⟨q,a⟩
   simp only [r,dif_pos b]
   exact h _ _ _ b.choose_spec a c
#print axioms right
#print axioms minimum
#print axioms zeroBits
#print axioms readIff
end Continuity
