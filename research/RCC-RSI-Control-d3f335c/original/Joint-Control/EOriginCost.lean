import ECoherent
namespace RCC17
open RCC16
variable {W X : Type}

/- The helper knows the world. Its ONE hint goes to the sender only. The
   receiver gets no hint and no sender view. Every later packet is a
   function of the same trusted sender input. -/
def Delivery (v : W → X) (a : W → Path) (g : Stream) (m k : Nat) (D : Nat → Prop) :=
  ∃ (hint : W → Fin m) (build : X → Fin m → Fin k × Sent g),
    ∀ h, D h → Timely a (fun w => (build (v w) (hint w)).1)
                          (fun w => (build (v w) (hint w)).2) h

theorem condition (v : W → X) (a : W → Path) (g : Stream) (m k : Nat)
    (D : Nat → Prop) (rich : Full a) (start : D 0) (down : Supported D) :
    Delivery v a g m k D ↔
      (∀ h, D h → Hint v (takePath a h) m) ∧ (∀ h, D h → messages g h ≤ k) := by
  classical
  constructor
  · rintro ⟨b,f,h⟩
    refine ⟨?_,fun i d => wireLower rich _ _ (h i d)⟩
    intro i d
    refine ⟨b,?_⟩
    intro x y same sameB
    funext j
    exact h i d j j.isLt x y (by unfold recordAt takePath;dsimp only;rw [same,sameB])
  · rintro ⟨origin,transport⟩
    have hp : ∃ b : W → Fin m, ∀ x y, v x = v y → b x = b y →
        ∀ i, D (i+1) → a x i = a y i := by
      by_cases all : ∀ n, D n
      · obtain ⟨b,d⟩ := (lockHint v a m).mp (fun n => origin n (all n))
        exact ⟨b,fun x y e t i _ => congrFun (d x y e t) i⟩
      · have out : ∃ n, ¬ D n :=
          Classical.byContradiction (fun r => all fun i => Classical.byContradiction fun q => r ⟨i,q⟩)
        obtain ⟨n,p⟩ := out
        have last (l) (miss : ¬ D l) : ∃ u, D u ∧ ¬ D (u+1) := by
          induction l with
          | zero => exact False.elim (miss start)
          | succ i ih =>
            by_cases b : D i
            · exact ⟨i,b,miss⟩
            · exact ih b
        obtain ⟨u,d,stop⟩ := last n p
        obtain ⟨b,t⟩ := origin u d
        refine ⟨b,?_⟩
        intro x y eq eb i di
        have earlier : i<u := Nat.lt_of_not_ge (fun le => stop (down _ _ (by omega) di))
        exact congrFun (t x y eq eb) ⟨i,earlier⟩
    obtain ⟨b,hb⟩ := hp
    let rep (x : X) (z : Fin m) := if p : ∃ w, v w=x ∧ b w=z then a (Classical.choose p) else blank
    have correct (w i) (d : D (i+1)) : rep (v w) (b w) i = a w i := by
      have p : ∃ y, v y=v w ∧ b y=b w := ⟨w,rfl,rfl⟩
      unfold rep
      rw [dif_pos p]
      exact hb _ _ (Classical.choose_spec p).1 (Classical.choose_spec p).2 i d
    obtain ⟨e,s,t⟩ := encoder g k D start down transport
    refine ⟨b,fun x z => (e (rep x z),s (rep x z)),?_⟩
    intro h dh i hi x y eq
    rw [←correct x i (down _ _ hi dh),←correct y i (down _ _ hi dh)]
    exact t h dh i hi _ _ eq

theorem finiteLaw (v : W → X) (a : W → Path) (g : Stream) (m k H : Nat) (rich : Full a) :
    Delivery v a g m k (fun h => h≤H) ↔ Hint v (takePath a H) m ∧ messages g H ≤ k := by
  rw [condition v a g m k (fun h => h≤H) rich (Nat.zero_le H) (fun _ _ => Nat.le_trans)]
  constructor
  · exact fun h => ⟨h.1 H (Nat.le_refl _),h.2 H (Nat.le_refl _)⟩
  rintro ⟨⟨b,f⟩,ok⟩
  refine ⟨fun h le => ⟨b,fun x y u w => funext fun i =>
    congrFun (f _ _ u w) ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩⟩,?_⟩
  intro h le
  have cap : ∀ t, t≤H → 1 ≤ capacity g k t := by
    intro t p
    apply Classical.byContradiction
    intro neg
    have zero (i) (hi : t≤i) : capacity g k i = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      induction j with
      | zero => rw [Nat.add_zero];omega
      | succ j ih => rw [←Nat.add_assoc,capacity,ih (by omega)];simp
    have := (survive _ _ _).mp ok
    have := zero H p
    omega
  exact (survive _ _ _).mpr (cap h le)

theorem infiniteLaw (v : W → X) (a : W → Path) (g : Stream) (m k : Nat) (rich : Full a) :
    Delivery v a g m k (fun _ => True) ↔ Hint v a m ∧ ∀ h, messages g h ≤ k := by
  rw [condition _ _ _ _ _ _ rich trivial (fun _ _ _ _ => trivial),←lockHint v a m]
  simp only [forall_const]

theorem singleCode (v : W → X) (a : W → Path) (g : Stream) (m k : Nat) (rich : Full a) :
    (∀ h, Delivery v a g m k (fun n => n≤h)) ↔ Delivery v a g m k (fun _ => True) := by
  simp only [finiteLaw v a g m k _ rich,infiniteLaw v a g m k rich,←lockHint v a m]
  exact ⟨fun c => ⟨fun h => (c h).1,fun h => (c h).2⟩,fun c h => ⟨c.1 h,c.2 h⟩⟩

theorem weightedLaw (rate : Rate) (v : W → X) (a : W → Path) (g : Stream)
    (m : Nat) (rich : Full a) (mono : Mono g) (z : g 0=0) :
    (∃ k, Delivery v a g m k (fun _ => True)) ↔
    (∀ x, ¬Pack (fun w => v w=x) a (m+1)) ∧ (∃ b, ∀ h, mass g h h ≤ b*2^g h) := by
  rw [←hintIff,←bounded rate g mono z]
  simp only [infiniteLaw _ _ _ _ _ rich,least,messages]
  exact ⟨fun ⟨k,s,t⟩ => ⟨s,k,t⟩,fun ⟨s,k,t⟩ => ⟨k,s,t⟩⟩
end RCC17

#print axioms RCC17.condition
#print axioms RCC17.finiteLaw
#print axioms RCC17.infiniteLaw
#print axioms RCC17.singleCode
#print axioms RCC17.weightedLaw
