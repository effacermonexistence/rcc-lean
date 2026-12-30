def Fits {I : Type} (use bad truth msg : I → Bool) :=
  ∀ i, use i = true → bad i = false → msg i = truth i

theorem overlap {I : Type} (use f g a b : I → Bool) :
 (∃ msg, Fits use f a msg ∧ Fits use g b msg) ↔
 (∀ i, use i = true → f i = false → g i = false → a i = b i) := by
 constructor
 · rintro ⟨m,h,k⟩ i u x y
   exact (h i u x).symm.trans (k i u y)
 · intro h
   refine ⟨fun i => if f i then b i else a i, ?_, ?_⟩
   · intro i _ x
     simp [x]
   · intro i u y
     cases x : f i
     · simp [h i u x y]
     · simp [x]

theorem robustIff {I W Z : Type} (use : I → Bool) (families : (I → Bool) → Prop)
    (base : W → Z) (truth : W → I → Bool) (label : W → Bool) :
 (∃ gate : Z → (I → Bool) → Bool, ∀ w f m, families f → Fits use f (truth w) m →
    gate (base w) m = label w) ↔
 (∀ w v f g, base w = base v → families f → families g →
  (∀ i, use i = true → f i = false → g i = false → truth w i = truth v i) →
    label w = label v) := by
 classical
 constructor
 · rintro ⟨gate,h⟩ w v f g eq hf hg a
   obtain ⟨m,x,y⟩ := (overlap use f g (truth w) (truth v)).mpr a
   rw [← h w f m hf x, ← h v g m hg y, eq]
 · intro h
   refine ⟨fun z m => decide (∃ v g, base v = z ∧ families g ∧ Fits use g (truth v) m ∧ label v = true), ?_⟩
   intro w f m hf fit
   apply Bool.eq_iff_iff.mpr
   simp only [decide_eq_true_eq]
   constructor
   · rintro ⟨v,g,z,hg,y,yes⟩
     exact (h w v f g z.symm hf hg ((overlap _ _ _ _ _).mp ⟨m,fit,y⟩)).trans yes
   · exact fun yes => ⟨w,f,rfl,hf,fit,yes⟩
#print axioms overlap
#print axioms robustIff
