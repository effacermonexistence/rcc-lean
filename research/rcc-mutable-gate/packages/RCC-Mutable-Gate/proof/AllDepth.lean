import BoundaryUpper
namespace Depth
open Inverse ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h r t m : Nat}

omit [DecidableEq Y] in
theorem flipEdge {x y} (e : urgent C l b r t x y) : urgent C l b r t y x :=
  ⟨Ne.symm e.1,e.2.2.1,e.2.1,by rw [e.2.2.2];omega⟩

-- Even with infinitely many opponents, a blocked finite menu has a
-- finite witness. Fix one rival and add at most one per site.
omit [DecidableEq Y] in
theorem representative (D : Side W) (x y : W) (e : D y)
    (bad : ∀ i ∈ s, ∃ z, D z ∧ C.read i x=C.read i z) :
    ∃ T, (y::T).Nodup ∧ (∀ z ∈ y::T, D z) ∧
      ∀ i ∈ s, ∃ z ∈ y::T, C.read i x=C.read i z := by
  classical
  induction s with
  | nil => exact ⟨[],by simp,by simp [e],by simp⟩
  | cons i s ih =>
    obtain ⟨T,u,g,k⟩ := ih (fun j v => bad j (by simp [v]))
    obtain ⟨z,q,a⟩ := bad i (by simp)
    by_cases m : z ∈ y::T
    · refine ⟨T,u,g,?_⟩
      intro j v
      rcases List.mem_cons.mp v with rfl|b'
      · exact ⟨z,m,a⟩
      exact k j b'
    have nd : (y::z::T).Nodup := (List.Perm.swap y z T).nodup_iff.mp (List.nodup_cons.mpr ⟨m,u⟩)
    refine ⟨z::T,nd,?_,?_⟩
    · intro w v
      rw [List.mem_cons,List.mem_cons] at v
      rcases v with rfl|rfl|d
      · exact e
      · exact q
      exact g w (by simp [d])
    intro j v
    rcases List.mem_cons.mp v with rfl|b'
    · exact ⟨z,by simp,a⟩
    obtain ⟨w,d,h⟩ := k j b'
    exact ⟨w,by rcases List.mem_cons.mp d with rfl|e <;> simp_all,h⟩

omit [DecidableEq Y] in
theorem singleCut (v : bank C s l b h r t) (B : Side W) {x y : W} (p : B y)
    (a : ∀ z, B z → urgent C l b r t x z) :
    ∃ i ∈ s, ∀ z, B z → C.read i x≠C.read i z := by
  classical
  apply Classical.byContradiction
  intro no
  have bad (i) (m : i ∈ s) : ∃ z, B z ∧ C.read i x=C.read i z := by
    apply Classical.byContradiction
    intro ok
    exact no ⟨i,m,fun z u eq => ok ⟨z,u,eq⟩⟩
  obtain ⟨T,nd,d,k⟩ := representative C B x y p bad
  have all (z) (f : z ∈ y::T) := a z (d z f)
  obtain ⟨i,m,w⟩ := crowd C v (x:=x) (y:=y) (T:=T) ⟨nd,fun z f => (all z f).1⟩ all
  obtain ⟨z,l,e⟩ := k i m
  exact w z l e

omit [DecidableEq Y] in
theorem cutAll (v : bank C s l b h r t) (k : shield C s l b h r t)
    {A B : Side W} {x y : W} (p : A x) (q : B y)
    (g : ∀ a d, A a → B d → urgent C l b r t a d) :
    ∃ i ∈ s, separates C A B i := by
  classical
  by_cases l : big A
  · by_cases o : big B
    · exact usable C ((k A B l o g).2 x y p q)
    obtain ⟨i,m,w⟩ := singleCut C v A (x:=y) p (fun d e => flipEdge C (g _ _ e q))
    refine ⟨i,m,?_⟩
    intro u z a c
    have : z=y := Classical.byContradiction fun f => o ⟨z,y,c,q,f⟩
    rw [this];exact Ne.symm (w _ a)
  obtain ⟨i,m,w⟩ := singleCut C v B (x:=x) q (fun d e => g _ _ p e)
  refine ⟨i,m,?_⟩
  intro u z a c
  have : u=x := Classical.byContradiction fun f => l ⟨u,x,a,p,f⟩
  rw [this];exact w _ c

theorem select (v : bank C s l b h r t) (k : shield C s l b h r t)
    (clock : safe C l b r t) (res : ready C s l b h) (pending : ¬close C b l) :
    ∃ i ∈ s, permitted C l b r t i := by
  classical
  by_cases e : ∃ x y, urgent C l b r t x y
  · obtain ⟨x,y,w⟩ := e
    let A := fun j => C.value j=C.value x ∧ l j=l x
    let B := fun j => C.value j=C.value y ∧ l j=l y
    have all (a d) (f : A a) (g : B d) : urgent C l b r t a d :=
      ⟨fun v => w.1 (f.1.symm.trans (v.trans g.1)),by rw [f.2];exact w.2.1,
        by rw [g.2];exact w.2.2.1,by rw [f.2,g.2];exact w.2.2.2⟩
    obtain ⟨i,u,d⟩ := cutAll C v k (x:=x) (y:=y) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ all
    have disc (j z) (a : urgent C l b r t j z) (f : C.value x=C.value j) :
        C.read i j≠C.read i z := by
      obtain ⟨g,e⟩ := cross C clock w a f
      exact d _ _ ⟨f.symm,g.symm⟩ ⟨otherLabel C (x:=x) (fun q => a.1 (f.symm.trans q)) w.1,e.symm⟩
    refine ⟨i,u,?_⟩
    intro j z m
    by_cases f : C.value x=C.value j
    · exact disc _ _ m f
    exact Ne.symm (disc _ _ (flipEdge C m) (otherLabel C (x:=j) (Ne.symm f) m.1))
  obtain ⟨i,u⟩ := anySite C res pending
  exact ⟨i,u,fun x y r => False.elim (e ⟨x,y,r⟩)⟩

theorem run (g : dispersed C s) (res : ready C s l b h)
    (v : bank C s l b h r t) (k : shield C s l b h r t)
    (clock : safe C l b r t) (f : 2*b+h+1+r ≤ m+t) : win C b m s l h := by
  classical
  induction m generalizing s l t h with
  | zero => exact spent C clock (by omega)
  | succ m ih =>
    rw [win]
    by_cases e : close C b l
    · exact .inl e
    obtain ⟨i,u,a⟩ := select C v k clock res e
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp u
    have d : (p++i::q).Perm (i::(p++q)) := List.perm_middle
    have gg : dispersed C (p++q) :=
      fun x y z v e f j m => g _ _ _ v e f j (d.mem_iff.mpr (List.mem_cons_of_mem _ m))
    exact .inr ⟨i,_,d,fun y => ih gg (shift C d res y) (bankStep C v g d y)
      (shieldStep C k d g clock y) (spend C clock a y) (by omega),
      fun j => ih gg (discard C d res j) (bankHole C v d j)
        (shieldHole C k d j) clock (by omega)⟩

-- No tree quantifiers in the right hand side.
def check (s : List I) (b h r : Nat) :=
  stars C s b h r ∧ (r=0 → corners C s b h)

theorem allSlack (g : dispersed C s) (b h r : Nat) :
    can C s b h (2*b+h+1+r) ↔ check C s b h r := by
  constructor
  · exact fun w => ⟨necessary C w,fun e => noJam C (by simpa [e] using w)⟩
  rintro ⟨v,a⟩
  apply run C (l:=fun _ => 0) (t:=0) (r:=r) g _ (bankInit C v) (shieldStart C a)
  · exact fun _ _ _ _ _ => Nat.zero_le _
  · omega
  simpa [ready,opposed] using supports C v

theorem allBudgets (g : dispersed C s) (ne : nontrivial C) (b h m : Nat) :
    can C s b h m ↔ 2*b+h+1≤m ∧ check C s b h (m-(2*b+h+1)) := by
  by_cases a : 2*b+h+1≤m
  · have eq := allSlack C g b h (m-(2*b+h+1))
    rw [Nat.add_sub_of_le a] at eq
    simp [a,eq]
  have no : ¬can C s b h m := by
    intro w
    obtain ⟨x,y,k⟩ := ne
    have := (noConfusion C w x y k (Nat.zero_le b) (Nat.zero_le b)).2
    omega
  simp [a,no]
end Depth
