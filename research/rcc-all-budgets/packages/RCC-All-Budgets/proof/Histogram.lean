import Price
namespace Depth
open ReadGame Inverse Triangular Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat} {x y : W} {T : List W}

omit [DecidableEq Y] in
theorem monoCount {p q : I → Prop} (v : ∀ j ∈ s, p j → q j) :
    count s p≤count s q := by
  classical
  induction s with
  | nil => exact Nat.le_refl _
  | cons j t ih =>
    have := ih (fun i m => v i (List.mem_cons_of_mem _ m))
    rw [cut (List.Perm.refl _),cut (List.Perm.refl _) q]
    by_cases a : p j
    · rw [hit a,hit (v j (by simp) a)];omega
    rw [fail a];omega

omit [DecidableEq Y] in
theorem paid (g : distinctAt C s) (G : h<count s (fullAt C)) : corners C s b h := by
  intro P Q u v d bad
  obtain ⟨p,z,r,t,e⟩ := u
  obtain ⟨q,w,a,c,f⟩ := v
  have e1 := otherLabel C (x:=q) (Ne.symm (d _ _ r a)) (Ne.symm (d _ _ t a))
  have e2 := otherLabel C (x:=p) (d _ _ r a) (d _ _ r c)
  have k : count s (fullAt C)≤count s (both C P Q) := by
    apply monoCount
    intro j m full
    refine ⟨⟨fun x y l n => full _ _ (d _ _ l n),?_⟩,?_⟩
    · rintro ⟨_,h⟩
      exact g p z e1 e _ m ((h _ r).trans (h _ t).symm)
    rintro ⟨_,h⟩
    exact g q w e2 f _ m ((h _ a).trans (h _ c).symm)
  exact Nat.not_lt_of_ge (Nat.le_trans k bad.2.2.2) G

omit [DecidableEq Y] in
theorem noShared (g : distinctAt C s) (p : peers C x y T) (pos : 0<T.length) :
    count s (mixed C x y T)=count s (away C x y T) := by
  apply Nat.le_antisymm (monoCount (fun _ _ v => v.1))
  apply monoCount
  intro i mem d
  refine ⟨d,?_⟩
  intro all
  cases T with
  | nil => simp at pos
  | cons z t =>
    have ne : y≠z := fun e => (List.nodup_cons.mp p.1).1 (by simp [e])
    have eq := otherLabel C (p.2 y (by simp)) (p.2 z (by simp))
    exact g y z eq ne i mem (all _ (by simp)).symm

def agreeCount (s : List I) (x y : W) := s.length-dist C x y s

theorem countMatches (s : List I) (x y : W) :
    agreeCount C s x y=count s (fun i => C.read i x=C.read i y) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cut (List.Perm.refl _)]
    unfold agreeCount at *
    rw [dist,List.length_cons]
    have := lengthCap C x y s
    by_cases e : C.read i x=C.read i y
    · rw [hit (p:=fun i => C.read i x=C.read i y) (i:=i) e,miss,if_pos e];omega
    rw [fail (p:=fun i => C.read i x=C.read i y) (i:=i) e,miss,if_neg e];omega

theorem hist (v : dispersed C s) (p : peers C x y T) :
    count s (away C x y T)+weight (agreeCount C s x) (y::T)=s.length := by
  classical
  induction T generalizing y with
  | nil =>
    have eq : count s (away C x y [])=dist C x y s := by
      have k : ∀ t : List I, count t (away C x y [])=dist C x y t := by
        intro t
        induction t with
        | nil => rfl
        | cons i l ih =>
          rw [cut (List.Perm.refl _),ih,dist]
          by_cases e : C.read i x=C.read i y
          · rw [fail (show ¬away C x y [] i from fun u => u y (by simp) e),miss,if_pos e]
          rw [hit (show away C x y [] i by simp [away,e]),miss,if_neg e]
      exact k _
    have := lengthCap C x y s
    rw [weight,weight,eq,agreeCount];omega
  | cons z t ih =>
    obtain ⟨ne,sub⟩ := List.nodup_cons.mp p.1
    have k := ih (y:=z) ⟨sub,fun j m => p.2 _ (List.mem_cons_of_mem _ m)⟩
    have part (u : List I) (a : ∀ i ∈ u, i ∈ s) :
        count u (away C x y (z::t)) + count u (fun i => C.read i x=C.read i y) =
        count u (away C x z t) := by
      induction u with
      | nil => rfl
      | cons i l hh =>
        have old := hh (fun j m => a _ (List.mem_cons_of_mem _ m))
        have mem := a i (by simp)
        rw [cut (List.Perm.refl _),cut (List.Perm.refl _) (fun i => C.read i x=C.read i y),
          cut (List.Perm.refl _) (away C x z t)]
        by_cases e : C.read i x=C.read i y
        · have only : away C x z t i := by
            intro d m
            have f := p.2 d (List.mem_cons_of_mem _ m)
            exact v x y d (p.2 _ (by simp)) (fun g => f (congrArg C.value g.symm))
              (by rintro rfl;contradiction) i mem e
          have not' : ¬away C x y (z::t) i := fun k => k _ (by simp) e
          rw [hit only,fail not',hit (p:=fun i => C.read i x=C.read i y) (i:=i) e];omega
        rw [fail (p:=fun i => C.read i x=C.read i y) (i:=i) e]
        by_cases j : away C x z t i
        · have joint : away C x y (z::t) i := by
            intro w k
            rcases List.mem_cons.mp k with rfl|r
            · exact e
            exact j _ r
          rw [hit joint,hit j];omega
        have bad : ¬away C x y (z::t) i := fun b => j fun w r => b _ (List.mem_cons_of_mem _ r)
        rw [fail j,fail bad];omega
    have w := part s (fun _ e => e)
    rw [weight,countMatches];omega
end Depth
