import FanGap
namespace Window
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K W A O : Type} (f : Nat → K)

def indist (u t : Nat) (L : List Nat) :=
  ∀ j,j∈(0::L) → j<u → f (u-j)=f (t-j)

-- Extract the absolute observations used by an arbitrary deterministic
-- reference execution. The future device need not have a depth bound.
theorem transcript (M : Device K W A O) (a : M.unique) (k : Nat)
    (p : Controller O A) (s : W) (u h : Nat)
    (q : M.Safe (eye f) p s u h)
    (b : short M (eye f) (k+1) p s u h) :
    ∃ L : List Nat,L.length≤k ∧
    ∀ t j,u≤t → h≤j → indist f u t L → M.Safe (eye f) p s t j := by
  induction k generalizing p s u h with
  | zero =>
    refine ⟨[],Nat.le_refl _,?_⟩
    intro t j l m w
    cases q with
    | rest v z => exact .rest v z
    | play e g r n =>
      obtain ⟨o,x,d,c,v⟩ := g
      obtain ⟨_,z,k,_⟩ := r _ _ _ _ v
      have eq : eye f t j=eye f u h := (w 0 List.mem_cons_self (by omega)).symm
      refine .play e (by rw [eq];exact ⟨_,_,_,_,v⟩) ?_ ?_
      · rw [eq];intro i x d c y
        obtain ⟨d₀,c₀,d₁,c₁⟩ := r _ _ _ _ y
        exact ⟨d₀,c₀,by omega,by omega⟩
      intro i x d c y;rw [eq] at y
      have off : M.quiet x := b e _ _ _ _ y
      exact .rest off (M.off _ (n _ _ _ _ y) off)
  | succ k ih =>
    cases q with
    | rest v z => exact ⟨[],Nat.zero_le _,fun _ _ _ _ _ => .rest v z⟩
    | play e g r n =>
      obtain ⟨o,x,d,c,v⟩ := g
      obtain ⟨_,z,i,j⟩ := r _ _ _ _ v
      obtain ⟨L,lim,keep⟩ := ih _ _ _ _ (n _ _ _ _ v) (b e _ _ _ _ v)
      refine ⟨(0::L).map (fun l => d+l),by rw [List.length_map,List.length_cons];omega,?_⟩
      intro t h' l m w
      have eq : eye f t h'=eye f u h := (w 0 List.mem_cons_self (by omega)).symm
      refine .play e (by rw [eq];exact ⟨_,_,_,_,v⟩) ?_ ?_
      · rw [eq];intro i x d c y
        obtain ⟨d₀,c₀,d₁,c₁⟩ := r _ _ _ _ y
        exact ⟨d₀,c₀,by omega,by omega⟩
      intro o' x' d' c' y;rw [eq] at y
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a _ _ _ _ _ _ _ _ _ _ _ v y
      apply keep _ _ (by omega) (by omega)
      intro s v₀ cut
      rw [Nat.sub_sub,Nat.sub_sub]
      exact w _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,v₀,rfl⟩)) (by omega)

-- A deterministic device realizes an arbitrary finite query mask by
-- the compiled probe, including for many larger target timers at once.
def ref (u h : Nat) : Pool := fun i j => i=u ∧ j=h
theorem singlePool {u h t j : Nat} (T : u≤t) (H : h≤j) (a : 0<u)
    (L : List Nat) :
    Valid f (ref u h) t j (0::L) ↔ indist f u t L := by
  constructor
  · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,_,_,_,_,_,w⟩ s k b
    exact (w s k b).1
  intro r
  exact ⟨u,h,u,h,⟨rfl,rfl⟩,⟨rfl,rfl⟩,a,T,Nat.le_refl _,H,
    fun i z l => ⟨r i z l,r i z l⟩⟩

theorem compiled (L : List Nat) (u h : Nat) (pos : 0<u) :
    ∃ s : Site,(device f).Safe (eye f) idController s u h ∧
     short (device f) (eye f) (L.length+1) idController s u h ∧
     ∀ t j,u≤t → h≤j → (∃ p,(device f).Safe (eye f) p s t j) → indist f u t L := by
  obtain ⟨d,l,w⟩ := arrange L
  obtain ⟨x,b⟩ := legacy f d (ref u h) u h ⟨rfl,rfl⟩ idController
  refine ⟨_,x,Report.relax _ _ b (Nat.succ_le_succ l),?_⟩
  rintro t j r k ⟨p,q⟩
  have z : ¬zero (ref u h) := by rintro ⟨_,e,_⟩;omega
  obtain ⟨i,y,v,c,g,h₀,a₀,a₁,a₂,a₃,s⟩ := recover _ _ _ _ _ _ q z
  apply (singlePool f r k pos L).mp
  refine ⟨_,_,_,_,g,h₀,a₀,a₁,a₂,a₃,?_⟩
  intro m n
  exact s _ ((List.mem_cons.mp n).elim (fun e => e.symm ▸ hitsZero d) (w m))
end Window
