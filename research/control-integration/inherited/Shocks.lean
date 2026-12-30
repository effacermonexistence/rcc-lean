import Sensors
namespace Endo.Robust
open Change Deploy Drift
variable {V X A U E : Type} {d : Nat}
structure Arena (V U E : Type) where
  G : Graph V
  apply : V → U → E → V
  allowed : ∀ v a e,G.edge v (apply v a e)

abbrev Stream (E : Type) := Nat → E
def agree (i : Nat) (x y : Stream E) := ∀ j,j<i → x j=y j
theorem shrink {i j : Nat} {x y : Stream E} (a : agree i x y) (l : j≤i) :
    agree j x y := fun n b => a n (by omega)

variable (B : Arena V U E)
-- One family describes an online policy. At g successes only the first
-- g shocks are visible. Choose one update action BEFORE the next shock.
structure Online (d : Nat) where
  u : Stream E → Plan B.G
  p : Stream E → Policy d
  seen : ∀ (h : List Bool) x y,agree (h.count true) x y → (u x).atLog h=(u y).atLog h
  blind : ∀ (h : List Bool) x y,agree (h.count true) x y → p x h=p y h
  offer : ∀ (h : List Bool) x,∃ a,∀ y,agree (h.count true) x y →
    (u y).atLog (true::h)=B.apply ((u x).atLog h) a (y (h.count true))

variable (o : Online B d) (x y : Stream E)
theorem sameBlock (h : List Bool) (j : Nat) (q : agree (h.count true) x y) :
    freshGuard (o.p x) h j=freshGuard (o.p y) h j := by
  have l : (fun i => o.p x (List.replicate i false ++ h)) =
      (fun i => o.p y (List.replicate i false ++ h)) := by
    funext i
    apply o.blind
    simpa [List.count_replicate] using q
  unfold freshGuard;rw [l]

noncomputable abbrev trap (i) := state B.G (o.u x) (o.p x) i
theorem sameTrap (i) (a : agree ((trap B o x i).h.count true) x y) :
    trap B o x i=trap B o y i := by
  induction i with
  | zero => exact sameBlock B o x y [] 0 a
  | succ n ih =>
    let q := trap B o x n
    let z := after (o.p x) q
    have b : agree (z.h.count true) x y := by
      change agree ((Change.next B.G (o.u x) (o.p x) q).h.count true) x y at a
      unfold Change.next at a
      dsimp only at a
      split at a <;> exact a
    have s : agree (q.h.count true) x y := by
      apply shrink b
      simp [z,after,List.count_cons]
    have t : after (o.p y) q=z := by
      unfold z after;rw [o.blind _ _ _ s]
    have e : limit B.G (o.u x) z.h=limit B.G (o.u y) z.h := by
      unfold limit;rw [o.seen _ _ _ b]
    change Change.next B.G (o.u x) (o.p x) q =
      Change.next B.G (o.u y) (o.p y) (trap B o y n)
    rw [←ih s]
    change Change.next B.G (o.u x) (o.p x) q=Change.next B.G (o.u y) (o.p y) q
    simp only [Change.next,t,←e,←sameBlock B o x y _ _ b]
    rfl

variable (Z : V → Plant X A) (r : X → A) (c H : Nat) (T : Nat → Nat)
def meets (d : Nat) (π : Online B d) :=
  ∀ x,winsAll B.G Z r c H d (π.u x) (π.p x) ∧ due B.G T d (π.u x) (π.p x)
def closed (d : Nat) :=
  ∃ W : Nat → V → Prop,W 0 B.G.root ∧ ∀ g v,W g v →
    boundAt B.G Z r c H T d g v ∧ ∃ a,∀ e,W (g+1) (B.apply v a e)

def splice (x : Stream E) (i : Nat) (b : E) : Stream E := fun j => if j=i then b else x j
theorem before (i) (b : E) : agree i x (splice x i b) := by
  intro j v;simp [splice,show j≠i by omega]

theorem lower [Nonempty E] (pos : 0<d) (weak : ∀ v,down (duty (Z v) r c H))
    (h : meets B Z r c H T d o) : closed B Z r c H T d := by
  let W := fun g v => ∃ x i,(trap B o x i).h.count true=g ∧
    (o.u x).atLog (trap B o x i).h=v
  obtain ⟨e⟩ := ‹Nonempty E›
  refine ⟨W,⟨fun _ => e,0,rfl,(o.u _).start⟩,?_⟩
  rintro g v ⟨x,n,z,l⟩
  let p := o.p x
  let u := o.u x
  let path := hostile B.G u p
  have ok : valid B.G u p path := admissible B.G u p pos
  have a : wins p path n=g := by unfold wins path;rw [history];exact z
  have b : u.atLog (log p path n)=v := by unfold path;rw [history];exact l
  obtain ⟨w,t⟩ := h x
  have haveHit : wins p path n < wins p path (T g) := by rw [a];exact t path ok g
  obtain ⟨i,_,j,y,m,hit⟩ := nextHit B.G u p path n _ haveHit
  have f := y.trans a
  have atV := m.trans b
  constructor
  · have paid : ∃ k, blocked B.G d (u.atLog (log p path i)) k ∧
        d*(k+1)≤misses p path i := paidBefore B.G u p pos i hit
    obtain ⟨k,k₁,k₂⟩ := paid
    have u₀ := ((fixed _ _ _ _ _ _ (existsPath _ _ _)).mp w).2 path ok i
    change duty (Z (u.atLog (log p path i))) r c H (wins p path i) (misses p path i) at u₀
    rw [atV] at k₁ u₀
    rw [f] at u₀
    have := total p path i
    exact ⟨k,k₁,by omega,weak _ _ _ _ k₂ u₀⟩
  obtain ⟨act,F⟩ := o.offer (log p path i) x
  refine ⟨act,?_⟩
  intro b₀
  let y := splice x g b₀
  have s : agree ((log p path i).count true) x y := by
    change agree (wins p path i) x y;rw [f];exact before _ _ _
  have r₀ : log p path i=(trap B o x i).h := history _ _ _ _
  have e₀ : trap B o x i=trap B o y i := sameTrap B o x y i (r₀ ▸ s)
  have h₁ : (trap B o y (i+1)).h=true::log p path i := by
    change (Change.next B.G (o.u y) (o.p y) (trap B o y i)).h=_
    rw [←e₀]
    have label : o.p y (log p path i)=(trap B o x i).a :=
      (o.blind _ _ _ s).symm.trans hit
    rw [r₀] at label ⊢
    simp only [Change.next,after,label,decide_true]
    split <;> rfl
  refine ⟨y,i+1,?_,?_⟩
  · rw [h₁];simpa [wins] using congrArg Nat.succ f
  rw [h₁,F y s,atV,show (log p path i).count true=g from f]
  simp [y,splice]

theorem upper (weak : ∀ v,down (duty (Z v) r c H))
    (h : closed B Z r c H T d) :
    ∃ π,meets B Z r c H T d π ∧ ∀ x,π.p x=track d := by
  obtain ⟨W,init,cl⟩ := h
  let S := fun g => {v // W g v}
  let act := fun g (v : S g) => (cl g v.val v.property).2
  let path := fun x : Stream E =>
    Nat.rec (motive:=S) ⟨_,init⟩ (fun g v =>
      ⟨B.apply v.val (act g v).choose (x g),(act g v).choose_spec (x g)⟩)
  let f := fun x i => (path x i).val
  have step (x i) : f x (i+1) = B.apply (f x i) (act i (path x i)).choose (x i) := by
    unfold f path; rfl
  have routeOK (x) : route B.G (f x) := by
    refine ⟨by unfold f path;rfl,?_⟩
    intro i;rw [step];exact B.allowed _ _ _
  have same (i) (x y : Stream E) (a : agree i x y) : path x i=path y i := by
    induction i with
    | zero => unfold path;rfl
    | succ n ih =>
      apply Subtype.ext
      change f x (n+1)=f y (n+1)
      have eq := ih (shrink a (Nat.le_succ _))
      rw [step,step,a n (Nat.lt_succ_self _)]
      unfold f;rw [eq]
  let π : Online B d := {
    u := fun x => simplePlan B.G (f x) (routeOK x)
    p := fun _ => track d
    seen := fun h x y a => congrArg Subtype.val (same _ x y a)
    blind := fun _ _ _ _ => rfl
    offer := by
      intro l x
      let i := l.count true
      refine ⟨(act i (path x i)).choose,?_⟩
      intro y a
      change f y ((true::l).count true)=B.apply (f x i) _ (y i)
      rw [show (true::l).count true=i+1 by simp [i],step]
      unfold f;rw [same i x y a] }
  refine ⟨π,?_,fun _ => rfl⟩
  intro x
  have law (i) : boundAt B.G Z r c H T d i (f x i) :=
    (cl i _ (path x i).property).1
  constructor
  · apply build B.G Z r c H (f x) (routeOK x) weak
    intro i
    obtain ⟨j,k,_,m⟩ := law i
    exact ⟨j,k,m⟩
  intro z a i
  obtain ⟨j,k,t,_⟩ := law i
  exact reach (installed B.G (f x) (routeOK x)) k t z a

theorem robustIff [Nonempty E] (pos : 0<d) (weak : ∀ v,down (duty (Z v) r c H)) :
    (∃ π,meets B Z r c H T d π) ↔ closed B Z r c H T d := by
  constructor
  · rintro ⟨π,h⟩;exact lower B π Z r c H T pos weak h
  intro q
  obtain ⟨π,w,_⟩ := upper B Z r c H T weak q
  exact ⟨π,w⟩

-- Two applications to neighboring cases: observing the response before
-- choosing the update is strictly weaker, as is omitting bad branches.
theorem order :
    (∀ e : Bool, ∃ a : Bool,a=e) ∧ ¬(∃ a : Bool,∀ e : Bool,a=e) := by
  refine ⟨fun e => ⟨_,rfl⟩,?_⟩
  rintro ⟨_,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))
end Endo.Robust
