import Birth
import AtlasBridge
namespace Arrow
open Cell
abbrev Bits := Nat → Bool

def add (n x a : Nat) := (x+a)%n
def lamp (n x : Nat) : Bits := fun t => decide (t%n=x)
def listen (n : Nat) (world : Ring) (i : Nat) : Bits :=
  fun t => decide (atTime n world t i=fire)

theorem hot (n i t : Nat) : tone n i t = fire ↔ t=i := by
  by_cases h : t=i
  · simp [tone,h]
  by_cases j : t=next n i <;> simp [tone,h,j]

theorem actual {n i : Nat} (g : 3≤n) (hi : i<n) (f : Bool) (x : Nat) :
    listen n (wave n f x 0) i = lamp n (schedule n f x i) := by
  funext t
  unfold listen lamp
  rw [orbit g f x (fun _ _ => rfl) t i hi]
  simp [wave,hot]

theorem atOrigin (n : Nat) (f : Bool) (x : Nat) (h : x<n) : schedule n f x 0=x := by
  cases f <;> simp [schedule,Nat.mod_eq_of_lt h]

-- Label the forward wave by the firing time of sensor 0. Label the
-- reverse wave instead by the firing time of sensor s. Both clocks
-- use the same tick zero. Each phase is freely chosen.
def forward (n a : Nat) := wave n true a 0
def backward (n s b : Nat) := wave n false (add n b s) 0
def pair (n s : Nat) (x : Ring) := (listen n x 0,listen n x s)

theorem traces {n s : Nat} (g : 3≤n) (l : s<n) (a b : Nat) (ha : a<n) (hb : b<n) :
    pair n s (forward n a)=(lamp n a,lamp n (add n a s)) ∧
    pair n s (backward n s b)=(lamp n (add n b s),lamp n b) := by
  have m : add n b s<n := Nat.mod_lt _ (by omega)
  have p : schedule n false (add n b s) s=b := by
    simp only [schedule,Bool.false_eq_true,if_false,add,Nat.mod_add_mod]
    rw [show b+s+(n-s)=b+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
  unfold pair forward backward
  rw [actual g (by omega),actual g l,actual g (by omega),actual g l,
    atOrigin _ _ _ ha,atOrigin _ _ _ m,p]
  exact ⟨rfl,rfl⟩

-- The same local ternary history at any chosen site, including cool.
-- Quantifiers: for each site there are opposite delays. The witnesses
-- can depend on that site. We do not identify whole configurations.
theorem blindSpot {n i : Nat} (g : 3≤n) (h : i<n) :
    ∃ a b : Nat, a<n ∧ b<n ∧
      ∀ t, atTime n (wave n true a 0) t i = atTime n (wave n false b 0) t i := by
  let b := (i+i)%n
  refine ⟨0,b,by omega,Nat.mod_lt _ (by omega),?_⟩
  intro t
  rw [orbit g true 0 (fun _ _ => rfl) t i h,orbit g false b (fun _ _ => rfl) t i h]
  simp only [wave,schedule,b,if_true,Bool.false_eq_true,if_false,Nat.zero_add,Nat.mod_add_mod]
  rw [show i+i+(n-i)=i+n by omega,Nat.add_mod_right]

theorem noOne {n i : Nat} (g : 3≤n) (h : i<n) :
    ¬∃ f : (Nat → Cell) → Bool, ∀ d a, a<n →
      f (fun t => atTime n (wave n d a 0) t i)=d := by
  rintro ⟨f,ok⟩
  obtain ⟨a,b,x,y,u⟩ := blindSpot g h
  exact (by decide : true≠false) ((ok true a x).symm.trans
    ((congrArg f (funext u)).trans (ok false b y)))

theorem uniquePhase {n i j : Nat} (hi : i<n) (hj : j<n) (f : Bool) (a : Nat)
    (eq : schedule n f a i=schedule n f a j) : i=j := by
  have simple (x : Nat) (h : x≤n) : (a%n+x)%n=a%n+x ∨ (a%n+x)%n+n=a%n+x := by
    have := Nat.mod_lt a (by omega : 0<n)
    by_cases small : a%n+x<n
    · exact Or.inl (Nat.mod_eq_of_lt small)
    right
    rw [Nat.mod_eq_sub_mod (by omega : a%n+x ≥ n),Nat.mod_eq_of_lt (by omega : a%n+x-n<n)]
    omega
  cases f
  · simp only [schedule,Bool.false_eq_true,if_false] at eq
    have l := simple (n-i) (by omega)
    have r := simple (n-j) (by omega)
    rw [Nat.mod_add_mod] at l r;omega
  simp only [schedule,if_true] at eq
  have l := simple i (by omega)
  have r := simple j (by omega)
  rw [Nat.mod_add_mod] at l r;omega

theorem oneFire {n i j : Nat} (g : 3≤n) (hi : i<n) (hj : j<n) (f : Bool) (a t : Nat)
    (x : atTime n (wave n f a 0) t i=fire)
    (y : atTime n (wave n f a 0) t j=fire) : i=j := by
  rw [orbit g f a (fun _ _ => rfl) t i hi] at x
  rw [orbit g f a (fun _ _ => rfl) t j hj] at y
  exact uniquePhase hi hj f a (((hot ..).mp x).symm.trans ((hot ..).mp y))
end Arrow
