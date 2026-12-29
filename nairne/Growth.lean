import Orbit
namespace Oxford
theorem quiet {b e x : S} (r : Run b e x) (t l : Nat)
    (z : count e t l = 0) : 2^l ∣ x t := by
  induction l generalizing t with
  | zero => simp
  | succ l ih =>
    rw [count] at z
    have a := ih (t+1) (by omega)
    have d : 2^(l+1) ∣ 2*x (t+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^l)]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) a
    rw [r.step,show e t = 0 by omega,Nat.add_zero] at d
    rcases r.fan t with h|h
    · rwa [h,Nat.one_mul] at d
    · rw [h] at d;exact cancelOdd _ _ d

theorem splitCount {e : S} (s l m u : Nat)
    (given : ∀ i, i<m → u ≤ count e (s+i*l) l) :
    m*u ≤ count e s (m*l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul,addCount]
    exact Nat.add_le_add (ih (fun i h => given i (by omega))) (given m (by omega))

theorem subCount {e : S} (s l t : Nat) (h : s+l ≤ t) : count e s l ≤ count e 0 t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [addCount,addCount,Nat.zero_add];omega

theorem prelim {b e x m : S} (o : Orbit b e x m) (l t : Nat)
    (sz : 2+2*t < 2^l) : t < (6*x t+1)*l := by
  apply Classical.byContradiction
  intro ne
  have h : (6*x t+1)*l ≤ t := by omega
  have a := subCount (e:=e) 0 _ t (by rw [Nat.zero_add]; exact h)
  have q (i : Nat) (hi : i<6*x t+1) : 1 ≤ count e (0+i*l) l := by
    apply Classical.byContradiction;intro z
    have d := Nat.le_of_dvd (o.positive _) (quiet o.toRun (0+i*l) l (by omega))
    have := (bounds o (0+i*l)).2
    have := Nat.mul_le_mul_right l (Nat.le_of_lt hi)
    omega
  have c := splitCount _ _ _ _ q
  rw [Nat.mul_one] at c
  have := (bounds o t).1
  omega

theorem mainBound {b e x m : S} (o : Orbit b e x m) (B k N h G : Nat)
    (hp : 0<B) (hk : 0<k) (room : 2*(2^(k+k)*(B*k*(B*k)+1)) ≤ N)
    (gap : Sep (N*(B*k)) G)
    (short : 2+2*h < 2^(B*k))
    (enough : 2*((6*(3*(N*(B*k))*G)+1)*(B*k)) ≤ h)
    (tiny : 4*(N*(B*k)) ≤ h) : h ≤ 48*B*B*x h := by
  let R := N*(B*k)
  have np : 0<N := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))) room
  have rp : 0<R := Nat.mul_pos np (Nat.mul_pos hp hk)
  let q := (h/2)/R
  let t := h/2
  have q1 : q*R ≤ h/2 := Nat.div_mul_le_self _ _
  have q2 : h/2 < (q+1)*R := (Nat.div_lt_iff_lt_mul rp).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at q2
  change 4*R ≤ h at tiny
  have large (i : Nat) (lo : t≤i) (hi : i≤h) : 3*R*G < x i := by
    apply Classical.byContradiction;intro neg
    have a := prelim o (B*k) i (by omega)
    have c := Nat.mul_le_mul_right (B*k) (show 6*x i+1 ≤ 6*(3*R*G)+1 by omega)
    unfold t at lo;unfold R at c;omega
  have many (p : Nat) (v : p≤q) : p*(N*k) ≤ 2*(B*count e t (p*R)) := by
    induction p with
    | zero => simp
    | succ p ih =>
      have l : t+p*R+R ≤ h := by
        have d := Nat.mul_le_mul_right R v
        rw [Nat.succ_mul] at d;unfold t;omega
      have u := block o B k N (t+p*R) G hk room gap
        (by intro i lo hi; apply large i (by omega);change i < t+p*R+R at hi;omega)
        (by change 2+2*(t+p*R+R)<_;omega) hp
      have := ih (by omega)
      rw [Nat.succ_mul p,Nat.succ_mul p,addCount,Nat.mul_add B]
      change N*k ≤ 2*(B*count e (t+p*R) R) at u
      omega
  have md := many q (Nat.le_refl _)
  have ct := Nat.le_trans (subCount (e:=e) t (q*R) h (by unfold t;omega)) (bounds o h).1
  have a := Nat.le_trans md (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B ct))
  have u := Nat.mul_le_mul_left B a
  rw [show B*(q*(N*k)) = q*R by unfold R;ac_rfl,
      show B*(2*(B*(6*x h)))=12*B*B*x h by
        rw [show 12=2*6 by decide];ac_rfl] at u
  rw [show 48*B*B*x h=4*(12*B*B*x h) by rw [show 48=4*12 by decide];ac_rfl]
  omega
