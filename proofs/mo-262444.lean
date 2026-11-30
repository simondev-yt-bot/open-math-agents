import OMAStatements.S_mo_262444
import Mathlib

/-!
Sampling a completely monotone function on an arithmetic progression gives a
sequence with nonnegative alternating differences. Binomial weights built from
those differences give a three-point log-convexity inequality. The leading
nonzero coefficient controls the shifted series along each sequence of integer
translates. Passing the inequality to these limits makes the periodic shift
midpoint-concave. Translating into the positive domain bounds it below, so it is
constant.
-/

namespace OMA.PeriodicShift

def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, u, k => u k
  | n + 1, u, k => diff n u k - diff n u (k + 1)

private def advance (u : ℕ → ℝ) : ℕ → ℝ := fun k => u (k + 1)
private def adjacent (u : ℕ → ℝ) : ℕ → ℝ := fun k => u k - u (k + 1)

private theorem diff_advance (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    diff n (advance u) k = diff n u (k + 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [diff, ih]

private theorem diff_adjacent (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    diff n (adjacent u) k = diff (n + 1) u k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [diff, ih, ih]
    rfl

private def weights : ℕ → (ℕ → ℝ) → List (ℕ × ℝ)
  | 0, u => [(0, u 0)]
  | n + 1, u =>
    weights n (adjacent u) ++
      (weights n (advance u)).map (fun p => (p.1 + 1, p.2))

private theorem weights_nonneg (n : ℕ) (u : ℕ → ℝ) (h : ∀ j k, 0 ≤ diff j u k) :
    ∀ p ∈ weights n u, 0 ≤ p.2 := by
  induction n generalizing u with
  | zero =>
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact h 0 0
  | succ n ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih (adjacent u) (fun j k => by simpa only [diff_adjacent] using h (j + 1) k) p hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ih (advance u) (fun j k => by simpa only [diff_advance] using h j (k + 1)) q hq

private theorem list_sum_add (L : List (ℕ × ℝ)) (f g : ℕ × ℝ → ℝ) :
    (L.map fun p => f p + g p).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_mul (L : List (ℕ × ℝ)) (c : ℝ) (f : ℕ × ℝ → ℝ) :
    (L.map fun p => c * f p).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem moments (n : ℕ) (u : ℕ → ℝ) :
    ((weights n u).map Prod.snd).sum = u 0 ∧
    ((weights n u).map fun p => (p.1 : ℝ) * p.2).sum = n * u 1 ∧
    ((weights n u).map fun p => (p.1 : ℝ) ^ 2 * p.2).sum =
      (n : ℝ) ^ 2 * u 2 + n * (u 1 - u 2) := by
  induction n generalizing u with
  | zero => simp [weights]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih (adjacent u)
    obtain ⟨g0,g1,g2⟩ := ih (advance u)
    simp only [weights, List.map_append, List.sum_append, List.map_map]
    have h_a : Prod.snd ∘ (fun p : ℕ × ℝ => (p.1+1,p.2)) = Prod.snd := rfl
    have h_b : (fun p : ℕ × ℝ => (p.1 : ℝ) * p.2) ∘ (fun p : ℕ × ℝ => (p.1+1,p.2)) =
        fun p => (p.1 : ℝ) * p.2 + p.2 := by
      funext p
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h_c : (fun p : ℕ × ℝ => (p.1 : ℝ)^2 * p.2) ∘ (fun p : ℕ × ℝ => (p.1+1,p.2)) =
        fun p => (p.1 : ℝ)^2 * p.2 + 2 * ((p.1 : ℝ) * p.2) + p.2 := by
      funext p
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [h_a, h_b, h_c, list_sum_add, list_sum_add, list_sum_add, list_sum_mul,
      h0, h1, h2, g0, g1, g2]
    exact ⟨by simp [advance, adjacent], by simp [advance, adjacent]; ring,
      by simp [advance, adjacent]; ring⟩

private theorem moment_cauchy (L : List (ℕ × ℝ)) (h : ∀ p ∈ L, 0 ≤ p.2) :
    ((L.map fun p => (p.1 : ℝ) * p.2).sum)^2 ≤
      (L.map Prod.snd).sum * ((L.map fun p => (p.1 : ℝ)^2 * p.2).sum) := by
  let a : Fin L.length → ℝ := fun i => Real.sqrt L[i.val].2
  let b : Fin L.length → ℝ := fun i => (L[i.val].1 : ℝ) * Real.sqrt L[i.val].2
  have hsq (i : Fin L.length) : (Real.sqrt L[i.val].2)^2 = L[i.val].2 :=
    Real.sq_sqrt (h _ (List.getElem_mem _))
  have hab (i : Fin L.length) : a i * b i = (L[i.val].1 : ℝ) * L[i.val].2 := by
    dsimp [a,b]
    calc
      _ = (L[i.val].1 : ℝ) * (Real.sqrt L[i.val].2)^2 := by ring
      _ = _ := by rw [hsq]
  have hbb (i : Fin L.length) : b i ^ 2 = (L[i.val].1 : ℝ)^2 * L[i.val].2 := by
    dsimp [b]
    rw [mul_pow, hsq]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) a b
  simp only [hab, hbb, a, hsq] at hc
  have hs (g : ℕ × ℝ → ℝ) :
      (∑ i : Fin L.length, g L[i.val]) = (L.map g).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
  rw [hs (fun p => (p.1 : ℝ) * p.2), hs Prod.snd, hs (fun p => (p.1 : ℝ)^2 * p.2)] at hc
  exact hc

theorem logConvex_of_diff_nonneg (u : ℕ → ℝ) (h : ∀ n k, 0 ≤ diff n u k) :
    u 1 ^ 2 ≤ u 0 * u 2 := by
  by_contra! hnot
  let δ := u 1 ^ 2 - u 0 * u 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (u 0 * (u 1 - u 2) / δ))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnδ := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hcontra : 0 < (n : ℝ) * ((n : ℝ) * δ - u 0 * (u 1 - u 2)) :=
    mul_pos hn0 (sub_pos.mpr hnδ)
  obtain ⟨h0,h1,h2⟩ := moments n u
  have hc := moment_cauchy (weights n u) (weights_nonneg n u h)
  rw [h0, h1, h2] at hc
  dsimp [δ] at hcontra
  nlinarith

end OMA.PeriodicShift

namespace OMA.PeriodicShift

open Set

private def realDiff : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, f, x => f x
  | n + 1, s, f, x => realDiff n s f x - realDiff n s f (x + s)

private theorem realDiff_neg (n : ℕ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    realDiff n s (fun y => -f y) x = -realDiff n s f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [realDiff, ih]; ring

private theorem realDiff_hasDerivAt {s : ℝ} (hs : 0 ≤ s) {f f' : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (realDiff n s f) (realDiff n s f' x) x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih =>
    exact (ih x hx).sub ((ih (x + s) (by linarith)).comp_add_const x s)

private noncomputable def signedDeriv (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n * iteratedDeriv n f x

private theorem signedDeriv_hasDerivAt {f : ℝ → ℝ} (hf : OMA.S_mo_262444.StrictCM f)
    (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (signedDeriv f n) (-signedDeriv f (n+1) x) x := by
  have hn : iteratedDeriv (n+1) f x ≠ 0 := by
    intro hz
    have hh := hf (n+1) x hx
    rw [hz, mul_zero] at hh
    exact (lt_irrefl 0) hh
  have hd : DifferentiableAt ℝ (iteratedDeriv n f) x := by
    by_contra hnd
    apply hn
    rw [iteratedDeriv_succ]
    exact deriv_zero_of_not_differentiableAt hnd
  have hsign : -signedDeriv f (n+1) x = (-1 : ℝ)^n * deriv (iteratedDeriv n f) x := by
    simp only [signedDeriv, pow_succ, iteratedDeriv_succ]
    ring
  rw [hsign]
  exact hd.hasDerivAt.const_mul ((-1 : ℝ)^n)

private theorem realDiff_signed_nonneg {f : ℝ → ℝ} (hf : OMA.S_mo_262444.StrictCM f)
    {s : ℝ} (hs : 0 ≤ s) (n m : ℕ) (x : ℝ) (hx : 0 < x) :
    0 ≤ realDiff n s (signedDeriv f m) x := by
  induction n generalizing m x with
  | zero => exact (hf m x hx).le
  | succ n ih =>
    have hder (y : ℝ) (hy : 0 < y) :
        HasDerivAt (realDiff n s (signedDeriv f m))
          (-realDiff n s (signedDeriv f (m+1)) y) y := by
      rw [← realDiff_neg]
      exact realDiff_hasDerivAt hs (signedDeriv_hasDerivAt hf m) n y hy
    have hanti : AntitoneOn (realDiff n s (signedDeriv f m)) (Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      · intro y hy
        exact (hder y hy).continuousAt.continuousWithinAt
      · intro y hy
        rw [isOpen_Ioi.interior_eq] at hy
        exact (hder y hy).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [isOpen_Ioi.interior_eq] at hy
        rw [(hder y hy).deriv]
        exact neg_nonpos.mpr (ih (m+1) y hy)
    exact sub_nonneg.mpr (hanti hx (show x+s ∈ Ioi (0 : ℝ) from by
      change 0 < x+s
      linarith) (by linarith))

private theorem diff_grid (n : ℕ) (f : ℝ → ℝ) (x s : ℝ) (k : ℕ) :
    diff n (fun j => f (x + (j : ℝ) * s)) k = realDiff n s f (x + (k : ℝ) * s) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [diff, ih, ih, realDiff]
    have hh : x + ((k+1 : ℕ) : ℝ)*s = x + (k : ℝ)*s + s := by
      push_cast
      ring
    rw [hh]

theorem diff_nonneg_of_strictCM {f : ℝ → ℝ} (hf : OMA.S_mo_262444.StrictCM f)
    {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    ∀ n k, 0 ≤ diff n (fun j => f (x + (j : ℝ) * s)) k := by
  intro n k
  rw [diff_grid]
  have ha : 0 < x + (k : ℝ) * s := by positivity
  have hh := realDiff_signed_nonneg hf hs n 0 (x + (k : ℝ) * s) ha
  have hzero : signedDeriv f 0 = f := by
    funext y
    simp [signedDeriv]
  rwa [hzero] at hh

theorem three_point_of_strictCM {f : ℝ → ℝ} (hf : OMA.S_mo_262444.StrictCM f)
    {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) : f (x+s)^2 ≤ f x * f (x+2*s) := by
  simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul] using
    logConvex_of_diff_nonneg _ (diff_nonneg_of_strictCM hf hx hs)

end OMA.PeriodicShift

open Filter Topology

namespace OMA.PeriodicShift

theorem leading_limit {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (a : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasSum (fun n : ℕ => a n * (q ^ x) ^ (n + 1)) (f x))
    (m : ℕ) (hm : ∀ j < m, a j = 0) :
    Tendsto (fun x : ℝ => f x / (q ^ (x - 1)) ^ (m + 1)) atTop
      (𝓝 (a m * q ^ (m + 1))) := by
  let B (n : ℕ) := a (n + m) * q ^ (n + m + 1)
  have hb : Tendsto B atTop (𝓝 0) := by
    have hseq : Tendsto (fun n : ℕ => a n * q ^ (n + 1)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using (hf 1 zero_lt_one).summable.tendsto_atTop_zero
    exact hseq.comp (tendsto_add_atTop_nat m)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto B hb).subset_closedBall (0 : ℝ)
  have hnorm (n : ℕ) : ‖B n‖ ≤ C := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self n)
  let v (x : ℝ) := q ^ (x - 1)
  have hv : Tendsto v atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp
      (by simpa only [sub_eq_add_neg, id_eq] using atTop.tendsto_atTop_add_const_right (-1) tendsto_id)
  let L (n : ℕ) := if n = 0 then B 0 else 0
  have hterm (n : ℕ) : Tendsto (fun x => B n * v x ^ n) atTop (𝓝 (L n)) := by
    by_cases hn : n = 0
    · subst n
      simp [L]
    · simpa [L, hn, zero_pow hn] using (hv.pow n).const_mul (B n)
  have hadd := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hq.le hq1).mul_left C) hterm
    (show ∀ᶠ x in atTop, ∀ n : ℕ, ‖B n * v x ^ n‖ ≤ C * q ^ n from by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx n
      have hpos : 0 ≤ v x := Real.rpow_nonneg hq.le _
      have hle : v x ≤ q := by
        rw [← Real.rpow_one q]
        exact Real.rpow_le_rpow_of_exponent_ge hq hq1.le (by linarith)
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hpos _)]
      exact mul_le_mul (hnorm n) (pow_le_pow_left₀ hpos hle _) (pow_nonneg hpos _)
        ((norm_nonneg _).trans (hnorm 0)))
  rw [tsum_eq_single 0 (fun j hj => if_neg hj)] at hadd
  have hL : L 0 = a m * q ^ (m + 1) := by simp [L, B]
  change Tendsto _ _ (𝓝 (L 0)) at hadd
  rw [hL] at hadd
  apply hadd.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsum0 : ∑ j ∈ Finset.range m, a j * (q ^ x) ^ (j + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hm j (Finset.mem_range.mp hj)]
  have hs := (hasSum_nat_add_iff' m).mpr (hf x (by linarith))
  rw [hsum0, sub_zero] at hs
  have heq : q ^ x = q * v x := by
    calc
      q ^ x = q ^ (1 + (x - 1)) := by congr 1; ring
      _ = q * v x := by simp only [Real.rpow_add hq, Real.rpow_one, v]
  have hvx : v x ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have hn := (hs.div_const (v x ^ (m + 1))).congr_fun
    (g := fun j => B j * v x ^ j) fun j => by
      simp only [B, heq, mul_pow]
      rw [show j + m + 1 = j + (m + 1) by omega, pow_add (v x)]
      field_simp
  exact hn.tsum_eq

end OMA.PeriodicShift

namespace OMA.PeriodicShift

private theorem constant_of_lower_bounded_midpoints (θ : ℝ → ℝ) (L : ℝ)
    (hL : ∀ x, L ≤ θ x)
    (hmid : ∀ x d : ℝ, θ x + θ (x + 2 * d) ≤ 2 * θ (x + d)) :
    ∃ c, ∀ x, θ x = c := by
  have le_all (x y : ℝ) : θ x ≤ θ y := by
    by_contra! hxy
    let z : ℕ → ℝ := Nat.rec y (fun _ prev => 2 * prev - x)
    let δ := θ x - θ y
    have hδ : 0 < δ := sub_pos.mpr hxy
    have hup (n : ℕ) : θ (z n) ≤ θ y - (n : ℝ) * δ := by
      induction n with
      | zero => simp [z]
      | succ n ih =>
        have h := hmid x (z n - x)
        rw [show x + 2 * (z n - x) = z (n + 1) by change _ = 2 * z n - x; ring,
          show x + (z n - x) = z n by ring] at h
        push_cast
        have hz : θ (z n) ≤ θ y :=
          ih.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hδ.le))
        have hδeq : δ = θ x - θ y := rfl
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((θ y - L) / δ)
    have hlarge : θ y - L < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    linarith [hup n, hL (z n)]
  exact ⟨θ 0, fun x => le_antisymm (le_all x 0) (le_all 0 x)⟩

theorem rigidity {q A k : ℝ} (hq : 0 < q) (hq1 : q < 1) (hA : 0 < A) (hk : 0 < k)
    (θ : ℝ → ℝ) (hp : Function.Periodic θ 1)
    (G : ℝ → ℝ) (hG : ∀ x, G x = A * q ^ ((x + θ x - 1) * k))
    (hshift : ∀ x, 0 < x → 0 < x + θ x)
    (hlc : ∀ x h : ℝ, 0 ≤ h → G (x + h) ^ 2 ≤ G x * G (x + 2 * h)) :
    ∃ c, ∀ x, θ x = c := by
  apply constant_of_lower_bounded_midpoints θ (-2)
  · intro x
    let n : ℤ := 1 - ⌊x⌋
    have hm : (n : ℝ) = 1 - (⌊x⌋ : ℝ) := by simp [n]
    have h₁ : 0 < x + (n : ℝ) := by rw [hm]; linarith [Int.floor_le x]
    have h₂ : x + (n : ℝ) < 2 := by rw [hm]; linarith [Int.lt_floor_add_one x]
    have hθ : θ (x + (n : ℝ)) = θ x := by simpa only [mul_one] using hp.int_mul n x
    have h := hshift (x + (n : ℝ)) h₁
    rw [hθ] at h
    linarith
  · have hforward (x d : ℝ) (hd : 0 ≤ d) :
        θ x + θ (x + 2 * d) ≤ 2 * θ (x + d) := by
      have h := hlc x d hd
      simp only [hG, pow_two] at h
      set a := (x + d + θ (x + d) - 1) * k
      set b := (x + θ x - 1) * k
      set c := (x + 2 * d + θ (x + 2 * d) - 1) * k
      have he : q ^ (a + a) ≤ q ^ (b + c) := by
        rw [Real.rpow_add hq, Real.rpow_add hq]
        apply (mul_le_mul_iff_right₀ (mul_pos hA hA)).1
        change (A * q ^ a) * (A * q ^ a) ≤ (A * q ^ b) * (A * q ^ c) at h
        calc
          (A * A) * (q ^ a * q ^ a) = (A * q ^ a) * (A * q ^ a) := by ring
          _ ≤ (A * q ^ b) * (A * q ^ c) := h
          _ = (A * A) * (q ^ b * q ^ c) := by ring
      by_contra! hbad
      have hlt : a + a < b + c := by
        have hcoef : 2 * (x + d + θ (x + d) - 1) <
            (x + θ x - 1) + (x + 2 * d + θ (x + 2 * d) - 1) := by linarith
        have := mul_lt_mul_of_pos_right hcoef hk
        dsimp [a, b, c]
        linarith
      exact (not_lt_of_ge he) (Real.rpow_lt_rpow_of_exponent_gt hq hq1 hlt)
    intro x d
    by_cases hd : 0 ≤ d
    · exact hforward x d hd
    · have hr := hforward (x + 2 * d) (-d) (by linarith)
      rw [show x + 2 * d + 2 * (-d) = x by ring,
        show x + 2 * d + -d = x + d by ring, add_comm] at hr
      exact hr

end OMA.PeriodicShift

open Filter Topology

namespace OMA.PeriodicShift

theorem periodicShift {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (a : ℕ → ℝ) (f θ : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasSum (fun n : ℕ => a n * (q ^ x) ^ (n + 1)) (f x))
    (hpos : ∀ x : ℝ, 0 < x → 0 < f x) (hper : Function.Periodic θ 1)
    (hshift : ∀ x : ℝ, 0 < x → 0 < x + θ x)
    (hLC : ∀ x d : ℝ, 0 < x → 0 ≤ d →
      f (x + d + θ (x + d)) ^ 2 ≤ f (x + θ x) * f (x + 2 * d + θ (x + 2 * d))) :
    ∃ c, ∀ x, θ x = c := by
  classical
  have hcoeff : ∃ n, a n ≠ 0 := by
    by_contra! h
    have hz : HasSum (fun _ : ℕ => (0 : ℝ)) (f 1) := by
      simpa only [h, zero_mul] using hf 1 zero_lt_one
    have he := hz.unique (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
    exact (hpos 1 zero_lt_one).ne' he
  let m := Nat.find hcoeff
  have hm : ∀ j < m, a j = 0 := by
    intro j hj
    by_contra hn
    exact (not_le_of_gt hj) (Nat.find_min' hcoeff hn)
  let A := a m * q ^ (m + 1)
  have hlim : Tendsto (fun x : ℝ => f x / (q ^ (x - 1)) ^ (m + 1)) atTop (𝓝 A) :=
    leading_limit hq hq1 a f hf m hm
  have hA : 0 < A := by
    apply lt_of_le_of_ne _ (Ne.symm (mul_ne_zero (Nat.find_spec hcoeff) (pow_ne_zero _ hq.ne')))
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hpos x hx).le (pow_nonneg (Real.rpow_nonneg hq.le _) _)
  let k : ℝ := (m + 1 : ℕ)
  let G (x : ℝ) := A * q ^ ((x + θ x - 1) * k)
  let g (x : ℝ) := f (x + θ x)
  have hphase (x : ℝ) :
      Tendsto (fun n : ℕ => g (x + n) / (q ^ n) ^ (m + 1)) atTop (𝓝 (G x)) := by
    let b := x + θ x
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + b) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hh := (hlim.comp ht).mul_const (q ^ ((b - 1) * k))
    apply hh.congr
    intro n
    have htn : θ (x + (n : ℝ)) = θ x := by simpa only [mul_one] using hper.nat_mul n x
    have hv : q ^ ((n : ℝ) + b - 1) = q ^ n * q ^ (b - 1) := by
      rw [show (n : ℝ) + b - 1 = (n : ℝ) + (b - 1) by ring,
        Real.rpow_add hq, Real.rpow_natCast]
    have hc : q ^ ((b - 1) * k) = (q ^ (b - 1)) ^ (m + 1) := by
      dsimp [k]
      rw [Real.rpow_mul hq.le, Real.rpow_natCast]
    have hb : x + (n : ℝ) + θ (x + (n : ℝ)) = (n : ℝ) + b := by
      rw [htn]
      dsimp [b]
      ring
    simp only [g, hb, Function.comp_apply, hv, hc, mul_pow]
    have hden : (q ^ (b - 1)) ^ (m + 1) ≠ 0 :=
      pow_ne_zero _ (Real.rpow_pos_of_pos hq _).ne'
    field_simp
  refine rigidity hq hq1 hA (by positivity : 0 < k) θ hper G (fun _ => rfl) hshift ?_
  intro x d hd
  apply le_of_tendsto_of_tendsto ((hphase (x + d)).pow 2)
    ((hphase x).mul (hphase (x + 2 * d)))
  have hx : ∀ᶠ n : ℕ in atTop, 0 < x + (n : ℝ) := by
    exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hx] with n hxn
  have h := hLC (x + (n : ℝ)) d hxn hd
  change g (x + (n : ℝ) + d) ^ 2 ≤ g (x + (n : ℝ)) * g (x + (n : ℝ) + 2 * d) at h
  rw [show x + (n : ℝ) + d = x + d + n by ring,
    show x + (n : ℝ) + 2 * d = x + 2 * d + n by ring] at h
  simp only [div_pow, div_mul_div_comm, ← pow_two]
  exact (div_le_div_iff_of_pos_right (by positivity)).2 h

end OMA.PeriodicShift

theorem OMA.solution : type_of% @OMA.S_mo_262444.main := by
  intro q hq hq1 a f θ hf hfCM hper hshift hgCM
  apply OMA.PeriodicShift.periodicShift hq hq1 a f θ hf
    (fun x hx => by simpa using hfCM 0 x hx) hper hshift
  intro x d hx hd
  exact OMA.PeriodicShift.three_point_of_strictCM hgCM hx hd
