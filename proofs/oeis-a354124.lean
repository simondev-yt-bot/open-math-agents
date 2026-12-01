import OMAStatements.S_oeis_a354124

-- Problem: A354124: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * (1 + x^n*A(x))^n / (1 + x^(n+1)*A(x))^(n+1).
-- Upstream: formal-conjectures statements/oeis-a354124.lean:0 (declaration OMA.S_oeis_a354124.main)
-- Original solution and verifier: @tmarkovich. The shorter certificate stores prediction residuals.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Refutation: the coefficient of index 526 = 7*75+1 is positive, but the conjecture makes it negative.
open PowerSeries
namespace OMA354

/-! part 1 : existence -/
noncomputable def u (A : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ := (1 + X ^ (n+1) * A)⁻¹

lemma u_mul (A : PowerSeries ℚ) (n : ℕ) : (1 + X ^ (n+1) * A) * u A n = 1 := by
  unfold u
  apply PowerSeries.mul_inv_cancel
  simp

lemma cc_u (A : PowerSeries ℚ) (n : ℕ) : constantCoeff (u A n) = 1 := by
  have h := congrArg (constantCoeff (R := ℚ)) (u_mul A n)
  simpa using h

noncomputable def tm (A : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  X ^ n * (1 + X ^ n * A) ^ n * u A n ^ (n+1)

noncomputable def G (N : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ := ∑ n ∈ Finset.range N, tm A n

lemma tm_eq (A : PowerSeries ℚ) (n : ℕ) :
    X ^ n * (1 + X ^ n * A) ^ n * ((1 + X ^ (n + 1) * A) ^ (n + 1))⁻¹ = tm A n := by
  unfold tm
  congr 1
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  rw [← mul_pow, mul_comm (u A n), u_mul, one_pow]

lemma u_sub (A B : PowerSeries ℚ) (n : ℕ) :
    u B n - u A n = -(X ^ (n+1) * (B - A) * (u A n * u B n)) := by
  have ha := u_mul A n
  have hb := u_mul B n
  linear_combination (-(u B n)) * ha + (u A n) * hb

lemma tm_sub (A B : PowerSeries ℚ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ v, tm B n - tm A n = X * (B - A) * (X * v) := by
  obtain ⟨p, hp⟩ : (X ^ (n+1) * (B - A)) ∣ u B n ^ (n+1) - u A n ^ (n+1) := by
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    rw [u_sub]
    exact (Dvd.intro _ rfl).neg_right
  obtain ⟨q, hq⟩ : (X ^ n * (B - A)) ∣ (1 + X ^ n * B) ^ n - (1 + X ^ n * A) ^ n := by
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    exact ⟨1, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨X ^ (2*k+1) * (1 + X ^ (k+1) * B) ^ (k+1) * p + X ^ (2*k) * q * u A (k+1) ^ (k+1+1), ?_⟩
  unfold tm
  linear_combination (X ^ (k+1) * (1 + X ^ (k+1) * B) ^ (k+1)) * hp + (X ^ (k+1) * u A (k+1) ^ (k+1+1)) * hq

lemma G_sub (A B : PowerSeries ℚ) (N : ℕ) :
    ∃ w, constantCoeff w = 1 ∧ G (N+1) B - G (N+1) A = -(X * (B - A) * w) := by
  induction N with
  | zero =>
    refine ⟨u A 0 * u B 0, by simp [cc_u], ?_⟩
    have e : ∀ C, G (0+1) C = u C 0 := by intro C; simp [G, tm]
    have := u_sub A B 0
    rw [e, e]
    simpa using this
  | succ N ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨v, hv⟩ := tm_sub A B (N+1) (by omega)
    refine ⟨w - X * v, by simp [hw], ?_⟩
    have e : ∀ C, G (N+1+1) C = G (N+1) C + tm C (N+1) := fun C => Finset.sum_range_succ _ _
    rw [e, e]
    linear_combination h + hv

lemma G_coeff (A : PowerSeries ℚ) (m N : ℕ) (h : m + 1 ≤ N) : coeff m (G N A) = coeff m (G (m+1) A) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have e : G (N+1) A = G N A + tm A N := Finset.sum_range_succ _ _
    rw [e, map_add, ih]
    have : coeff m (tm A N) = 0 := by
      unfold tm
      rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
    rw [this, add_zero]

lemma G_coeff_of_dvd (A B : PowerSeries ℚ) (p m : ℕ) (hd : X ^ p ∣ B - A) (hm : m ≤ p) :
    coeff m (G (m+1) B) = coeff m (G (m+1) A) := by
  obtain ⟨w, -, h⟩ := G_sub A B m
  obtain ⟨c, hc⟩ := hd
  have h2 : G (m+1) B = G (m+1) A - X ^ (p+1) * (c * w) := by
    rw [hc] at h; linear_combination h
  rw [h2, map_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero]

lemma G_coeff_step (A : PowerSeries ℚ) (p : ℕ) (c : ℚ) :
    coeff (p+1) (G (p+2) (A + X ^ p * C c)) = coeff (p+1) (G (p+2) A) - c := by
  obtain ⟨w, hw, h⟩ := G_sub A (A + X ^ p * C c) (p+1)
  have h2 : G (p+2) (A + X ^ p * C c) = G (p+2) A - X ^ (p+1) * (C c * w) := by
    linear_combination h
  rw [h2, map_sub, coeff_X_pow_mul', if_pos (le_refl _)]
  simp [hw]

noncomputable def dl (m : ℕ) : ℚ := if m = 0 then 1 else 0

noncomputable def sq (L : PowerSeries ℚ) (p : ℕ) : ℕ → PowerSeries ℚ
  | 0 => L
  | k+1 => sq L p k + X ^ (p+k) * C (coeff (p+k+1) (G (p+k+2) (sq L p k)))

lemma sq_inv (L : PowerSeries ℚ) (p : ℕ) (hL : ∀ m ≤ p, coeff m (G (m+1) L) = dl m) (k : ℕ) :
    ∀ m ≤ p + k, coeff m (G (m+1) (sq L p k)) = dl m := by
  induction k with
  | zero => exact hL
  | succ k ih =>
    intro m hm
    rcases Nat.lt_or_ge m (p+k+1) with h | h
    · rw [G_coeff_of_dvd (sq L p k) _ (p+k) m ?_ (by omega)]
      · exact ih m (by omega)
      · rw [sq, add_sub_cancel_left]; exact dvd_mul_right _ _
    · obtain rfl : m = p+k+1 := by omega
      rw [sq]
      have := G_coeff_step (sq L p k) (p+k) (coeff (p+k+1) (G (p+k+2) (sq L p k)))
      rw [this]
      simp [dl]

lemma sq_dvd (L : PowerSeries ℚ) (p k l : ℕ) (h : k ≤ l) : X ^ (p+k) ∣ sq L p l - sq L p k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have : sq L p (l+1) - sq L p k = (sq L p l - sq L p k) + X ^ (p+l) * C (coeff (p+l+1) (G (p+l+2) (sq L p l))) := by
      rw [sq]; ring
    rw [this]
    exact dvd_add ih (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)

lemma sq_coeff (L : PowerSeries ℚ) (p k l i : ℕ) (h : k ≤ l) (hi : i < p + k) :
    coeff i (sq L p l) = coeff i (sq L p k) := by
  have := (X_pow_dvd_iff.mp (sq_dvd L p k l h)) i hi
  rw [map_sub] at this
  linarith

theorem exists_sol (L : PowerSeries ℚ) (p : ℕ) (hL : ∀ m ≤ p, coeff m (G (m+1) L) = dl m) :
    ∃ A, OMA.S_oeis_a354124.IsGF A ∧ ∀ i < p, coeff i A = coeff i L := by
  let A : PowerSeries ℚ := PowerSeries.mk fun i => coeff i (sq L p (i+1))
  have hA : ∀ k, X ^ (p+k) ∣ A - sq L p k := by
    intro k
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, coeff_mk]
    rcases le_total k (i+1) with h | h
    · rw [sq_coeff L p k (i+1) i h hi, sub_self]
    · rw [sq_coeff L p (i+1) k i h (by omega), sub_self]
  refine ⟨A, ?_, ?_⟩
  · intro m
    have e : ∑ n ∈ Finset.range (m + 1),
        X ^ n * (1 + X ^ n * A) ^ n * ((1 + X ^ (n + 1) * A) ^ (n + 1))⁻¹ = G (m+1) A :=
      Finset.sum_congr rfl fun n _ => tm_eq A n
    rw [e, G_coeff_of_dvd (sq L p m) A (p+m) m (hA m) (by omega), sq_inv L p hL m m (by omega)]
    rfl
  · intro i hi
    have := (X_pow_dvd_iff.mp (hA 0)) i hi
    rw [map_sub] at this
    have e : sq L p 0 = L := rfl
    rw [e] at this
    linarith
end OMA354
open PowerSeries
namespace OMA354

/-! part 2 : evaluation at a nilpotent -/
section ev
variable {R : Type*} [CommRing R]

noncomputable def ev (M : ℕ) (x : R) (f : PowerSeries ℤ) : R :=
  (trunc M f).eval₂ (Int.castRingHom R) x

lemma ev_eq (M : ℕ) (x : R) (f : PowerSeries ℤ) :
    ev M x f = ∑ i ∈ Finset.range M, ((coeff i f : ℤ) : R) * x ^ i := by
  unfold ev
  rw [eval₂_trunc_eq_sum_range]
  rfl

lemma ev_poly (M : ℕ) (x : R) (hx : x ^ M = 0) (p : Polynomial ℤ) :
    ev M x (p : PowerSeries ℤ) = p.eval₂ (Int.castRingHom R) x := by
  rw [ev_eq, Polynomial.eval₂_eq_sum_range' (Int.castRingHom R) (n := M + (p.natDegree + 1)) (by omega),
    Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range (p.natDegree+1)), add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_coe]; rfl
  · intro i _
    rw [pow_add, hx]; ring

lemma ev_mul (M : ℕ) (x : R) (hx : x ^ M = 0) (f g : PowerSeries ℤ) :
    ev M x (f * g) = ev M x f * ev M x g := by
  have h1 : ev M x (f * g) = ev M x ((trunc M f * trunc M g : Polynomial ℤ) : PowerSeries ℤ) := by
    unfold ev
    rw [Polynomial.coe_mul, trunc_trunc_mul_trunc]
  rw [h1, ev_poly M x hx, Polynomial.eval₂_mul]
  rfl

noncomputable def evh (M : ℕ) (x : R) (hx : x ^ M = 0) : PowerSeries ℤ →+* R where
  toFun := ev M x
  map_one' := by
    have := ev_poly M x hx 1
    simpa using this
  map_zero' := by
    have := ev_poly M x hx 0
    simpa using this
  map_add' f g := by
    simp only [ev, map_add, Polynomial.eval₂_add]
  map_mul' := ev_mul M x hx

lemma evh_X (M : ℕ) (x : R) (hx : x ^ M = 0) : evh M x hx X = x := by
  have := ev_poly M x hx Polynomial.X
  rw [Polynomial.coe_X, Polynomial.eval₂_X] at this
  exact this
end ev

/-! weighted norm -/
noncomputable def nm (m : ℕ) (f : PowerSeries ℤ) : ℚ := ∑ i ∈ Finset.range m, |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i

lemma nm_nonneg (m : ℕ) (f : PowerSeries ℤ) : 0 ≤ nm m f := by
  unfold nm; positivity

lemma nm_add (m : ℕ) (f g : PowerSeries ℤ) : nm m (f + g) ≤ nm m f + nm m g := by
  unfold nm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [map_add, Int.cast_add]
  exact abs_add_le _ _

lemma nm_neg (m : ℕ) (f : PowerSeries ℤ) : nm m (-f) = nm m f := by
  unfold nm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg, Int.cast_neg, abs_neg]

lemma nm_mul (m : ℕ) (f g : PowerSeries ℤ) : nm m (f * g) ≤ nm m f * nm m g := by
  unfold nm
  have h1 : ∀ i ∈ Finset.range m, |((coeff i (f*g) : ℤ) : ℚ)| * (1/8) ^ i ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (|((coeff p.1 f : ℤ) : ℚ)| * (1/8)^p.1) * (|((coeff p.2 g : ℤ) : ℚ)| * (1/8)^p.2) := by
    intro i _
    rw [coeff_mul, Int.cast_sum]
    refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => le_of_eq ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Int.cast_mul, abs_mul, pow_add]; ring
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (s := ((Finset.range m).sigma fun i => Finset.HasAntidiagonal.antidiagonal i).image fun p => p.2) ?_ ?_)
  · rw [Finset.sum_image]
    rintro ⟨i, a⟩ ha ⟨j, b⟩ hb h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
    obtain rfl : a = b := h
    obtain rfl : i = j := by rw [← ha.2, ← hb.2]
    rfl
  · intro q hq
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at *
    obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hq
    omega
  · intros; positivity

lemma nm_one (m : ℕ) : nm m 1 ≤ 1 := by
  unfold nm
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro i _; rw [coeff_one]; simp

lemma nm_X (m : ℕ) : nm m X ≤ 1/8 := by
  unfold nm
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show m ≤ m + 2 by omega))
    (fun _ _ _ => by positivity)) ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [coeff_X]
  · intro i _; rw [coeff_X]; simp

lemma nm_pow (m : ℕ) (f : PowerSeries ℤ) (c : ℚ) (hf : nm m f ≤ c) (n : ℕ) : nm m (f ^ n) ≤ c ^ n := by
  have hc := (nm_nonneg m f).trans hf
  induction n with
  | zero => simpa using nm_one m
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (nm_mul _ _ _).trans (mul_le_mul ih hf (nm_nonneg _ _) (by positivity))

lemma nm_mul_le (m : ℕ) (f g : PowerSeries ℤ) (c d : ℚ) (hf : nm m f ≤ c) (hg : nm m g ≤ d) :
    nm m (f * g) ≤ c * d :=
  (nm_mul _ _ _).trans (mul_le_mul hf hg (nm_nonneg _ _) ((nm_nonneg m f).trans hf))

lemma nm_inv (m : ℕ) (w v : PowerSeries ℤ) (h : (1 + w) * v = 1) (hw : nm m w ≤ 1/4) :
    nm m v ≤ 4/3 := by
  have e : v = 1 + -(w * v) := by linear_combination h
  have h1 : nm m v ≤ 1 + 1/4 * nm m v := by
    calc nm m v = nm m (1 + -(w * v)) := by rw [← e]
      _ ≤ nm m 1 + nm m (-(w*v)) := nm_add _ _ _
      _ ≤ 1 + 1/4 * nm m v := by
        rw [nm_neg]
        exact add_le_add (nm_one m) (nm_mul_le _ _ _ _ _ hw le_rfl)
  linarith

/-- integer version -/
noncomputable def uz (A : PowerSeries ℤ) (n : ℕ) : PowerSeries ℤ := invOfUnit (1 + X ^ (n+1) * A) 1

lemma uz_mul (A : PowerSeries ℤ) (n : ℕ) : (1 + X ^ (n+1) * A) * uz A n = 1 :=
  mul_invOfUnit _ _ (by simp)

noncomputable def E (N : ℕ) (A : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range N, X ^ n * (1 + X ^ n * A) ^ n * uz A n ^ (n+1)

lemma E_nm (m N : ℕ) (A : PowerSeries ℤ) (hA : nm m A ≤ 2) : nm m (E N A) ≤ 2 := by
  have key : nm m (E N A) ≤ 2 * (1 - (1/3 : ℚ)^N) := by
    induction N with
    | zero =>
      simp [E, nm]
    | succ N ih =>
      have e : E (N+1) A = E N A + X ^ N * (1 + X ^ N * A) ^ N * uz A N ^ (N+1) := Finset.sum_range_succ _ _
      have hx : nm m (X ^ N) ≤ (1/8)^N := nm_pow _ _ _ (nm_X m) N
      have hs : nm m ((1 + X ^ N * A) ^ N) ≤ (5/4)^N := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simpa using nm_one m
        · refine nm_pow _ _ _ ?_ N
          refine (nm_add _ _ _).trans ?_
          have h1 := nm_mul_le m (X^N) A _ _ hx hA
          have h2 : (1/8 : ℚ)^N ≤ (1/8)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
          have := nm_one m
          linarith
      have hu : nm m (uz A N ^ (N+1)) ≤ (4/3)^(N+1) := by
        refine nm_pow _ _ _ (nm_inv m _ _ (uz_mul A N) ?_) _
        have h1 := nm_mul_le m (X^(N+1)) A _ _ (nm_pow _ _ _ (nm_X m) (N+1)) hA
        have h2 : (1/8 : ℚ)^(N+1) ≤ (1/8)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have h3 := nm_mul_le m _ _ _ _ (nm_mul_le m _ _ _ _ hx hs) hu
      have h4 : (1/8 : ℚ)^N * (5/4)^N * (4/3)^(N+1) ≤ 4/3 * (1/3)^N := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, ← mul_pow]
        have : ((1/8 : ℚ) * (5/4) * (4/3))^N ≤ (1/3)^N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
        linarith
      rw [e]
      refine (nm_add _ _ _).trans ?_
      rw [pow_succ (1/3 : ℚ) N]
      linarith
  have : (0:ℚ) ≤ (1/3)^N := by positivity
  linarith

lemma coeff_le (m i : ℕ) (hi : i < m) (f : PowerSeries ℤ) (c : ℚ) (hf : nm m f ≤ c) :
    |((coeff i f : ℤ) : ℚ)| ≤ c * 8 ^ i := by
  have h1 : |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i ≤ nm m f :=
    Finset.single_le_sum (f := fun i => |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
  have h2 : |((coeff i f : ℤ) : ℚ)| = |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i * 8 ^ i := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_right (h1.trans hf) (by positivity)

lemma digits (b : ℤ) (hb : 0 < b) : ∀ (M : ℕ) (e : ℕ → ℤ), (∀ i < M, |e i| < b) →
    b ^ M ∣ ∑ i ∈ Finset.range M, e i * b ^ i → ∀ i < M, e i = 0 := by
  intro M
  induction M with
  | zero => intro e _ _ i hi; omega
  | succ M ih =>
    intro e he hd
    have hs : ∑ i ∈ Finset.range (M+1), e i * b ^ i = b * (∑ i ∈ Finset.range M, e (i+1) * b ^ i) + e 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hs] at hd
    have h0 : e 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (he 0 (by omega))
      have : b ∣ b * (∑ i ∈ Finset.range M, e (i+1) * b ^ i) + e 0 := (dvd_pow_self b (by omega)).trans hd
      exact (dvd_add_right (dvd_mul_right _ _)).mp this
    rw [h0, add_zero, pow_succ, mul_comm] at hd
    have h2 := ih (fun i => e (i+1)) (fun i hi => he (i+1) (by omega)) ((mul_dvd_mul_iff_left hb.ne').mp hd)
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact h2 i (by omega)
end OMA354

namespace OMA354
def pe (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + b * pe b l

def pm (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => a ^ n % q
  | f+1, a, n => bif Nat.beq n 0 then 1 % q else
      bif Nat.beq (n % 2) 1 then pm q f (a * a % q) (n / 2) * a % q else pm q f (a * a % q) (n / 2)

def iv (q t : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | f+1, y => bif Nat.beq (t * y % q) 1 then y else iv q t f (y * (q + 2 - t * y % q) % q)

def run (b M β : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc % b ^ M
  | f+1, n, acc =>
    bif Nat.beq ((1 + b ^ (n+1) * β) * iv (b ^ (M - n)) (1 + b ^ (n+1) * β) 12 1 % b ^ (M - n)) 1 then
      run b M β f (n+1) (acc + b ^ n *
        (pm (b ^ (M - n)) 10 (1 + b ^ n * β) n * pm (b ^ (M - n)) 10 (iv (b ^ (M - n)) (1 + b ^ (n+1) * β) 12 1) (n+1) % b ^ (M - n)))
    else 0

lemma pm_spec (q f : ℕ) : ∀ a n, pm q f a n ≡ a ^ n [MOD q] := by
  induction f with
  | zero => intro a n; exact Nat.mod_modEq _ _
  | succ f ih =>
    intro a n
    rw [pm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using Nat.mod_modEq 1 q
    · have h0 : Nat.beq n 0 = false := by
        cases n with
        | zero => omega
        | succ n => rfl
      rw [h0, cond_false]
      have h1 : pm q f (a * a % q) (n / 2) ≡ (a * a) ^ (n / 2) [MOD q] :=
        (ih _ _).trans ((Nat.mod_modEq _ _).pow _)
      have h2 : (a * a) ^ (n / 2) = a ^ (2 * (n / 2)) := by rw [pow_mul, pow_two]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h3 : Nat.beq (n % 2) 1 = false := by rw [h]; rfl
        rw [h3, cond_false]
        have : 2 * (n / 2) = n := by omega
        rw [h2, this] at h1
        exact h1
      · have h3 : Nat.beq (n % 2) 1 = true := by rw [h]; rfl
        rw [h3, cond_true]
        have : n = 2 * (n / 2) + 1 := by omega
        have h4 : a ^ n = (a * a) ^ (n / 2) * a := by rw [h2, ← pow_succ, ← this]
        rw [h4]
        exact (Nat.mod_modEq _ _).trans (h1.mul_right a)

lemma shift_eq (b M n a c : ℕ) (hn : n ≤ M) (h : a ≡ c [MOD b ^ (M - n)]) :
    (b : ZMod (b ^ M)) ^ n * (a : ZMod (b ^ M)) = (b : ZMod (b ^ M)) ^ n * (c : ZMod (b ^ M)) := by
  have h1 : b ^ n * a ≡ b ^ n * c [MOD b ^ n * b ^ (M - n)] := Nat.ModEq.mul_left' _ h
  rw [← pow_add, Nat.add_sub_cancel' hn] at h1
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  push_cast at this
  exact this

lemma run_spec (b M β : ℕ) (υ : ℕ → ZMod (b ^ M))
    (hυ : ∀ k < M, (1 + (b : ZMod (b ^ M)) ^ (k+1) * (β : ZMod (b ^ M))) * υ k = 1) :
    ∀ f n acc, n + f = M → run b M β f n acc = 1 →
    (acc : ZMod (b ^ M)) + ∑ k ∈ Finset.range f,
      (b : ZMod (b ^ M)) ^ (n+k) * (1 + (b : ZMod (b ^ M)) ^ (n+k) * (β : ZMod (b ^ M))) ^ (n+k) * υ (n+k) ^ (n+k+1) = 1 := by
  intro f
  induction f with
  | zero =>
    intro n acc _ h
    rw [run] at h
    have : ((acc % b ^ M : ℕ) : ZMod (b ^ M)) = ((1 : ℕ) : ZMod (b ^ M)) := by rw [h]
    rw [ZMod.natCast_mod] at this
    simpa using this
  | succ f ih =>
    intro n acc hn h
    rw [run] at h
    set y := iv (b ^ (M - n)) (1 + b ^ (n+1) * β) 12 1 with hy
    rcases hc : Nat.beq ((1 + b ^ (n+1) * β) * y % b ^ (M - n)) 1 with _ | _
    · rw [hc, cond_false] at h
      exact absurd h (by norm_num)
    · rw [hc, cond_true] at h
      have h2 := ih _ _ (by omega) h
      have hc2 : (1 + b ^ (n+1) * β) * y ≡ 1 [MOD b ^ (M - n)] := by
        have := Nat.eq_of_beq_eq_true hc
        have h4 := Nat.mod_modEq ((1 + b ^ (n+1) * β) * y) (b ^ (M - n))
        rw [this] at h4
        exact h4.symm
      have ht := shift_eq b M n _ _ (by omega) hc2
      push_cast at ht
      have hu := hυ n (by omega)
      have hy1 : (b : ZMod (b ^ M)) ^ n * (y : ZMod (b ^ M)) = (b : ZMod (b ^ M)) ^ n * υ n := by
        linear_combination (υ n) * ht - (b : ZMod (b ^ M)) ^ n * (y : ZMod (b ^ M)) * hu
      have hyk : ∀ k : ℕ, (b : ZMod (b ^ M)) ^ n * (y : ZMod (b ^ M)) ^ k = (b : ZMod (b ^ M)) ^ n * υ n ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ]
          linear_combination (y : ZMod (b ^ M)) * ihk + υ n ^ k * hy1
      have hv := shift_eq b M n _ _ (by omega) ((Nat.mod_modEq
        (pm (b ^ (M - n)) 10 (1 + b ^ n * β) n * pm (b ^ (M - n)) 10 y (n+1)) (b ^ (M - n))).trans
        ((pm_spec (b ^ (M-n)) 10 (1 + b ^ n * β) n).mul (pm_spec (b ^ (M-n)) 10 y (n+1))))
      rw [Finset.sum_range_succ', Nat.add_zero]
      refine Eq.trans ?_ h2
      have e1 : ∀ k, n + (k+1) = n+1+k := by intro k; omega
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range f) => by rw [e1 k] :
        ∀ k ∈ Finset.range f, (b : ZMod (b ^ M)) ^ (n+(k+1)) * (1 + (b : ZMod (b ^ M)) ^ (n+(k+1)) * (β : ZMod (b ^ M))) ^ (n+(k+1)) * υ (n+(k+1)) ^ (n+(k+1)+1)
          = (b : ZMod (b ^ M)) ^ (n+1+k) * (1 + (b : ZMod (b ^ M)) ^ (n+1+k) * (β : ZMod (b ^ M))) ^ (n+1+k) * υ (n+1+k) ^ (n+1+k+1))]
      push_cast at hv ⊢
      linear_combination -hv - (1 + (b : ZMod (b ^ M)) ^ n * (β : ZMod (b ^ M))) ^ n * hyk (n+1)

/-! list to series -/
noncomputable def Lz (l : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => l.getD i 0

lemma pe_eq (b : ℤ) : ∀ (l : List ℤ) (N : ℕ), l.length ≤ N →
    ∑ i ∈ Finset.range N, l.getD i 0 * b ^ i = pe b l := by
  intro l
  induction l with
  | nil => intro N _; simp [pe]
  | cons a l ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ', pe, ← ih N (by simpa using hN), Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ]; ring

def wn : List ℤ → ℕ
  | [] => 0
  | a :: l => a.natAbs * 8 ^ l.length + wn l

lemma wn_eq : ∀ (l : List ℤ) (N : ℕ), l.length ≤ N →
    ∑ i ∈ Finset.range N, |((l.getD i 0 : ℤ) : ℚ)| * (1/8) ^ i = (wn l : ℚ) * 8 / 8 ^ l.length := by
  intro l
  induction l with
  | nil => intro N _; simp [wn]
  | cons a l ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    have h := ih N (by simpa using hN)
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range N, |((((a :: l).getD (i+1) 0 : ℤ)) : ℚ)| * (1/8 : ℚ) ^ (i+1) =
        (1/8) * ∑ i ∈ Finset.range N, |((l.getD i 0 : ℤ) : ℚ)| * (1/8 : ℚ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ]; ring
    rw [e, h, wn]
    have ha : ((a.natAbs : ℕ) : ℚ) = |(a : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [ha, List.length_cons, pow_succ]
    simp only [List.getD_cons_zero, pow_zero, mul_one]
    field_simp
    ring

theorem E_coeff (M : ℕ) (l : List ℤ) (hl : l.length ≤ M) (hM : 0 < M)
    (hw : wn l * 8 ≤ 2 * 8 ^ l.length)
    (hrun : Nat.beq (run (8 ^ M) M (pe (8 ^ M) l % (8 ^ M) ^ M).toNat M 0 0) 1 = true) :
    ∀ j < M, coeff j (E M (Lz l)) = if j = 0 then 1 else 0 := by
  have hrun := Nat.eq_of_beq_eq_true hrun
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 8 ^ M := ⟨_, rfl⟩
  have hbz : (8 : ℤ) ^ M = (b : ℤ) := by rw [hb]; push_cast; rfl
  rw [hbz, ← hb] at hrun
  have hbpos : 0 < b := by rw [hb]; positivity
  set β : ℕ := (pe (b : ℤ) l % (b : ℤ) ^ M).toNat with hβ
  have hx : (b : ZMod (b ^ M)) ^ M = 0 := by
    have := ZMod.natCast_self (b ^ M)
    push_cast at this
    exact this
  have hβc : (β : ZMod (b ^ M)) = ((pe (b : ℤ) l : ℤ) : ZMod (b ^ M)) := by
    have h1 : ((β : ℕ) : ℤ) = pe (b : ℤ) l % ((b ^ M : ℕ) : ℤ) := by
      rw [hβ, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
      push_cast; rfl
    have h2 : (((β : ℕ) : ℤ) : ZMod (b ^ M)) = ((pe (b : ℤ) l : ℤ) : ZMod (b ^ M)) := by
      rw [h1, ZMod.intCast_mod]
    rw [← h2]; push_cast; rfl
  let φ := evh M (b : ZMod (b ^ M)) hx
  have hφX : φ X = (b : ZMod (b ^ M)) := evh_X M _ hx
  have hφL : φ (Lz l) = (β : ZMod (b ^ M)) := by
    have h1 : φ (Lz l) = ev M (b : ZMod (b ^ M)) (Lz l) := rfl
    rw [h1, ev_eq, hβc, ← pe_eq (b : ℤ) l M hl]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Lz]
  have hυ : ∀ k < M, (1 + (b : ZMod (b ^ M)) ^ (k+1) * (β : ZMod (b ^ M))) * φ (uz (Lz l) k) = 1 := by
    intro k _
    have := congrArg φ (uz_mul (Lz l) k)
    simpa only [map_mul, map_add, map_one, map_pow, hφX, hφL] using this
  have hr := run_spec b M β (fun k => φ (uz (Lz l) k)) hυ M 0 0 (by omega) hrun
  have hE : φ (E M (Lz l)) = 1 := by
    rw [← hr, E, map_sum]
    simp only [Nat.cast_zero, zero_add, map_mul, map_add, map_one, map_pow, hφX, hφL]
  have hnm : nm M (Lz l) ≤ 2 := by
    have h1 := wn_eq l M hl
    have h2 : nm M (Lz l) = (wn l : ℚ) * 8 / 8 ^ l.length := by
      rw [← h1]; simp only [nm, Lz, coeff_mk]
    rw [h2, div_le_iff₀ (by positivity)]
    exact_mod_cast hw
  have hEn := E_nm M M (Lz l) hnm
  let e : ℕ → ℤ := fun j => coeff j (E M (Lz l)) - if j = 0 then 1 else 0
  have hlt : ∀ i < M, |e i| < (b : ℤ) := by
    intro i hi
    have h1 := coeff_le M i hi _ _ hEn
    have h2 : |(coeff i (E M (Lz l)) : ℤ)| ≤ 2 * 8 ^ i := by exact_mod_cast h1
    have h3 : |e i| ≤ |(coeff i (E M (Lz l)) : ℤ)| + 1 := by
      refine (abs_sub _ _).trans ?_
      split_ifs <;> simp
    have h4 : (8 : ℤ) ^ (i+1) ≤ 8 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (1 : ℤ) ≤ 8 ^ i := one_le_pow₀ (by norm_num)
    rw [pow_succ, hbz] at h4
    linarith
  have hdvd : (b : ℤ) ^ M ∣ ∑ i ∈ Finset.range M, e i * (b : ℤ) ^ i := by
    have h1 : ((∑ i ∈ Finset.range M, e i * (b : ℤ) ^ i : ℤ) : ZMod (b ^ M)) = 0 := by
      have h2 : φ (E M (Lz l)) = ev M (b : ZMod (b ^ M)) (E M (Lz l)) := rfl
      rw [h2, ev_eq] at hE
      have h3 : φ 1 = ev M (b : ZMod (b ^ M)) 1 := rfl
      rw [map_one, ev_eq] at h3
      rw [h3] at hE
      push_cast
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hE
      rw [← hE]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e, coeff_one]
      push_cast
      ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    push_cast at this
    exact this
  intro j hj
  have := digits (b : ℤ) (by positivity) M e hlt hdvd j hj
  simpa [e, sub_eq_zero] using this

lemma map_E (M : ℕ) (A : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (E M A) = G M (PowerSeries.map (Int.castRingHom ℚ) A) := by
  unfold E G
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu : PowerSeries.map (Int.castRingHom ℚ) (uz A n) = u (PowerSeries.map (Int.castRingHom ℚ) A) n := by
    unfold u
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (uz_mul A n)
    simp only [map_mul, map_add, map_one, map_pow, PowerSeries.map_X] at this
    rw [mul_comm]; exact this
  unfold tm
  simp only [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, hu]

theorem final (M : ℕ) (l : List ℤ) (hl : l.length ≤ M + 1)
    (hw : wn l * 8 ≤ 2 * 8 ^ l.length)
    (hrun : Nat.beq (run (8 ^ (M+1)) (M+1) (pe (8 ^ (M+1)) l % (8 ^ (M+1)) ^ (M+1)).toNat (M+1) 0 0) 1 = true) :
    ∃ A, OMA.S_oeis_a354124.IsGF A ∧ ∀ i < M, coeff i A = ((l.getD i 0 : ℤ) : ℚ) := by
  have h := E_coeff (M+1) l hl (by omega) hw hrun
  obtain ⟨A, hA, hc⟩ := exists_sol (PowerSeries.map (Int.castRingHom ℚ) (Lz l)) M (by
    intro m hm
    rw [← G_coeff _ m (M+1) (by omega), ← map_E, coeff_map, h m (by omega)]
    unfold dl
    split_ifs <;> simp)
  refine ⟨A, hA, fun i hi => ?_⟩
  rw [hc i hi, coeff_map, Lz, coeff_mk]
  rfl
end OMA354

namespace OMA354
/-- The finite predictor is used only to reconstruct certificate data. The
fixed-point and size checks below verify the decoded list. -/
private def predictionDot : List ℤ → List ℤ → ℤ
  | w :: ws, a :: as => w*a + predictionDot ws as
  | _, _ => 0

private def forceMagnitude {α : Type} (value : ℕ) (f : ℕ → α) : α :=
  match value with
  | 0 => f 0
  | n+1 => f (n+1)

private def forceCoefficient {α : Type} (value : ℤ) (f : ℤ → α) : α :=
  match value with
  | .ofNat n => forceMagnitude n (fun k => f (.ofNat k))
  | .negSucc n => forceMagnitude n (fun k => f (.negSucc k))

private def restoreCoefficients (weights : List ℤ) (scale : ℤ) :
    List ℤ → List ℤ → List ℤ
  | [], reverseKnown => reverseKnown.reverse
  | correction :: rest, reverseKnown =>
    let predicted := predictionDot weights reverseKnown / scale
    forceCoefficient (correction + predicted) fun next =>
      restoreCoefficients weights scale rest (next :: reverseKnown)

private def predictorScale : ℤ := 10000000000000000000000000000000000000000000000000000000
private def predictorWeights : List ℤ := [599858136179735073405317485500000000000000000000000000000, -17410736381042389908672568770000000000000000000000000000000, 325307413740298723914447704700000000000000000000000000000000, -4391617359973742954160712424000000000000000000000000000000000, 45578463369609577982745580580000000000000000000000000000000000, -377801778685508006577391605100000000000000000000000000000000000, 2565092062531707329924034043000000000000000000000000000000000000, -14515643013437321720003619440000000000000000000000000000000000000, 69303634148347041525180532910000000000000000000000000000000000000, -281530344423599940700963703200000000000000000000000000000000000000, 978478532706375197484522758100000000000000000000000000000000000000, -2918790793472183332377434142000000000000000000000000000000000000000, 7480385230560963783415790981000000000000000000000000000000000000000, -16453890963160009241520862920000000000000000000000000000000000000000, 30964660537747494414062229750000000000000000000000000000000000000000, -49580144654423890169408558840000000000000000000000000000000000000000, 66977371649131715998693657370000000000000000000000000000000000000000, -75410777307185362517246268590000000000000000000000000000000000000000, 69544419811730949457168046210000000000000000000000000000000000000000, -51220942822043996635416255280000000000000000000000000000000000000000, 29001686399197183017974048680000000000000000000000000000000000000000, -11864160487277122833825203130000000000000000000000000000000000000000, 3124224037938538688540471141000000000000000000000000000000000000000, -398060921943737709579787013800000000000000000000000000000000000000]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 12000 in
/-- Each entry is the exact difference between a coefficient and the floor
of its weighted prediction from the preceding coefficients. -/
private def corrections : List ℤ := [
  1,
  -56,
  1569,
  -27710,
  352775,
  -3440620,
  26687693,
  -168685782,
  882994759,
  -3868081690,
  14265229038,
  -44369504097,
  116051425440,
  -252823698735,
  448900222392,
  -617235920576,
  560532672640,
  -45990164003,
  -979162468108,
  2143975588424,
  -2624091226032,
  1499588881436,
  1569743963235,
  -5634387422762,
  8130633921102,
  -5518981968267,
  -4642179730363,
  20592304989193,
  -34023440942173,
  31015756290683,
  1970476232034,
  -67373006039877,
  144482401224003,
  -183114829202602,
  112639699366658,
  125679001881003,
  -523544441741757,
  942639027127269,
  -1076572634634530,
  489783616361214,
  1202078668780016,
  -3965530429779945,
  6842986921993042,
  -7541889422785996,
  2610812271509929,
  11115299671877952,
  -33284156676862845,
  55425265253457983,
  -57348044136693144,
  9429186248290389,
  112944957745562681,
  -299271531200196709,
  464681626802155024,
  -425926736448910160,
  -63420925707295826,
  1169472645276506377,
  -2711269809865105172,
  3850656776504444865,
  -2968245464473671083,
  -1904591226533871342,
  11736435856975670750,
  -24219727866228015552,
  31395663304250073553,
  -19233390316381752706,
  -27761048696011040237,
  114210903659366217628,
  -214485113302300611918,
  254374679953353055524,
  -112208950902187794603,
  -334328662671293074011,
  1095166601275742654665,
  -1900153612293376137294,
  2056426369319984592241,
  -499415303909655898759,
  -3735521081538650120732,
  10460616191269847869816,
  -16877088166703774585951,
  16472846243368175719113,
  98590832613753348836,
  -40279488194199645509229,
  99755010937250272932432,
  -149686588222498784020855,
  129061320332149713178520,
  44392864778918702372366,
  -424228112230362835009017,
  947916491774092909028208,
  -1319750486492727830733594,
  969954007610505289002195,
  809801980942355827262129,
  -4397823903460965480378976,
  8936298919369741980524650,
  -11542694621248728427160908,
  6851078184259873105770830,
  11408444938716167834953887,
  -44222733498245961640080517,
  85111430370824151834032281,
  -97800283578577586512587383,
  42703812361137805210707102,
  128432642239762774337773886,
  -498731283926150711048298828,
  626273863201749638135634763,
  -1249212043006177067493342474,
  -658470856882099616848940082,
  237577464589474777005281406,
  -5496532423777156958107919805,
  10799920652975499387084592205,
  14444984489785433872070189069,
  73172990144521381373137576026,
  213496105900115271789618479399,
  384815633047396960655375496325,
  807763497521243619067496608065,
  703496820774057664346212780921,
  -950637369778853305249359214558,
  -8125493188943628890628419630408,
  -30932656825438492335779665700867,
  -83240091696339870568486073738248,
  -187263089078747210608144335627295,
  -325326717126763994144657588700141,
  -327040235516545770751870396089668,
  445201847115751126382070683706788,
  3846907231367516767124844146469147,
  14018310221734843472846324941015886,
  38447952206597463524926455778802052,
  85214746608785754499185010946524698,
  145462802408161944061806242273168735,
  133520266213886985467822959763895107,
  -276497201695204606244243400826564688,
  -2007187365036366612576147770930077613,
  -7190508959696254401447625080329757060,
  -19749717581592152524093408439201679752,
  -44321857650180606657902512764026879826,
  -78070965177447018379116177495529207160,
  -80734982754429456678145884114653814839,
  109517966136381937157844430388773567447,
  971881821310743836033319509145164256084,
  3673786301256220629830880094557970891761,
  10558507881850615249018833573181540385318,
  25115631236181129325853135243681462511921,
  48945502036586379927173165192596862754097,
  68335120289528919194518785653775504267319,
  12087972731424210473096901500192646740615,
  -358086492800666066595163499676533228469271,
  -1689647112948165121489076141365654449892051,
  -5475857912505230438279587506703866140884919,
  -14574431159814781047069813068672279079162275,
  -32904034152866022182012050727418773112927040,
  -60811298860429487571198698775176568407792835,
  -75377773773552713567031511172875369120132817,
  32513304604387750375610213268400581554176623,
  628435482714359160423598595149415940109832227,
  2731937649692284720402290854366313185803051712,
  8785971054010782327557212446118256802428470362,
  23670524788206193212443400875813435268810348388,
  54304046935023137741964803047784217854462338660,
  100539722135834524578889360310686333395374961737,
  113145719945025414103052604518975563864656913439,
  -148153853502804879912247790650229365647314351401,
  -1511369426803023999660828064187855166274664891185,
  -6315214880973388471208774383949862587637318638522,
  -20047377092330668392875727639966786465844877758011,
  -52574081610409415285082676679006618244293716411130,
  -111855378067923084326101967619910954895878160946908,
  -163068488674535343366276540440372965710568517006208,
  28044220845014741752241531442438692603133822429154,
  1365371093475149556609267319928995109602740615094016,
  6566621012835362139337839288634599581706907686500184,
  22240518129408849546009508501245872876334480450627321,
  60340645095596511823009566137106831924271728019951549,
  129010918739104557331678780248956194007394609998960675,
  174483401128792367464415759855361305971458623320899643,
  -140955622039184470131602053038165312485834815175758904,
  -2101817364648538051521517850648568399303016487385668759,
  -9525125498266964867246677206177846864319793492030403187,
  -31480512529675139680613118268532168859221075021074155163,
  -83282822598704041966227903726929808007996569631762449469,
  -169293294572670275662532418400497149076322459071089897656,
  -186253343210756234376698145350413693978232847248431875870,
  433174482756565589473267912295202046542645957554611352785,
  3761683772126879725677365585071247674219144593191473179704,
  15808487951498532959913652222525472924358545312281993597138,
  50466754726155980987201920610384095675915788856767570132234,
  129781878952390978982733386002327345599686032943837785947314,
  252561840083606255537232494418465258659156070771175360908360,
  229399658899283680898966015662984144066601891808903023217952,
  -912144782732015009918213506849049763539333953692471967672791,
  -6642091735564643233817866635254198228731036749834413890085424,
  -26879226883306621542083287097255759283206950796371726797063634,
  -84236654122463757246841459375813088858166291921535259216167239,
  -213557023208435958009554948335837968801522043606370676602268546,
  -407442068835752294489751043463333323144179764963296963629710719,
  -336885979830207934869753189883646594077714323136014600678849891,
  1647565314554985127554048852647254510111615563662166586614802823,
  11382246570310507774766926459421683853680023371263479688669780739,
  45474208845299558221378796111662876568596135731252769631112745084,
  141654703987438209618992171873688363576340935514881995489933778978,
  357750190363753270152996091372229594087313796172851705263425680971,
  679981467573124748486537456271832668396284761983907351008405064016,
  554278337906518618789211921637431334463675213860149167430687780931,
  -2788407819329719850443010151084478106975665924298636086273694468511,
  -19140324901441888512924812538724393805812528120718284969643961912304,
  -76378779611803710339307490190740086264757204051220907204429750816458,
  -237949337736933497845683488958377981316523192773270475906047198033455,
  -601624640360067685437213808761124830198135917629339254118651907269135,
  -1147240282625619814385447718691142674901386706100580570067285111654970,
  -954387058120954184307487552827959308375761246562177183475929261571269,
  4600383491628905963795341241680547073144102265307153960910163821152712,
  31910685807164812681714442278555542819404409677599524108805251076303118,
  127763729575007100586615769994102093049315887577368330989639174773226998,
  399018149903968926423455476234168097781846170971614339946222608846383374,
  1011795671470150956455662463907791670507394277623262802684449439070083932,
  1939762996296428691040784705659482666956237405021371334116083858017146751,
  1660368767368603695186889225929360293665795362545957020016668773401205467,
  -7533546355210158194672058394244688663966713943545788280657608413845011104,
  -53069219278284857640821568318379762339730485582195615587135208227392766840,
  -213460936294877456996872776839084441719592857203553467959363271160630640387,
  -668723118043234797574354604489913843825338183880169223462251762314387421274,
  -1701209430436653195263003682503205583714907443981002406752117559707625721512,
  -3279456813065502285901621635875422098460615232290986216770026346489172541772,
  -2884371306325745062485936126136560809942828727312286192089062448214326484157,
  12337753819538424473574834014656182523904632474216378299544924342831819372181,
  88298459772563020380081384772672576757614698421365653335726646807118218842657,
  356819608146450213330137033345251210707896464642150720682987824643806874005192,
  1121252492325416090598523528986167479792100739734920301288220348990130432258755,
  2861321385665494674720058563269180333188594442201239869700662239465289366780185,
  5543912221078312992012200613826429265960559521035122238174889955619953210970166,
  4993612235558301450502118725330705563156510776089125150239887129916819691699152,
  -20256384061987487652907871422340741243400387800860203898214274113186778994675278,
  -147150565961969131626041219325955008908555332104387071088057367809141923381186897,
  -597234579410911281315739508690330165455338615040514894604216958020282983900563569,
  -1882080169442221281450524729047275500082379605888181626179944775401494741258436047,
  -4816748951463725808147131381450534451230572705761455461015868296498672589246713305,
  -9375968030700475867669596711549565956131814557026187485840351190901271021767743267,
  -8624284741630445657357413535103548921495474679736626867677057445932264639743994755,
  33349421282267372122082042204431140760554362292451421891475670235197169585669757719,
  245685610225961808294145968143340142043049381518997722209169479438490675309750764667,
  1001200476539280818250408726523642263756570241747493865094977442292266732203094995318,
  3163528966062861075797072761058213809838047375700616738406097450492477651769074004326,
  8118202939923560318679338534534944219258010468010526408614728610150906579062631867103,
  15870654524087498744736012156836476374557925976812575673559875529135125194888956107101,
  14878526012504212841603059715030281930559554838728015909390611886798954139604323555541,
  -55031301436924902734092706774083278820876741424781621609054406026369873531013534330276,
  -410925921787706978696995650437100574495167472776882972980140441606308511059397022676249,
  -1681041092274646111718291779217757406774234512067053165439999423052299807586822018496867,
  -5325163003189104669340242224211547701174910654624385780232337115329851093689168215058929,
  -13700660476296292473094346351583619655248250056188184358700552803839128735484117209889361,
  -26894516732324728308292969283312763958652931292368639888943023361340608462296833028598191,
  -25665498329578307684375241886488015485711492773666710028512317682400315643967768568531519,
  90965885851336034847796342864503172448518470573988741845394352004292621894645895055462297,
  688380997294011749491837221647528684987842095146632076423908622206943185582260569421884337,
  2826667099829208253593834462789883052808349752748741692843228510707998290140348878922196905,
  8976429208299909694234440667126163180800845467230324255164220176925704464452034665591906973,
  23152817238407542725129924610875045451695271176156085170485022220814032836819102164801238388,
  45631557920902949893477490179234026512483350826474305603704876144112599605018354471283940361,
  44292499383619799499093984008503985833722114016875969538079126514795209507360712003647438711,
  -150555745248039673438198313365178495834762708844473244597042279657310150313725800211467226789,
  -1154768573846246117961256636168495489496471176616217808746283588101842870380483811380855536809,
  -4759466896579695215915318016786519288037855798281233969303797664681711164839873842613495878655,
  -15151246089668751030294049904760178154554889939623254499698977464086299176719166615853335558936,
  -39176486113448108494494955001712496133293257013617630741745358494134858679631618402810215413514,
  -77517400805556927557648934026972008691675582360869933050922406567228809273100207326322190920229,
  -76489990144199955357463127511148807279178481031674757468550101799717139920544707622501326658431,
  249420794006654590328746624861293642427640746360051914888773776629318161982252235002622867828614,
  1939535362710240277474645139889234539344194982746479193507444676298680989778633278432458133761069,
  8023826211163555180348985627112230717499707857832742335752531240711612701783963373830404153844798,
  25605204084333000048922659881276090402024150077411786601089364970917836556987802138845419503465760,
  66370456771973047207877516267805429999108718891459260038333684867598199076076759200553390590036324,
  131838954962961166258312998683801448241668301268312128023791354257358077287824750661226388257932771,
  132189959229619402222453356619258293067515034690298045829044390973497807233449741857413949539992189,
  -413524157943120249354202091956303740466594348781239947127343463103388222921619713596473484381694864,
  -3261289894645089437392396851007667290479184142330743825483218274814963067381485092567135973750949101,
  -13542665357606058039649803474482322306047710054324356524288509120003472701627492881500926206352706750,
  -43321865100117309730097683675634142543601719809531723514333941035631194089755335078957327887960160425,
  -112568973987011145242769456927996088637057742340457046100955553226052905007696710053280490220620979981,
  -224475695833112765500593921354056239897205194888024767015634438178752583104396597779071536238283314546,
  -228612684730281168823082890207375985791594082847004097274819399295043071521428913906515197578201041079,
  686040788901713087324107657569045408640682267106116317104248894013878559559010942697578353257959555289,
  5489521583566736008975880253327773173790122943067911053930595573982550201037836895562288791523176117724,
  22881961403033100858197354480792541160839063475598346909441165719551604436809142845520363251973218107803,
  73375893031069883893128628577748209700920843317471965837557124864585571621549449204907892607291285051619,
  191128883246367913793660641406856217203999710230015023650047772109860669750978416353487597453024380090945,
  382600516397720623722459475973825889274103371686313817646594533953764279975720312561647326308878336406720,
  395626772221357752367441656531948673774774701249455668750659956599793958245056946395440538126706980211044,
  -1138792879853259173799127475791256182433122800199686978268891519984013465186201972771486522262287456422649,
  -9249222652431894694454492255801623529642620420388925045768053857016169518078340695659929911201114447684713,
  -38700925425643678794966176535412419806511813868906219775262787312432369310681855316517487794387579990151873,
  -124405509516447088740747068616490061894337106022956920389984385046516506890966562404709889166676041620134387,
  -324840483874188176199114145410295771899774028150086806142172941024457613537586617410329806738136499209872710,
  -652746224596029880574736952284763059543342335457172448052910951318491189184792841584533633009963042372663523,
  -685060283198382197761298403597330790097766647598620599497925172659712180654191192619790890737412948602013770,
  1891288700056081776053575954486866771221825729701991911177904566617873697753094292539313171436233206528614266,
  15598344136388643426068403393852544745410731052960588439418048306702671470732272669502936117824453171480067042,
  65518633020527291014313192362596125807496899859865554093487128209951644012897523996292972023866735215802933026,
  211126069233553489755712034530116199350050806782931562983571133619736468678441998527537913043290418385034970130,
  552619147918385628748324824081963369587441583855241686727348644668032758152162725548786081690167479043609986548,
  1114656030553812228337639163505691957956678256572750906287830725888134473956467418207999342009339886927061702108,
  1186881355004741947511241257603702391257910522662123495474320364910445605930327786176456720315204629688373831454,
  -3142419058989888370571522999128159479720814852881737564112244728383347956981383170568391504706770557547307559502,
  -26328965772579186983623456756387771385326138471090053448769548831038929132504602815592801236551792402774444390690,
  -111020369082387793031138703886658504154819688928247671643218974242845125433861988221226654174381574373329466845716,
  -358623578298621507337753945175341426815957186720575522980642233961837988755715856091163178642472291449403955999385,
  -940962048947602717357013172493220217519637708574216981320361307361639899900911491648493188743826674622610080335007,
  -1905079559255450045337970178901016892495179707273391343204499196169170137791130550746989377148777371364219060890259,
  -2057326034961729931969186548268009243078375081773705708019089540741113578854122935503723380562755252960947795512996,
  5223221482474079910850656765097744969790886515967716338691840071837088633801234290642617645226639197424348508181432,
  44478711996585403024002780299880841819554795377734776174247442718830983851199596811227511257041399086390344347072006,
  188284973549269986704988513784501449995172289954847322962650892367831713711608036524282261236269647939529402701265628,
  609692991966889720333674730967801929723769013536709100030675311654054504837545306182936554782313213833142252801759751,
  1603574914428975631387226718521784661087839457225175225670948975096419932666028493136849565102412899162031306633012985,
  3258679214490625050592885683437917003473626451827207656547659115148781816598135947973751503180128616120703006655188377,
  3567810435310037029120871633801632808380194628394451659300965219357209714583474583430920979248326004391263234032044243,
  -8684701649234379107238357593489248009741120163533767111636218253076968384503258962759534879913943261845823837567183894,
  -75199649671104512975153014771495081330921138576390791179504067061669998712092354065737840917528168857399568478172888253,
  -319584680594913976342593868466477800652026683938802203441067231401058029445231650871280817994653574570701035989981963406,
  -1037387744105393393445282505245579327056930424882488570046191846199662415552506496202682348390055111904700079817691156193,
  -2735014201698203640385553022043145797295731452381360507821128619724906285949149448767681705888661792331682699073670263956,
  -5578388337444025536999724024594232368088484201846212290007074524712212547112814227968059417680456156141265791928859428806,
  -6190010999681476134864340242203042820819953484577318699646376409542979578642509118051653962196962151668619040497208852612,
  14443973331907462246905514367017348564401057804502896930680657430113315127713254741960412485655813371276646804080344465702,
  127235302892076760515055149595862661901097710564281007409019408418925778561659459796391502896519519466476904544608916481509,
  542871176906035818995719124516763921602566606712833898581104213751570393268625992682850508739373370193114059599828244424962,
  1766493102289030965009040440998785531092586140405480905095411807667688792303643123106558481189409640293597891834271045686125,
  4668384692802426823955488291527368798156185737647746256638133683065287240431878800724210044203011258299012035696609447648758,
  9556489171291057626524397497548047892890816584367984977975887238754653885997791992448259010285845200159921474603425363496492,
  10743899901863463618990123239406294259066212046754321046944626451395477355755345640044947359179615832755356099294132321881389,
  -24027376256792878522936298047254531600969179346638831275237026298566584443499686565184562619955407309054625935032970571214247,
  -215432617854708626478381391596483700234539564529203190865426475983737601299787551470642250140519154721363482680284992385567080,
  -922852683265014013038649131265159337944116876355233542904389142924570821825740259351508347802781063196381918639002537544395061,
  -3010288540637515659048819583591227883291571458366570658265530289075847729388735845950948753158219927163578746840013587710456374,
  -7974345182931264804166169978727524331870118021958962106715408390775632519958275270496831337958590751561253050400562317576815940,
  -16383078120499568192215638735810127897083128246161966997237677366202754567637976605643150436584710434573321274370360406243195280,
  -18655389618607760115901559589527313208885625084435871623199927078662642503413535404455051197781109460814071234658316857891225185,
  39974786721647245270941494392378302517449504924499558367130100629431029399419299989770031217537422800064852796328557369928737431,
  365016074671904537575691362993050102560637888308281274800759726151634597187675034563288636702811864171962198563451690210350806288,
  1569921314858286048773802437631972071987462705201842709610003350902337321251657423892929323108088150100481458651956716862621316395,
  5133517156530165368984500250032340215825285942305738471288548460907269442610890955305911810745842164418491243280009689677011650465,
  13631082584944203667842945697152092787718420095225474239602696905441940565134122171367062633984572451761158441623684938037802578089,
  28105162680320736428680965836081549684750598241199768777852602628706779348690343771273013501783076613181945500805445102458242408236,
  32404861163551738937275735758447677068991458387557995844636265930096239226111798206489890245550943974566286956262007450183920611406,
  -66511715593346343557144794223614597187751109577549576595906239660418360716401615688195053059863588676517372229354927374794873463061,
  -618863361442827639028340487653621370153723451691045343282369027098811442576909556880030857870182263463937987364310023099726323063638,
  -2672509963202656714206515113195831407134292373255663536012875253027994421362850009860773706155015347626059035749373610314231832365461,
  -8760297762260326993645628926277076641171157527246294178502479553602536286475986122362590050708519518976265021779349550273988960589633,
  -23316267933618195106365843292001325389279974611646581489197868436379146870628271971820615915926192335250578866050016972839632229265402,
  -48245519627158305792669320499148841577468918635818823893587583240911594893458481964458961551478873999569136797495174568671871732825426,
  -56308193109657338458817693294060040596762302442791352052701741844906075312850581792381738518640354120451992159750211364250706300915750,
  110666006557942675655795430376603481196642413594545125141120438396146812190395927356411244045978158083619325581314376334338664282559374,
  1049895832763024256805338765740314670607620795903917103090152101597115168015142420796510032096349496319307667304713755009446536971090802,
  4552433335725682366839332219891210109290525555626625155650330266995213594711126580186170264237160369304671559769392980337905083928372902,
  14959144198679344090101236061204020107227546710342428412700193262570212371781218253380961830197095512433936448669737552487451066096945676,
  39908770581202885405421061330476513935283658157066940356158114657036434205915468450091038340892847769934222371072029866898681862588614076,
  82869695304193098255420338320410868416041269044281333802847060161569298443310080716980811804599333172333436349147009778652266182283276144,
  97877105802799915459889014070582845712099125514272741590443723548610653954087267243577707000296256299246322271791009816125089720072822244,
  -184122174465715634023544625594610263280430997587851928032435089291777971690327148211546201897039964435453618946454199032979902205301603053,
  -1782188127133760169422906360821371557163879199547780246482906540684835810863405647571345073149677789529910952322697871562956540078801543860,
  -7759582392561955260942407538120580693614552801407975576287503311669991929462379301679363438263261130333422834501893916612269438323104891741,
  -25560333322807577402050649226207685033384100644402153714228828736103098627612852890632881721209269029619935353209739624814930631277483752942,
  -68351224276800664990184880056296942853101218344059877320774725113231515726095115653594201452068787613042139385062476836618306425507113521969,
  -142426458760671183694913520651311118537747882616183628978296270958605007884284320161978806422616224777398076906971086993771614658556323879598,
  -170189065010349296366569794041385401903405008429488237705252256834279050451453190361545367707311892160239521785462827582421194807252779974796,
  306298588786676074043262444674086860116936263709979277415853499027938962750803622369939052848035134017338499954923222334616589094394548645860,
  3026946790337080228725272007732609983053100466092463907302484898711381801673621191997262649100969790918704695403505194462486308406442902526816,
  13234027297725848973347485019927515585272822615697118759512565842734131642296222091779855847597033293270091613379648080195779625187892386811442,
  43700534547407115094199082674887573972995195769162258003293422952041742670236483904008678473531071681802529957874220982846013831747619983095134,
  117133632541880448609948487366384561629942493425324482276317005602146984213090685035898283987322157712157332783881168206371664222751679030206013,
  244923689012750685305759275161972594979151140398509293170843601225598966114123039769323911956920561598574354535137582649883126443495287895134158,
  296016891752080984449418635588811913017665295347749526632505752256673710867020077002173789603891343044365178630531622526533306198744289239232804,
  -509450023921146593963690887965121717041152667563671605986293983759497440108476077509566107405130048884436828508730751738387350163212936207477272,
  -5143854342329223118958214858691152244371505501032802888573392223120538426408484935846586708268069398188516951573340677109505865893512728709826547,
  -22583630417508431487374140817394092363639199076153555624573105073480237000856534372279360807387406521684461445808606910038682867854742362653619780,
  -74757837662590666218838412007944941861069845684522385987979096648025362121125452273370367825010507043481619741026191025269523598362717502254011540,
  -200846233410006665489192451732293691996635756896308733227690985248806781463380275148817321743903935042985533154423991750380423911394756430890762118,
  -421410880081137459453830418926131246012367127903819524792178120884804198828243221945439636554943627093496660292641324226747238222886263995702022209,
  -515026238066520827351453484106562437790470411348269445996508231172926137932132404468913116509276462030721268298938081738696298642723997302260981109,
  847121330804463083513713709026361568255981123125385697450481558410792911048233709534231573736153885021263589639958456928051766882059338025732418482,
  8745699552547637552075958702132523434194142182826393679080739971447060458079862743586751809061614908707120845606087705767078815005978970027547745094,
  38559671139156770034397320940417102459259512066230715626884302733143472960085953017637626892285060925257872788735093576725149548917441974646112373743,
  127957683102334366834360956012859584965825216622080294074599261487755147504756545031949238712388108281526771479138165693679734157635058552801657531245,
  344574047688017485345250876400788066273663963615070483037860615765083107365140922485089596725472161707310291620566923546798877366011418839370563668764,
  725447190081691882828712101113227012808363175849235208546162056622246612339875912058258188262153152361765744030684166557854262860640922828248043163978,
  896322613202554880593849047715990082164266983822755074662622680558426208762737900205883953368026800035381902534493927172870372754680656949747570580521,
  -1408139385784582057521538999721195172624822351539095247274977998141039655493518832352743229997698829781027932866139385458038179851120194309055913945029,
  -14876899618690898189914626043970079018503927229151215531847134824468498998252874805832726961937512906542180371421780728237203211441433327607425394200522,
  -65872035723572280300870987947571573133810095597546038947840574276177365965758172990431454122192739646368088431843816371496430744636115745963680082603513,
  -219132178145546660340317461923433625748266018902124796183232931631671040674938575395793933851791748857989753905433584565303384789098470109090049672828462,
  -591464713335420320143800930260231744428355451104653577632786392993618804292276359692735086023248628738725125424595228440801788844479112047147027698112914,
  -1249458438317729557600068965013596175424416652967514224016033428186658348415361984363365522132856682516086672125685542021254809323326864312900674464382593,
  -1560328368213690575698697772306662065152890782619970832184296040682708637538705579035019094223579740569718297955563901222102437520198716308458732550652352,
  2339746074564618401012613121934674129593684871669793328911833881613913720550167898493240062650780304360337308144287459055437960366317646468545394269688553,
  25318198800656821129866097261411631623257409448687091008038841959047398976813492896249193666001533274627966412311463111716590185208066145978652878884811584,
  112586925643349431974586907169895136996662702252826806577025402716368787096627042934088944724454230638110654872322310453122620148194893858585854246218961488,
  375462986323945931013645474897491099813511462081250446990616862910461592821268956931287539307092987908493644588945614168721522574534075075994805917760753680,
  1015765979761850622176011316789604751877034118544243298623934437823265021250476787052328387236757431178641035327033119102403396518911873136664988500917426427,
  2153005596424141626398234910995063806612422014720989130197399312879789788855624070165068024276250780697996198500752692904340075763575170871900820025067975935,
  2716934663801129366834229267066888861466946397284271329301284874033292938735542901559988473577567916543890057027120397072659400332552675137288003943393856612,
  -3885796766884170824678384415574892452667805470557537329796796866276197487437363533874586348761952008214327908580104932216146220346274707186861025410191742391,
  -43106887340304889189323320560073782641256145842529415838498686605635752038633506801255847418929401100132634839127505924405114086840037948819608630207196978738,
  -192524211447333391086093517300809558795760024857398173391151294236657609637019367572744055937776791768401703113605975597012993773161216283031996154557244915567,
  -643636734228668237399748319837412469834278387797844086645703442795281878420408321863161902714844973280903721472194771773358754388978425466745511489154961243268,
  -1745294318167146748536524211322598669153008694284073112341917794399198562275258782176148445492426280759019162381984635387316201076852032525423912749277281438725,
  -3711655904285194598381533024989054836049426274012755282916631071631849231350801754273139114380458897753349082156896303151927052901960506199757103818557477602303,
  -4732048107492768882045239943382459214860460066784031050633064385900326486486112522228716710757401504149900518162449968600283945734863258067862825245213197045992,
  6449747918448064961165352063911631989397510091341843741530848695752255492540170290835751253033179954490114269547149924182730563352823832570474183743035269211399,
  73425251775332728223530031120455897990293942960820805932812860921602138176730062306508015064399220465381146874631780103858097550655995577430307244059234746050268,
  329370824318599517699670281882873961512090556935369907924419017374506061875666693236153741691197877275857755873801362882988660558796986175175534334933644448703657,
  1103873277185029594257028653331772197239504365382033452953106853499782235400000548218306531083598140308649988933003635834424572413015394527631078241311061499418312,
  3000170722746577563470367452172758899226271164868995618156731899458909761646947938302047189930773760379427851667573838232166151913191562704454494945074162312236055,
  6401500495644453887963114034057736397545575436837383563071497483208286055392193020086744672315474443604196546637458578604380102042875438616225489293643704376960347,
  8243685331848342072893560879443879899292678395689773747079134250016676459776076796920257370710569729263067171042005053223227463585101357637307712505175281406932784,
  -10698358516814408180349801659043782461700662935981349340140620865220465583644337463138968609261641800710549085268652145214612585003353816232902467170152075115331747,
  -125118344478156164861889760650418009684192093260930050065216963399062695875590861269236356897603631674819312795863848633235772577163954165049631384589718160021998489,
  -563740924504444960799882610205941371386439769304110485243654841031260296951354038652827165864297338307907596244455894669670689218937127072563247247703216651509722265,
  -1894064346002460022310329664072557430141070082326003722946206510459875043635928585012073839507729429629422110611742823818189644089092195638501573245735784201761707638,
  -5159624029794386978674150062739913713978914907859320881122820655320780244164786116430543249174736462223311538443388595423263559698389731143659655804246178862043006707,
  -11045366316989689695421131222847530395763727443940206856958960603265554548205501881721322941055803804853723477040471659219756768913518484091289970715334799383195656777,
  -14364541297993281953362627517585294016607234034981065372330005933742336208423585564393594113379974114750381951671515308565333497514851215057436135118201180660961170518,
  17732122387145259764789768866741525398954989208234487602537328237105497379607580093100898102760084165170973235747695062992856678788514287985921877956243992177324107548,
  213287558412074986307980757508623347097038006052992939014406464915476004535103055510989710671116039182228395847057750025564697826554387913138218561745194909895687299756,
  965297843103051258216771858957551053205852625813904157796071494255484329868260365676937648233195391654600336482252763426273101293257682349743214801792694913829215749364,
  3251323213189607924641943760096929674087520968414846672479576246932823040163679440005813639209773476054191306381332387695349722074483813779282329476381917902766134739018,
  8877237446205659799613694069271904778632339323135637554084632266440291938769805052436203717658432476057401499735540155135904209090921904132620030229381154688597525290750,
  19065835629266027001270593631078494073772380664163579726186646160190184681084391060996618021362414371054586508097855170003355610913398777471684330938638820445537815961394,
  25035499512451150366508430215408682065552575858531028717471820978767876793350673797508279414953011426483391587910303696425614739309322385658671710879803332019813840319744,
  -29364819703741490313070990708007020480808905142111915348245187542785585216428029456481609212659595763212691395302217380518116642412695008816555520105052102349032664272177,
  -363723719260874347339358947766202873511709004777851925370970422063123617346705082546048747076974248513330753732182817999180569222289651545476331858928130747787909459070092,
  -1653573409916842493889782928401737753347005674743972887021917624067609321015067477752692710285387730099185623331464241451276411070246445052493243216804118570067516375410927,
  -5583527037615133213567842213552815506214190716803009635202795169725862929577022960431458715036193359992043729436847088064142384995608410758005851846617241347958318969135778,
  -15279831405709446290704447123402677261953780169289751513710781381130199960237065213281974240776046733083031545745195031811561574731978792935039050441934619781221087366304975,
  -32923228183071303038384433903047036280639929825305792381300420298224521424220455526489216303427575227406894790178419932542521542691666694489912986620253738100132227067132593,
  -43642654105443925006240455630952927235272365809831187310095635127601207360723213037950892307508610173007710450809207782250838816122718323931376823457488231596443444811768918,
  48581033069415193136375193975166510937815385522736685312290250637128439051820511992679554894055844152204164370878025066510210283937311810910845921281962573220601723762989453,
  620486310536993639523371872236484311670632539788405260149304650515454785542783837253670534048884855618611143137677598846960924783877712596598779986022632418306881621275771959,
  2833735905098375219965778174066032815118975761765333545063367146876947027107197378698607427387052592707500139152284673209532737830086378351323657778143835682586053188066687875,
  9592540879518027823133943658381051713673561692323439829168496919672435670495022912521781225433589793023824557630112367140210844753826288182593052359979351837914494861204499378,
  26310785951206137282738930130147662932290270689414495886193962647404315809111735266245209895543879994420453137501580324337176818214338364708387603336221153215326378076530560895,
  56873979352168001845415465100084037129379191209448532358381606459779692077884560227174818861574973191810928513500118660779966602866221991973101538246550394986567653563112631058,
  76094432503350418015959087693603854199730177124965559500740317483626480739786799407008703040806047274957085567753492487569587327260826445319291122123584473768136181654132390932,
  -80283044089446879448086415853327993037403507648640806282021173454125788719905786703347261796763431167540736329292559295173071931582715519115407379083486426536607042899606908973,
  -1058864760674389348907930481603694066263358120615138491818492939463024066078076707054951931469717190599989937391934996611157106061745563705181684334855797495391657765721939162693,
  -4858058185830210722834202383373644784210342588964364683550635178944323748923398414782298286271526327933151080655929411910164538249041865341298328924475300904810869113175805737193,
  -16486522520746009843282750993917360205294901264022511512659344045350290082015836435772077370642055907737510956304623046679810816600362452044669330536272470962491853906907704727913,
  -45322881363304991274483964304242410668153687689734035876497893330242974093145284576928431181660374134583257765999302475838958232322949042689563001494953575693347431023242588206714,
  -98284164134455665823177320380224899785671702937586748851115405125217725948614795896530847611849763139030808889154406642575217810760196968369801557145120011416583685425084527979366,
  -132702180513373025916727539632023718490672503030257793016804691068613302393998682354148683198918972691891106907937827979149957094608059593954796999729147715994944899038130397375387,
  132506678822640627896579989063521455858522512434385884459155525559653785756650068389652543048816915822367068137378498464805445207580719933220570385967744202032086260742858149044012,
  1807548771252109708985882525452440267821619467640169544145697703211540359858334829347274101063540319680534532976929562058864173645194282923139047854594411578482664045412545367403397,
  8331582480996796499025370358077722605035531952019122762147994812811193260580379355199149073220251508483981840232721235665450937051062539898199445752809733558451142986858901591652275,
  28345814222045060369042405134855525004008443704587694989355797203982497830406527880701208171677165110505510255663381488181158951322797323441719014982490798345975780157738375691152888,
  78102300332033159631998864990526633895221937651421183582780365209521972889459897266954569588518890827396359034737350454081230343767313770445804413506401660142171157427250891179700929,
  169905166679666262191158406491829336312764070099885342121564216917956637075944650942877063306142687436602677605373567725398410587789819922394609747583354120808666903654145778509705172,
  231464002062733864192436634878478889585623900229327982546863874278465252081068709343193085679842182419263763146290589390531591063135435463623943064693735781628410460234994396946639389,
  -218394131483271002701276424915114991602916329817346779484450936388967354444703427373244006741243578097847482891666086472735824609198921900425354286839464929087503127962483077190203611,
  -3086559146253129702582984084872717679490125755474355413917003459684194212065202778245317488963776958979505091352916252057843386850052629824369607148360182733501172961263555815311943662,
  -14293810442897671568971204928548830694249952502803578606110212167036746312389804580247599821249876238157657229251368314171490409474828121478951994116986419067759123756924372554839439168,
  -48753710966616859347234670901386153014290429376040125608133409688728748281189909868147308634415255214430252187245436279798071692252515582349828504290652080538641346427624901537440452501,
  -134637869286767541819489039541462538967312094588059370563316221236726923130427838531035942227854608761569716082167497506930309968503307149378140248986582768108437498806682042091058986603,
  -293817305909279512559711743483746032357198519487716927900149066368355541627982212547010214796562295053746056509159620854971170864550852356091817726437090823350494172182595750132486349619,
  -403799714375302830204720533638865722489083209209177334100767149130291805052914453375309251468783281910096466912176977350048373227814257364996129959312013802409056614838375621527707987623,
  359383191226349877773807899014458861875636943496093530312590819094669894909153057679820359157626770748666437643083984549502929692586878601319521332864122740414198429399964037414942672157,
  5272156725225358859586782604188788106816254231493665700146154763164913017567919793263923733963109186559819681773183036613971746428287759105856293316733647424967914327928034407475220834283,
  24531202216177509492058763104592022255525311795183728674898756001188108770565208803604016407154472430575309823141968613133249013625162567858831293066671050500746568473886518089865666387551,
  83884157063038053262926908776080430324082758793916706790488432958485548871783132886889561771826486014651587045851438856298503887059756240578182107981886690816723457970152704527255727681325,
  232178744839376729499105022409489942562096924895966007904306710526411662117721475421226954343962661745092911346310236134881355712348373892710474797924399385095555935943717138931240233716786,
  508265708779650292494830161878296589981668560622005399352479706957774130394331480649832074475028416168372914879303162462393631609268385900621381304716242594445527896720930542273508624537552,
  704567794191116062974861889023509869478686549898092929152474017472981101119475075281278285509310333154136728951556674590768705482430318120458431341767580959683096539438267533179308073912618,
  -590340849325225314492492065395754872287250826011072123691474390937201935537589183080607179602383545527634571585883745138965538334037757031844359315191322664719425790574019502453152673894630,
  -9007939897773943219039571240807326729861544225611956498663044428623437436288378727138933339711692787588525022072661445513214477561798667630116572713037306684592611133766569752354095143116294,
  -42114801439680226935609206087499871499595092554656054713126369395109591186289426042676625598453008065462111998916693281547867387921341063391877250918258536875895450377695534220286854015617498,
  -144377876408128783125496890804260166501239243959160373396872471021348309254930074997799523879698754058061420262944624601054841710710293127294083143318093299071405109738824721191579669378054104,
  -400520266645529376065014540402922340340732491045541828765454635581635940028862050151948049037945481473476617090329210165510603769852706689756851335091469518416583494198981352870815679789812529,
  -879512562727423651077865506341087498660861093635664840973161816733545741613736839496415211588177350955945080657816574106064050604531374453048443714323726925533376571362905735475886698600188706,
  -1229563691788468559992372805265546387279756841030303705710171949651412448205706835712429346850928869979635469588531385674292966640474234582117322497418844362451549698806946557132489572086582251,
  967785680104264791490262096420058328163771851097046330332242132818338519460873819601899977030560359705368618805631277696239735740555363464699083722779451230806150767095707182909486278313035056,
  15395034689970099570194518714616933832869559794699334567948767493052102921397786889172278228529528723634567270952951605147910926155214531671696705895591937667710678787207520647811177752089354627,
  72325401730873170684285845153515519385275146210460482273261550512566347342139052192030748323240864139044328498692458153196864338066850167634452174813781201003678027546708135498191573946629545426,
  248579293797737877059731512734209351263085419130995244297009262110744313985854064308359916401421009924776773951794200758863815120959040671054399853818519938775552724032122770425665354244640168970,
  691144041572072660466896468554345111826656911245349807814937471832101643955448769216652413027289004474808797071440305083739080422315473620008127544681442518380523445029912262121207579531785940439,
  1522391916460658866077820545239086294509664794004602300323967398455539385832788580452625572704215955118548546020856499449031147270109306511842875372592051081876282714265230328462153679202048816743,
  2146090933731905314580358684257102713338560702814862370294018071305593179649453690606082932719653561582479247570339775450108599883982141528526318993638725855168608088910567420593190328783171126848,
  -1582980699511250022114815507284345809761935254806703407882074521769430622818724529072135928760219063222086416293548417821277538952647772365219224142708700213817755920744028175441902433812208617984,
  -26317744760904318996008344255207509052541144294273073072442251574300218304990253145409031018768411438107056632152131279472394453193082695346671507376870012587082388514104931509643377085323428971846,
  -124246000049461081924736595605094818845800879465573759293810255455998015634513785710537178587394518076681149360998910181621567775836066136223094707480213369998073585963637820269709924121982231141734,
  -428122678022490472592243990776688890308151712302169055411120651951757786994002716915065045897312067785033935068253741949354625940874935428867241126270748699403223715754752708377115564707937841257225,
  -1193026610410044878104109094957759740074508299107830914202888563807584426587130322775565718700367802445041616774975374868585276736289883897468383120679654736030242277930233727685065509276369111105704,
  -2635965320564038469040306590164230450617660386002980658677267162013317591748109592070412475781938613043980895627584326191993131457365647454247692731943986665031149879862493949222007044722372278368367,
  -3746378024797276187564394264617906690706356138718821585437867758992115608558837040341723436691751298581176533598703245202458101259623469726356240184246425616384976027902950501162219794544818075526613,
  2582637534074934851713469158558035033177019694244433991721596379924455789501988625308390741553330546013407944668723675735468236128247196817250463723367060036435917062957786853149700267897728838444384,
  45001237765273770906693565362793219231635106434160218983148696234254592276177293657603529803702380374720065004973422600771062450052235772584124495446255047324056403898152517994435503563231401765588769,
  213503476718390630334067533221036705997536501946665233880373244014676736936736411093891278713264597291185165249365174604650658974493287292281111271431354864947074210433085264152440026804719566893748996,
  737574865116181847628532203490980192633990533379420528181038267503757471247686601219087742823948713653027967311920390169091545138218098130091403611781417950212990713933055524583537537056563771051137204,
  2059988815864217315531230794399782170143190301217116586573962981771625071162380232627369074890571552436993827621493612655092311372595005657287700166868555846531488995795133310017300975671131903157319419,
  4565386552710937542026242502890741307305180264775978515754278274849634173767073663961438812528856137986317057987244052989999175277420470409860956723217774095780691921356933801769134637154422487889333839,
  6540924898303441470982080314023924711063868301417243787098495808525362417787920287371627389292492503755073909890146731341869398213409480172447037306898842018189148649407296721523756479211996436850208653,
  -4201384258453944353032691725191042925156134851500226604625086913561222934331391012348645868339841050675578875197480433079337676874598397233437459104221670078816544392250648294467502225652649113338088331,
  -76966759708637365976055671812108972827219236927728821943377312107896460223157565400899869206442469143234739531174201669534827157060443694732464183727614450561788618932031420531733889823724812419708012845,
  -366989953687758357154255922270653530997729416129991580935213902801612172639036100271728980350048064988968950918262979637545728761252695498887085247754897705607866894805765924666405895948360115412565294502,
  -1271084412892423905183196748258117487725441584491448791430159831745139541710776586105160373397748920590638712477250763258474321310459826190167943382805139078101921537970300689359227566272489057453119542018,
  -3558022214411671920582364095132480249350481718640822754609522462520285235033361665399715403504257766403343764024049613360027755699244945690047656150644100071810886684784963678889142044121666238695780092394,
  -7909264770295376739310657905101198946968462070369935648021862391494293962385933208300913412374172902182346200099690046269556223863033160993845784752362081525119321933435904093192399122983977267836290389928,
  -11421645535049259239776224618045457347515374513612266059407582244360423167835660637181560457046371957424283027076560515627922966598190165717390742374071544219781056387768970667232722834193896386411777450581,
  6812162784548135890960982622959416016303445043348553844944475281552689021769997179656163175113557419079656155373591250503050779628019286580985232711583024651050038903889871400762454068427542725659070976126,
  131667998070006953103355467733590447908959232730323113946634112874796234151005585206810682109063166011529916581183008643998085288957116050993301313498007918678604185400110096515046219688497705534327199689574,
  630995112006120958761458994410267703097296517767257237055076031331829237872254106427143023127399671052493642862206083289019993680595122648140319807918626131604025106019112161656423572950720911947001951325160,
  2191134837192602087929609545497938536029318381691330905503368109872036551706526405268261241475190141751765588896484255620745238904227879527881411994430604149107460020357171573772385229950450996000727948273164,
  6147203705189978843484809609602366856894629800417593804325286489340278343936180424823261176976063303500857529526054818040807272377738264067860056953644497420649413593516815443336684041091595850389020286538470,
  13706028653336846692561069215965243507735292183077210245785714835296860635564753766146120964384427327323200922822466952498149542534907242220410144406908340998788945503727851531123303887883137549071389413170626,
  19947026717300309035535727580312247199452647610465556620399899980605615931926401206987956755817742624522381390028475471484402231081918705489205838335811611601014560633895816269154555990299117255871716908128484,
  -11003463663769340298630499211165639807547729569039335308315801985871252451684106816452880848818210254033780849943989264540752823335911082180337138621921709414467855180134709737678045440167542800136779278268012,
  -225294724907878194638844395984673147471258580450697997617660526134294539734981762677824567024763032797630648374502766478782714222918421531757302257619004070495123791074642814378246431818801422676826636622196336,
  -1085216768049188578523494464301417582498970216359406935142351006102972879525437357964250481242955819942022729691473212336584148274110605453478646498332517554414253049024312402894947959534036533014556754924807091,
  -3778213071821209128070176680604067717516108091612036569887082964429116522327420362429982992306094752787838896416215136134842792179135822297153701932428830279677641231943072520205456872710116031245329943533135694,
  -10623509321423522679353509426815227133674315471152526302330484212823678678392008506374480912824563907852797205037197423509109507742884276233346002559277517808377487082891050458799449180712313409001502446746677523,
  -23757491862361346970575330367254827693147449248186675574745216396013923686199186555557147909213367093258773717051002575624342589092032773749236761297369875529145535966103140909610797763912334776201898604608700327,
  -34840616291368470625676439227778619121313340682899088603505586172884872658825044222342688500702528245543843489208843927733037739488928111012882963379950510228216682136855674272192114624616287210457813628992179440,
  17695765554034089105201088213961836794587527827371328020047860532632866377004686368798621899587972744219599024254150763334028999079139746404057068649388654082687717519497937807341435676071622031826628261822864811,
  385577052989175812610758835455390495447360822652600139494064513358799653618756150624356812613359562853382650469519171768803196267940605800797636408366334250119305887527797835466970395780926713596196957399613105940,
  1866903759616393170233559767025044588497734370111995391417695642157234281553954096760097633207413874906797264080064449170367905809418029412531042522158795818411878167159925619432601344225605040512312769195835624004,
  6516626111848683251061607246182921740686671229567209909251080681235294487922300589088449058620140321189653591717542791264310382843984749613598701205880044241883706056062523503222335267540371232935226517923079711375,
  18364382477475356892567892375700900521277474363451031081927370647991320733140497334709251349116857885163687487861693229346832447079574471750322325877413297002939130084173772725619667087871445028476162100339269180680,
  41190744651604589860758517558552550931635457645721446460861080596926120926529484291362951656526709878647390778207301533311671106285915544600713639594982073504754930112154869256433426699855056429174403829227937733132,
  60862531504815108274779884187958314888466060839058261403319640861725918989820945780469053445848029296878180862269074125117458704597892915263712284175246986749062317114582146382668943085913902900741330712136814435511,
  -28313304946617761989204946152317987990580632994057151159932559530976533118316781897434822685130344534517686364825057635484116313730276590064839147324338117073585908208333238874618218392125628039976904649813370260942,
  -660018966723297671441298106939326049960663869346840128910203008527000059880479502647619796989459645981292463480286732468789773063051485054190370558442004745997329315734206736241250577581536937075960085390478928803873,
  -3212467235240654479169531028730749698660636807476366183403042632011790230603603342950964241234014951037240094690653565473371462784458355303271887187165213407441209435268224800464767510896430717981628023985294338234804,
  -11242806348562918280163323784607622971046974470271204483898107031900402237495828793510555822041095081350619000046735732360431729135210184535433589917111210034135968029427837816408622818186541499800195223336883661994778,
  -31754058509349778447967564449093099573452024302362302329818048938146765885268005709735750089117683206717790434631154886779045277843501849959076010484336286632707955012150864891461797457557200783090404161223060154260136,
  -71434112903313826236869759016694155230185122989642865948389550079205494863317116403924572609132596196808490231553991691357643146732338469154172154081694383941030035561191419594693423704683159692145272511188616065285149,
  -106333287514812784817629071177296964944331685562412909628189914457351089536833331794154803899583662829132785160676663611844014953921133600923245299243516120837596996540304456946514132659124173504156585973197433619522039]

def LL : List ℤ := restoreCoefficients predictorWeights predictorScale corrections []

set_option maxRecDepth 100000 in
theorem chk_len : LL.length = 527 := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_w : Nat.ble (wn LL * 8) (2 * 8 ^ LL.length) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_neg : decide (0 < LL.getD 526 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk : Nat.beq (run (8 ^ (527+1)) (527+1) (pe (8 ^ (527+1)) LL % (8 ^ (527+1)) ^ (527+1)).toNat (527+1) 0 0) 1 = true := by decide +kernel
end OMA354

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354124.main) := by
  intro h
  obtain ⟨A, hA, hc⟩ := OMA354.final 527 OMA354.LL (by rw [OMA354.chk_len]; norm_num)
    (Nat.le_of_ble_eq_true OMA354.chk_w) OMA354.chk
  have h1 := h A hA 75 (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := hc 526 (by norm_num)
  have h3 : (0 : ℤ) < OMA354.LL.getD 526 0 := of_decide_eq_true OMA354.chk_neg
  have h4 : ((-1 : ℚ)) ^ 75 = -1 := by norm_num
  have h5 : 7 * 75 + 1 = 526 := by norm_num
  rw [h5, h2, h4] at h1
  have h6 : (0 : ℚ) < ((OMA354.LL.getD 526 0 : ℤ) : ℚ) := by exact_mod_cast h3
  linarith
