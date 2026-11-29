import OMAStatements.S_oeis_a242249
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

namespace A242249Inversion

open PowerSeries
open scoped PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- Only the first n + 1 summands of the outer series can affect the nth
coefficient after a substitution with zero constant term. -/
private lemma coeff_subst_mul_trunc (f w m : R⟦X⟧) (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (f.subst w * m) =
      ∑ i ∈ Finset.range (n + 1), coeff i f * coeff n (w ^ i * m) := by
  have hsubst := HasSubst.of_constantCoeff_zero' hw
  let tail := mk fun i => coeff (i + (n + 1)) f
  have hsplit : f.subst w =
      w ^ (n + 1) * tail.subst w + ((f.trunc (n + 1) : R⟦X⟧).subst w) := by
    calc
      f.subst w = (X ^ (n + 1) * tail + (f.trunc (n + 1) : R⟦X⟧)).subst w :=
        congrArg (fun g : R⟦X⟧ => g.subst w) (eq_X_pow_mul_shift_add_trunc (n + 1) f)
      _ = _ := by rw [subst_add hsubst, subst_mul hsubst, subst_pow hsubst, subst_X hsubst]
  have htail : coeff n (w ^ (n + 1) * tail.subst w * m) = 0 := by
    obtain ⟨q, hq⟩ := X_dvd_iff.2 hw
    simp only [hq, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (Nat.not_succ_le_self n)]
  rw [hsplit, add_mul, map_add, htail, zero_add, subst_coe hsubst, Polynomial.aeval_def,
    eval₂_trunc_eq_sum_range, Finset.sum_mul, map_sum]
  simp only [PowerSeries.algebraMap_eq, mul_assoc, coeff_C_mul]

private lemma inverse_subst_eq (A w v : R⟦X⟧) (hAs : HasSubst A) (hws : HasSubst w)
    (hwa : w.subst A = X) (hvw : v.subst w = X) : A.subst w = X := by
  have hAinv : A = v := by
    have hc := subst_comp_subst_apply hws hAs v
    rw [hvw, hwa, subst_X hAs, X_subst] at hc
    exact hc
  simpa only [hAinv] using hvw

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The diagonal Jacobian calculation for a substitution w with w * u = X. -/
private lemma jacobian_coeff (w u : R⟦X⟧) (hwu : w * u = X) (hw : constantCoeff w = 0)
    {i n : ℕ} (hin : i ≤ n) :
    coeff n (w ^ i * (u ^ (n + 1) * derivative R w)) = if i = n then 1 else 0 := by
  have hD : u * derivative R w = 1 - w * derivative R u := by
    have h := (derivative R).leibniz w u
    rw [hwu, derivative_X] at h
    simpa [smul_eq_mul, eq_sub_iff_add_eq, add_comm] using h.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hin
  have hf :
      w ^ i * (u ^ (j + i + 1) * derivative R w) =
        X ^ i * (u ^ j * (1 - w * derivative R u)) := by
    calc
      _ = (w * u) ^ i * (u ^ j * (u * derivative R w)) := by
        rw [mul_pow, pow_succ, pow_add]
        ring
      _ = _ := by rw [hwu, hD]
  rw [hf, coeff_X_pow_mul]
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff, hw]
  | succ j =>
    have hprod : u ^ (j + 1) * (1 - w * derivative R u) =
        u ^ (j + 1) - (u ^ j * derivative R u) * X := by
      rw [← hwu, pow_succ]
      ring
    rw [hprod, map_sub, coeff_succ_mul_X]
    have hderive := congrArg (coeff j) (derivative_pow u (j + 1))
    have hcast : (((j + 1 : ℕ) : R⟦X⟧)) = C ((j + 1 : ℕ) : R) :=
      (map_natCast C _).symm
    have hcoeff : coeff (j + 1) (u ^ (j + 1)) = coeff j (u ^ j * derivative R u) := by
      have hj : (j : R) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero j)
      apply mul_right_cancel₀ hj
      simpa only [coeff_derivative, Nat.add_sub_cancel, hcast, mul_assoc,
        coeff_C_mul, Nat.cast_add, Nat.cast_one, mul_comm ((j : R) + 1)] using hderive
    rw [hcoeff, sub_self, if_neg (by omega : i ≠ j + 1 + i)]

/-- The weighted change of variables for coefficient extraction, in a form
that avoids Laurent series and applies over any characteristic-zero domain. -/
private lemma coeff_change_variable (f w u : R⟦X⟧) (hwu : w * u = X)
    (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (f.subst w * (u ^ (n + 1) * derivative R w)) = coeff n f := by
  rw [coeff_subst_mul_trunc f w _ hw n]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), coeff i f * (if i = n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [jacobian_coeff w u hwu hw (Finset.mem_range_succ_iff.1 hi)]
    _ = _ := by simp [Finset.sum_ite_eq', mul_ite]

/-- Lagrange inversion with a unit series Φ and A = X Φ(A). -/
theorem lagrange_coeff (A φ : R⟦X⟧) (hA : A = X * φ.subst A)
    (hφ : IsUnit (constantCoeff φ)) (n : ℕ) :
    coeff (n + 1) A * (n + 1) = coeff n (φ ^ (n + 1)) := by
  have hA0 : constantCoeff A = 0 := by
    calc
      constantCoeff A = constantCoeff (X * φ.subst A) := congrArg constantCoeff hA
      _ = 0 := by simp
  have hAs := HasSubst.of_constantCoeff_zero' hA0
  obtain ⟨U, hU⟩ := isUnit_iff_constantCoeff.2 hφ
  let w : R⟦X⟧ := X * (↑(U⁻¹) : R⟦X⟧)
  have hwφ : w * φ = X := by rw [← hU]; simp [w, mul_assoc]
  have hw0 : constantCoeff w = 0 := by simp [w]
  have hws := HasSubst.of_constantCoeff_zero' hw0
  have hw1 : IsUnit (coeff 1 w) := by
    change IsUnit (coeff (0 + 1) (X * (↑(U⁻¹) : R⟦X⟧)))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    exact (U⁻¹).isUnit.map constantCoeff
  have hwa : w.subst A = X := by
    have hφA : φ.subst A ≠ 0 := by
      rw [← coe_substAlgHom hAs]
      exact ((isUnit_iff_constantCoeff.2 hφ).map (substAlgHom hAs)).ne_zero
    apply mul_right_cancel₀ hφA
    rw [← subst_mul hAs, hwφ, subst_X hAs, ← hA]
  have hAw : A.subst w = X :=
    inverse_subst_eq A w (w.substInvOfIsUnit hw1) hAs hws hwa
      (subst_substInvOfIsUnit_left w hw0 hw1)
  have hchain : (derivative R A).subst w * derivative R w = 1 := by
    rw [← derivative_subst hws, hAw, derivative_X]
  have h := coeff_change_variable (derivative R A) w φ hwφ hw0 n
  rw [coeff_derivative] at h
  rw [← h]
  congr 1
  calc
    (derivative R A).subst w * (φ ^ (n + 1) * derivative R w) =
        φ ^ (n + 1) * ((derivative R A).subst w * derivative R w) := mul_left_comm _ _ _
    _ = _ := by rw [hchain, mul_one]

end Domain

end A242249Inversion

namespace A242249

open PowerSeries
open scoped PowerSeries

/-- The exponential generating series coefficient of rooted labeled trees. -/
noncomputable def cayley : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℝ) ^ n / ((n + 1).factorial : ℝ)

@[simp] theorem cayley_zero : cayley 0 = 0 := rfl

@[simp] theorem cayley_one : cayley 1 = 1 := by norm_num [cayley]

theorem cayley_nonneg (n : ℕ) : 0 ≤ cayley n := by
  cases n with
  | zero => simp
  | succ n => unfold cayley; positivity

theorem cayley_pos {n : ℕ} (hn : 0 < n) : 0 < cayley n := by
  cases n with
  | zero => omega
  | succ n => unfold cayley; positivity

theorem cayley_mono : Monotone cayley := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have heq : cayley (n + 1 + 1) =
        ((n + 1 + 1 : ℕ) : ℝ) ^ n / ((n + 1).factorial : ℝ) := by
      change ((n + 1 + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1 + 1).factorial : ℝ) = _
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, pow_succ]
      field_simp
    change cayley (n + 1) ≤ cayley (n + 1 + 1)
    rw [heq]
    change ((n + 1 : ℕ) : ℝ) ^ n / ((n + 1).factorial : ℝ) ≤ _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ _) n)
      (by positivity)

private noncomputable def CayleySeries : PowerSeries ℝ := PowerSeries.mk cayley

private noncomputable def invTree : PowerSeries ℝ := X * PowerSeries.evalNegHom (PowerSeries.exp ℝ)

private theorem invTree_zero : constantCoeff invTree = 0 := by simp [invTree]

private theorem invTree_one : IsUnit (coeff 1 invTree) := by
  change IsUnit (coeff (0 + 1) (X * PowerSeries.evalNegHom (PowerSeries.exp ℝ)))
  rw [coeff_succ_X_mul]
  simp [PowerSeries.evalNegHom]

private theorem invTree_mul_exp : invTree * PowerSeries.exp ℝ = X := by
  unfold invTree
  rw [mul_assoc, mul_comm (PowerSeries.evalNegHom _), PowerSeries.exp_mul_exp_neg_eq_one, mul_one]

private theorem cayley_fixedpoint : CayleySeries = X * (PowerSeries.exp ℝ).subst CayleySeries := by
  let T := invTree.substInvOfIsUnit invTree_one
  have ht : invTree.subst T = X :=
    subst_substInvOfIsUnit_right invTree invTree_zero invTree_one
  have hs : HasSubst T := HasSubst.substInvOfIsUnit invTree invTree_one
  have heq : T = X * (PowerSeries.exp ℝ).subst T := by
    have hm := subst_mul hs invTree (PowerSeries.exp ℝ)
    rw [invTree_mul_exp, subst_X hs, ht] at hm
    exact hm
  have hident : T = CayleySeries := by
    ext n
    cases n with
    | zero =>
      simp [CayleySeries, coeff_mk, coeff_zero_eq_constantCoeff, T]
    | succ n =>
      have h := A242249Inversion.lagrange_coeff T (PowerSeries.exp ℝ) heq
        (by simp : IsUnit (constantCoeff (PowerSeries.exp ℝ))) n
      rw [PowerSeries.exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp] at h
      rw [CayleySeries, coeff_mk]
      change coeff (n + 1) T = ((n + 1 : ℕ) : ℝ) ^ n / ((n + 1).factorial : ℝ)
      apply (eq_div_iff (by positivity : ((n + 1).factorial : ℝ) ≠ 0)).2
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, h]
      simp [map_natCast, Nat.factorial_ne_zero]
  simpa only [hident] using heq

private theorem coeff_X_deriv (j : ℕ) :
    coeff j (X * derivative ℝ CayleySeries) = (j : ℝ) * cayley j := by
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ j =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp [CayleySeries, coeff_mk, Nat.cast_succ, mul_comm]

/-- Cayley's recurrence, obtained by differentiating the rooted-tree series. -/
theorem cayley_recurrence (n : ℕ) :
    (n : ℝ) * cayley (n + 1) =
      ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * cayley j * cayley (n + 1 - j) := by
  let T := CayleySeries
  have hT : T = X * (PowerSeries.exp ℝ).subst T := cayley_fixedpoint
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff]
    simp [T, CayleySeries])
  have hD : derivative ℝ T =
      (PowerSeries.exp ℝ).subst T +
        X * ((PowerSeries.exp ℝ).subst T * derivative ℝ T) := by
    conv_lhs => rw [hT]
    rw [(derivative ℝ).leibniz, derivative_X, derivative_subst hs, derivative_exp]
    simp [smul_eq_mul, add_comm]
  have hXD : X * derivative ℝ T = T + (X * derivative ℝ T) * T := by
    calc
      _ = X * ((PowerSeries.exp ℝ).subst T +
          X * ((PowerSeries.exp ℝ).subst T * derivative ℝ T)) :=
        congrArg (fun g : ℝ⟦X⟧ => X * g) hD
      _ = X * (PowerSeries.exp ℝ).subst T +
          (X * derivative ℝ T) * (X * (PowerSeries.exp ℝ).subst T) := by ring
      _ = _ := by rw [← hT]
  have hprod : coeff (n + 1) ((X * derivative ℝ T) * T) =
      ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * cayley j * cayley (n + 1 - j) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => coeff ij.1 (X * derivative ℝ T) * coeff ij.2 T) (n + 1)]
    simp only [T, coeff_X_deriv]
    simp only [CayleySeries, coeff_mk]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j hj hj'
      simp only [Finset.mem_Icc, Finset.mem_range] at hj hj'
      have hend : j = 0 ∨ j = n + 1 := by omega
      rcases hend with rfl | hs₂
      · simp
      · simp [hs₂]
  have h := congrArg (coeff (n + 1)) hXD
  rw [map_add, hprod, show T = CayleySeries from rfl, coeff_X_deriv,
    CayleySeries, coeff_mk] at h
  rw [Nat.cast_add, Nat.cast_one] at h
  linear_combination h

end A242249


namespace A242249

open Finset

/-- Cayley coefficients rescaled by one power per non-root vertex. -/
noncomputable def scaled (q : ℝ) (n : ℕ) : ℝ := q ^ (n - 1) * cayley n

theorem scaled_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ scaled q n :=
  mul_nonneg (pow_nonneg hq _) (cayley_nonneg n)

@[simp] theorem scaled_one (q : ℝ) : scaled q 1 = 1 := by simp [scaled]

private theorem scaled_recurrence (q : ℝ) (n : ℕ) (_hn : 1 ≤ n) :
    (n : ℝ) * scaled q (n + 1) =
      q * ∑ j ∈ Icc 1 n, (j : ℝ) * scaled q j * scaled q (n + 1 - j) := by
  calc
    _ = q ^ n * ((n : ℝ) * cayley (n + 1)) := by
      rw [scaled, Nat.add_sub_cancel]
      ring
    _ = _ := by
      rw [cayley_recurrence, mul_sum, mul_sum]
      apply sum_congr rfl
      intro j hj
      have hm := mem_Icc.1 hj
      have he : n = (j - 1) + (n + 1 - j - 1) + 1 := by omega
      rw [show q ^ n = q ^ (j - 1) * q ^ (n + 1 - j - 1) * q by
        conv_lhs => rw [he, pow_succ, pow_add]]
      unfold scaled
      ring

private lemma divisor_lower (k : ℕ) {A : ℕ → ℕ} {j : ℕ} (hj : 0 < j)
    (h : scaled k j ≤ (A j : ℝ)) :
    (j : ℝ) * scaled k j ≤ ∑ d ∈ j.divisors, (d : ℝ) * A d := by
  calc
    _ ≤ (j : ℝ) * A j := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      apply single_le_sum (f := fun d : ℕ => (d : ℝ) * (A d : ℝ)) _ (Nat.mem_divisors_self _ hj.ne')
      intro d hd
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma geometric_factor (K : ℝ) (hK : 2 ≤ K) (j : ℕ) :
    K * (∑ d ∈ range j, (K⁻¹) ^ d) ≤ K + 2 := by
  have hpos : 0 < K := by linarith
  have hinv : K⁻¹ < 1 := (inv_lt_one₀ hpos).2 (by linarith)
  apply le_of_mul_le_mul_right _ (sub_pos.2 hinv)
  rw [mul_assoc, geom_sum_mul_neg]
  have hp : 0 ≤ K⁻¹ ^ j := by positivity
  have hmul : K * K⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have hsmall : 2 * K⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hpos).2 (by simpa using hK)
  calc
    K * (1 - K⁻¹ ^ j) ≤ K := by nlinarith [mul_nonneg hpos.le hp]
    _ ≤ (K + 2) * (1 - K⁻¹) := by nlinarith

private lemma scaled_drop (K : ℝ) (hK : 2 ≤ K) {d j : ℕ} (hd : 1 ≤ d) (hdj : d ≤ j) :
    scaled (K + 2) d ≤ scaled (K + 2) j * (K⁻¹) ^ (j - d) := by
  have hp : 0 < K := by linarith
  have hq : 0 ≤ K + 2 := by linarith
  have hpow : (K + 2) ^ (d - 1) * K ^ (j - d) ≤ (K + 2) ^ (j - 1) := by
    rw [show (K + 2) ^ (j - 1) = (K + 2) ^ (d - 1) * (K + 2) ^ (j - d) by
      rw [← pow_add]; congr 1; omega]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith) _) (by positivity)
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < K ^ (j - d))).2
  unfold scaled
  calc
    _ = ((K + 2) ^ (d - 1) * K ^ (j - d)) * cayley d := by ring
    _ ≤ (K + 2) ^ (j - 1) * cayley d :=
      mul_le_mul_of_nonneg_right hpow (cayley_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (cayley_mono hdj) (by positivity)

private lemma divisor_upper (k : ℕ) (hk : 2 ≤ k) {A : ℕ → ℕ} {j : ℕ}
    (h : ∀ d ∈ j.divisors, (A d : ℝ) ≤ scaled ((k : ℝ) + 2) d) :
    (k : ℝ) * (∑ d ∈ j.divisors, (d : ℝ) * A d) ≤
      ((k : ℝ) + 2) * ((j : ℝ) * scaled ((k : ℝ) + 2) j) := by
  let K := (k : ℝ)
  have hK : 2 ≤ K := by
    dsimp [K]
    exact_mod_cast hk
  have hq : 0 ≤ K + 2 := by linarith
  have hK0 : 0 ≤ K := by positivity
  let J := (j : ℝ) * scaled (K + 2) j
  have hJ : 0 ≤ J := mul_nonneg (by positivity) (scaled_nonneg hq j)
  have hlocal : ∀ d ∈ j.divisors, (d : ℝ) * (A d : ℝ) ≤
      J * (K⁻¹) ^ (j - d) := by
    intro d hd
    have hdiv := (Nat.mem_divisors.1 hd)
    have hd0 := Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)
    have hdj := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1
    calc
      _ ≤ (d : ℝ) * scaled (K + 2) d := mul_le_mul_of_nonneg_left (h d hd) (by positivity)
      _ ≤ (j : ℝ) * scaled (K + 2) d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdj) (scaled_nonneg hq d)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (scaled_drop K hK hd0 hdj) (by positivity)
  have hreindex : (∑ d ∈ j.divisors, (K⁻¹) ^ (j - d)) ≤
      ∑ t ∈ range j, (K⁻¹) ^ t := by
    let e : ℕ → ℕ := fun d => j - d
    calc
      _ = ∑ t ∈ j.divisors.image e, (K⁻¹) ^ t := by
        symm
        apply sum_image
        intro a ha b hb he
        have hda := Nat.mem_divisors.1 ha
        have hdb := Nat.mem_divisors.1 hb
        have ha' := Nat.le_of_dvd (Nat.pos_of_ne_zero hda.2) hda.1
        have hb' := Nat.le_of_dvd (Nat.pos_of_ne_zero hdb.2) hdb.1
        change j - a = j - b at he
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg (inv_nonneg.2 hK0) _)
        intro t ht
        rcases mem_image.1 ht with ⟨d, hd, rfl⟩
        have hdiv := Nat.mem_divisors.1 hd
        have hd0 := Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)
        exact mem_range.2 (by change j - d < j; omega)
  calc
    _ ≤ K * (∑ d ∈ j.divisors, J * (K⁻¹) ^ (j - d)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hlocal) hK0
    _ = K * (∑ d ∈ j.divisors, (K⁻¹) ^ (j - d)) * J := by rw [← mul_sum]; ring
    _ ≤ K * (∑ t ∈ range j, (K⁻¹) ^ t) * J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreindex hK0) hJ
    _ ≤ _ := mul_le_mul_of_nonneg_right (geometric_factor K hK j) hJ

/-- Coefficient bounds for the recursively defined colored rooted tree counts. -/
theorem pointwise_bounds (A : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) (hone : A 1 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      n * A (n + 1) =
        ∑ j ∈ Icc 1 n, (∑ d ∈ j.divisors, d * k * A d) * A (n + 1 - j)) :
    ∀ n : ℕ, 1 ≤ n →
      scaled k n ≤ (A n : ℝ) ∧ (A n : ℝ) ≤ scaled ((k : ℝ) + 2) n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    by_cases h0 : n = 0
    · subst n
      simp [hone]
    have hn : 1 ≤ n := by omega
    have hnR : 0 < (n : ℝ) := by positivity
    have H (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :=
      ih d (by omega) hd
    have hcast := congrArg (fun s : ℕ => (s : ℝ)) (hrec n hn)
    push_cast at hcast
    have hr : (n : ℝ) * A (n + 1) =
        ∑ j ∈ Icc 1 n, ((k : ℝ) * ∑ d ∈ j.divisors, (d : ℝ) * A d) *
          A (n + 1 - j) := by
      rw [hcast]
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro d hd
      ring
    have hq : 0 ≤ (k : ℝ) + 2 := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ hnR
      rw [scaled_recurrence _ n hn, hr, mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_Icc.1 hj
      have hd := divisor_lower k (A := A) (by omega : 0 < j) (H j hj'.1 hj'.2).1
      have hl := (H (n + 1 - j) (by omega) (by omega)).1
      calc
        _ = ((k : ℝ) * ((j : ℝ) * scaled k j)) * scaled k (n + 1 - j) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hl
          (scaled_nonneg (by positivity) _) (by positivity)
    · apply le_of_mul_le_mul_left _ hnR
      rw [scaled_recurrence _ n hn, hr, mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_Icc.1 hj
      have hd : ∀ d ∈ j.divisors, (A d : ℝ) ≤ scaled ((k : ℝ) + 2) d := by
        intro d hd
        have hdiv := Nat.mem_divisors.1 hd
        have hd0 := Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)
        exact (H d hd0 ((Nat.le_of_dvd (by omega) hdiv.1).trans hj'.2)).2
      have hrow := divisor_upper k hk hd
      have hu := (H (n + 1 - j) (by omega) (by omega)).2
      calc
        _ ≤ (((k : ℝ) + 2) * ((j : ℝ) * scaled ((k : ℝ) + 2) j)) *
            scaled ((k : ℝ) + 2) (n + 1 - j) :=
          mul_le_mul hrow hu (by positivity) (by
            exact mul_nonneg hq (mul_nonneg (by positivity) (scaled_nonneg hq j)))
        _ = _ := by ring

end A242249


namespace A242249

open Filter
open scoped Topology

/-- The nth roots of the Cayley exponential coefficients approach e. -/
theorem cayley_root_tendsto :
    Tendsto (fun n : ℕ => cayley n ^ ((1 : ℝ) / n)) atTop (𝓝 (Real.exp 1)) := by
  have hs₁ : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hs₁.mul
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hl.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  let exponent := fun n : ℕ =>
    1 - Real.log (Stirling.stirlingSeq n) / n -
      (1 / 2 : ℝ) * (Real.log 2 / n) - (3 / 2 : ℝ) * (Real.log n / n)
  have he : Tendsto exponent atTop (𝓝 1) := by
    simpa only [exponent, mul_zero, sub_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).sub (hconst.const_mul (1 / 2 : ℝ))).sub
        (hlog.const_mul (3 / 2 : ℝ))
  have he' := (Real.continuous_exp.continuousAt (x := 1)).tendsto.comp he
  refine he'.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hc : cayley n = (n : ℝ) ^ (n - 1) / (n.factorial : ℝ) := by
    cases n with
    | zero => omega
    | succ n => simp [cayley]
  have hS := Stirling.log_stirlingSeq_formula n
  rw [Real.log_mul two_ne_zero hnR.ne', Real.log_div hnR.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hS
  have hx : Real.log (n.factorial : ℝ) = Real.log (Stirling.stirlingSeq n) +
      (1 / 2 : ℝ) * (Real.log 2 + Real.log n) + (n : ℝ) * (Real.log n - 1) := by
    linarith only [hS]
  change Real.exp (exponent n) = _
  rw [Real.rpow_def_of_pos (cayley_pos (by omega : 0 < n)), hc,
    Real.log_div (pow_ne_zero _ hnR.ne') hfac.ne', Real.log_pow, hx, Nat.cast_sub hn, Nat.cast_one]
  congr 1
  dsimp [exponent]
  field_simp [hnR.ne']
  ring

theorem scaled_root_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => scaled q n ^ ((1 : ℝ) / n)) atTop (𝓝 (q * Real.exp 1)) := by
  have he : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * ((1 : ℝ) / n)) atTop (𝓝 1) := by
    have hl := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hnR]
  have hqpow := ((Real.continuousAt_const_rpow (a := q) (b := 1) hq.ne').tendsto.comp he)
  rw [Real.rpow_one] at hqpow
  refine (hqpow.mul cayley_root_tendsto).congr ?_
  intro n
  simp only [Function.comp_apply, scaled, Real.mul_rpow (pow_nonneg hq.le _) (cayley_nonneg _),
    Real.rpow_natCast_mul hq.le]

/-- Pass from the coefficient bounds to explicit bounds for the limsup growth rate. -/
theorem limsup_bounds (A : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hcoeff : ∀ n : ℕ, 1 ≤ n →
      scaled k n ≤ (A n : ℝ) ∧ (A n : ℝ) ≤ scaled ((k : ℝ) + 2) n) :
    (k : ℝ) * Real.exp 1 ≤
      limsup (fun n : ℕ => ((A n : ℝ)) ^ ((1 : ℝ) / n)) atTop ∧
    limsup (fun n : ℕ => ((A n : ℝ)) ^ ((1 : ℝ) / n)) atTop ≤
      ((k : ℝ) + 2) * Real.exp 1 := by
  let rate := fun n : ℕ => (A n : ℝ) ^ ((1 : ℝ) / n)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hqpos : 0 < (k : ℝ) + 2 := by positivity
  have hslow := scaled_root_tendsto hkpos
  have hsupp := scaled_root_tendsto hqpos
  have hl : (fun n : ℕ => scaled k n ^ ((1 : ℝ) / n)) ≤ᶠ[atTop] rate := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Real.rpow_le_rpow (scaled_nonneg hkpos.le n) (hcoeff n hn).1 (by positivity)
  have hu : rate ≤ᶠ[atTop] (fun n : ℕ => scaled ((k : ℝ) + 2) n ^ ((1 : ℝ) / n)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Real.rpow_le_rpow (by positivity) (hcoeff n hn).2 (by positivity)
  have hB : atTop.IsBoundedUnder (· ≤ ·) rate := hsupp.isBoundedUnder_le.mono_le hu
  have hC : atTop.IsCoboundedUnder (· ≤ ·) rate :=
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall
      (fun n : ℕ => Real.rpow_nonneg (by positivity : 0 ≤ (A n : ℝ)) _))).isCobounded_flip
  constructor
  · have h := limsup_le_limsup hl hslow.isCoboundedUnder_le hB
    rwa [hslow.limsup_eq] at h
  · have h := limsup_le_limsup hu hC hsupp.isBoundedUnder_le
    rwa [hsupp.limsup_eq] at h

/-- A family of growth rates bounded between ke and (k+2)e is asymptotic to ke. -/
theorem growth_equiv (g : ℕ → ℝ)
    (h : ∀ k : ℕ, 2 ≤ k → (k : ℝ) * Real.exp 1 ≤ g k ∧
      g k ≤ ((k : ℝ) + 2) * Real.exp 1) :
    Asymptotics.IsEquivalent atTop g (fun k : ℕ => (k : ℝ) * Real.exp 1) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlimit : Tendsto (fun k : ℕ => 1 + (2 : ℝ) / k) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  refine tendsto_const_nhds.squeeze' hlimit ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (le_div_iff₀ (mul_pos hkpos (Real.exp_pos _))).2 (by simpa using (h k hk).1)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hd : 0 < (k : ℝ) * Real.exp 1 := mul_pos hkpos (Real.exp_pos _)
    change g k / ((k : ℝ) * Real.exp 1) ≤ _
    calc
      _ ≤ (((k : ℝ) + 2) * Real.exp 1) / ((k : ℝ) * Real.exp 1) :=
        div_le_div_of_nonneg_right (h k hk).2 hd.le
      _ = _ := by field_simp [hkpos.ne', (Real.exp_pos 1).ne']

end A242249

open OMA.S_oeis_a242249 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242249.main := by
  intro A hA
  apply A242249.growth_equiv
  intro k hk
  exact A242249.limsup_bounds (A · k) k hk
    (A242249.pointwise_bounds (A · k) k hk (hA k).2.1 (hA k).2.2)
