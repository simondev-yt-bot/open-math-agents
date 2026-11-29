import OMAStatements.S_oeis_a265740
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Card

/-!
# A265740

A short interval of ratios forces every decimal digit. An appropriate decimal scale turns
this interval into more eligible denominators than there are previously used values, giving a
uniform linear bound on the sequence. For a fixed target denominator, quotients omitting any
digit are sparse in this linear range. If the target were missing, the remaining predecessor
indices would have distinct successors smaller than the target, which is impossible.
-/

namespace OMA.A265740

open OMA.S_oeis_a265740

private def decimalBlock : ℕ := 100123456789

def linearConstant : ℕ := 40 * decimalBlock

theorem linearConstant_pos : 0 < linearConstant := by decide

private theorem decimalBlock_digit : ∀ d : Fin 10,
    (decimalBlock / 10^(9-d.val)) % 10 = d.val := by decide +kernel

private theorem full_digits {x m k : ℕ}
    (h : 10^(k+10)*x/m = decimalBlock) (d : Fin 10) :
    d.val ∈ digitSet x m := by
  right
  right
  refine ⟨k+1+d.val, by omega, ?_⟩
  have he : k+10 = (9-d.val)+(k+1+d.val) := by have := d.isLt; omega
  have hcut :
      (10^(k+10)*x/m) / 10^(9-d.val) = 10^(k+1+d.val)*x/m := by
    calc
      _ = (10^(k+10)*x) / (m*10^(9-d.val)) := Nat.div_div_eq_div_mul _ _ _
      _ = (10^(9-d.val)*(10^(k+1+d.val)*x)) / (10^(9-d.val)*m) := by
        rw [he, pow_add, mul_assoc, mul_comm m]
      _ = _ := Nat.mul_div_mul_left _ _ (by positivity)
  rw [← hcut, h]
  exact decimalBlock_digit d

private theorem ok_of_full_digits {x m : ℕ} (h : ∀ d : Fin 10, d.val ∈ digitSet x m) :
    Ok x m := by
  intro d hd
  have hlt : d < 10 := hd.elim (Nat.digits_lt_base (by decide)) (Nat.digits_lt_base (by decide))
  exact h ⟨d,hlt⟩

/-- A whole interval of eligible successors exists at a suitable decimal scale. -/
private theorem bounded_fresh {n x : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hcap : x ≤ linearConstant*n) (used : List ℕ) (hlen : used.length = n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ used ∧ Ok x m ∧ m ≤ linearConstant*n := by
  let threshold := (decimalBlock+1)*(2*decimalBlock*n)
  let scale (k : ℕ) := 10^(k+10)*x
  have hfinite : ∃ k : ℕ, threshold ≤ scale k := by
    refine ⟨threshold, ?_⟩
    unfold scale
    have hpow : threshold+10 < (10:ℕ)^(threshold+10) :=
      Nat.lt_pow_self (by decide : 1 < (10:ℕ))
    have hmul := Nat.mul_le_mul_left ((10:ℕ)^(threshold+10)) (show 1 ≤ x from hx)
    omega
  let k := Nat.find hfinite
  have hk : threshold ≤ scale k := Nat.find_spec hfinite
  let L := scale k/(decimalBlock+1)
  have hL : 2*decimalBlock*n ≤ L := by
    refine (Nat.le_div_iff_mul_le (by positivity : 0 < decimalBlock+1)).mpr ?_
    simpa [threshold, mul_comm] using hk
  let pool : Finset ℕ := Finset.Icc (L+1) (L+n+1)
  have hvalid {m : ℕ} (hm : m ∈ pool) : 1 ≤ m ∧ Ok x m ∧ m ≤ linearConstant*n := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    have hmpos : 0 < m := by omega
    have hlow : decimalBlock*m ≤ scale k := by
      have hmn : m ≤ L+2*n := by omega
      calc
        _ ≤ decimalBlock*(L+2*n) := Nat.mul_le_mul_left _ hmn
        _ = decimalBlock*L + 2*decimalBlock*n := by ring
        _ ≤ (decimalBlock+1)*L := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ _ := Nat.mul_div_le _ _
    have hhigh : scale k < (decimalBlock+1)*m := by
      have h' := (Nat.div_lt_iff_lt_mul (by positivity : 0 < decimalBlock+1)).mp
        (show scale k/(decimalBlock+1) < m from hlo)
      simpa only [Nat.mul_comm m] using h'
    have hquot : scale k/m = decimalBlock := by
      have lower := (Nat.le_div_iff_mul_le hmpos).mpr hlow
      have upper := (Nat.div_lt_iff_lt_mul hmpos).mpr hhigh
      omega
    refine ⟨hmpos, ok_of_full_digits (full_digits hquot), ?_⟩
    cases hks : k with
    | zero =>
      have hcoeff : (10:ℕ)^10 ≤ decimalBlock := by decide
      have hle : (10:ℕ)^10*m ≤ (10:ℕ)^10*x := by
        refine (Nat.mul_le_mul_right m hcoeff).trans ?_
        simpa [scale,hks] using hlow
      exact (Nat.le_of_mul_le_mul_left hle (by positivity)).trans hcap
    | succ j =>
      have hjk : j < Nat.find hfinite := by change j < k; omega
      have hj : scale j < threshold := Nat.lt_of_not_ge (Nat.find_min hfinite hjk)
      have hscale : scale k = 10 * scale j := by
        rw [hks]
        change 10^(j+1+10)*x = 10*(10^(j+10)*x)
        rw [show j+1+10=j+10+1 by omega, pow_succ', mul_assoc]
      have hconstant : 10*(decimalBlock+1)*(2*decimalBlock) ≤ decimalBlock*linearConstant := by decide
      have hmle : decimalBlock*m ≤ decimalBlock*(linearConstant*n) := by
        calc
          _ ≤ scale k := hlow
          _ = 10*scale j := hscale
          _ ≤ 10*threshold := Nat.mul_le_mul_left _ hj.le
          _ = (10*(decimalBlock+1)*(2*decimalBlock))*n := by simp [threshold, mul_assoc]
          _ ≤ (decimalBlock*linearConstant)*n := Nat.mul_le_mul_right _ hconstant
          _ = _ := by rw [mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmle (by decide)
  by_contra hnone
  have hsub : pool ⊆ used.toFinset := by
    intro m hm
    apply List.mem_toFinset.mpr
    by_contra hused
    obtain ⟨hp,ho,hb⟩ := hvalid hm
    exact hnone ⟨m,hp,hused,ho,hb⟩
  have hp : pool.card = n+1 := by
    change (Finset.Icc (L+1) (L+n+1)).card = n+1
    rw [Nat.card_Icc]
    omega
  have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le (l := used))
  rw [hp, hlen] at hle
  omega

private theorem terms_length (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem head_bounds (k : ℕ) :
    1 ≤ (terms k).headD 0 ∧ (terms k).headD 0 ≤ linearConstant*(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨m,hm,hu,ho,hb⟩ := bounded_fresh ih.1 (by omega) ih.2 (terms k) (terms_length k)
    have hset : {v : ℕ | 1 ≤ v ∧ v ∉ terms k ∧ Ok ((terms k).headD 0) v}.Nonempty :=
      ⟨m,hm,hu,ho⟩
    have hleast := isLeast_csInf hset
    refine ⟨hleast.1.1, (hleast.2 ⟨hm,hu,ho⟩).trans (hb.trans ?_)⟩
    exact Nat.mul_le_mul_left _ (by omega)

theorem least_next (k : ℕ) :
    IsLeast {v : ℕ | 1 ≤ v ∧ v ∉ terms k ∧ Ok ((terms k).headD 0) v}
      (next (terms k)) := by
  have hk := head_bounds k
  obtain ⟨m,hm,hu,ho,_⟩ := bounded_fresh hk.1 (by omega) hk.2 (terms k) (terms_length k)
  exact isLeast_csInf ⟨m,hm,hu,ho⟩

theorem term_bounds {j : ℕ} (hj : 1 ≤ j) : 1 ≤ a j ∧ a j ≤ linearConstant*j := by
  have h := head_bounds (j-1)
  simpa only [a, Nat.sub_add_cancel hj] using h

theorem a_next (k : ℕ) : a (k+2) = next (terms k) := by
  rw [a, show k+2-1=k+1 by omega, terms]
  rfl

theorem mem_terms_iff (k m : ℕ) :
    m ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+1 ∧ a j = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hv : m = 1 := by simpa [terms] using h
      exact ⟨1,le_rfl,by decide,hv.symm⟩
    · rintro ⟨j,hj,hjl,h⟩
      have hj₁ : j=1 := by omega
      subst j
      have hm : m=1 := h.symm
      simp [terms,hm]
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← a_next k]
    constructor
    · rintro (h | ⟨j,hj,hjl,h⟩)
      · exact ⟨k+2,by omega,by omega,h.symm⟩
      · exact ⟨j,hj,by omega,h⟩
    · rintro ⟨j,hj,hjl,h⟩
      by_cases e : j=k+2
      · exact Or.inl ((e ▸ h).symm)
      · exact Or.inr ⟨j,hj,by omega,h⟩

theorem term_distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro h
  obtain ⟨k,hk⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  subst j
  apply (least_next k).1.2.1
  exact (mem_terms_iff _ _).2 ⟨i,hi,by omega,h.trans (a_next k)⟩

end OMA.A265740

namespace OMA.A265740

open Finset

private theorem quotientRemainder_injective (b : ℕ) :
    Function.Injective (fun x : ℕ => (x / b, x % b)) := by
  intro x y h
  have hq : x / b = y / b := congrArg Prod.fst h
  have hr : x % b = y % b := congrArg Prod.snd h
  calc
    x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
    _ = y % b + b * (y / b) := by rw [hq, hr]
    _ = y := Nat.mod_add_div y b

private def missingBelow (d : Fin 10) (k : ℕ) : Finset ℕ :=
  (range (10 ^ k)).filter (fun x => d.val ∉ Nat.digits 10 x)

private theorem card_missingBelow (d : Fin 10) (k : ℕ) :
    (missingBelow d k).card + 1 ≤ 2 * 9 ^ k := by
  induction k with
  | zero =>
      have h := Finset.card_filter_le (s := range (10 ^ 0))
        (fun x => d.val ∉ Nat.digits 10 x)
      simpa [missingBelow] using (Nat.add_le_add_right h 1)
  | succ k ih =>
      have hd : d.val ∈ range 10 := mem_range.mpr d.isLt
      have hz : 0 ∈ missingBelow d (k + 1) := by
        exact mem_filter.mpr ⟨mem_range.mpr (by positivity), by simp⟩
      have hmap : Set.MapsTo (fun x : ℕ => (x / 10, x % 10))
          (↑((missingBelow d (k + 1)).erase 0))
          (↑(missingBelow d k ×ˢ ((range 10).erase d.val))) := by
        intro x hx
        have hx₀ : x ≠ 0 := (mem_erase.mp (mem_coe.mp hx)).1
        have hx₁ := (mem_erase.mp (mem_coe.mp hx)).2
        rw [missingBelow, mem_filter, mem_range,
          Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx₀,
          List.mem_cons, not_or] at hx₁
        apply mem_coe.mpr
        rw [mem_product]
        refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hx₁.2.2⟩,
          mem_erase.mpr ⟨Ne.symm hx₁.2.1, mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
          (by simpa only [pow_succ] using hx₁.1)
      have hc := card_le_card_of_injOn _ hmap (quotientRemainder_injective 10).injOn
      rw [card_product, card_erase_of_mem hd, card_range] at hc
      have he := card_erase_add_one hz
      calc
        (missingBelow d (k + 1)).card + 1 ≤ 9 * ((missingBelow d k).card + 1) := by
          omega
        _ ≤ 9 * (2 * 9 ^ k) := Nat.mul_le_mul_left 9 ih
        _ = 2 * 9 ^ (k + 1) := by rw [pow_succ]; ring

private theorem card_quotients_missing_digit (d : Fin 10) {m X k : ℕ}
    (hm : 0 < m) (hX : X < 10 ^ k) :
    ((range (X + 1)).filter (fun x => d.val ∉ Nat.digits 10 (x / m))).card ≤
      m * (2 * 9 ^ k) := by
  have hmap : Set.MapsTo (fun x : ℕ => (x / m, x % m))
      (↑((range (X + 1)).filter (fun x => d.val ∉ Nat.digits 10 (x / m))))
      (↑(missingBelow d k ×ˢ range m)) := by
    intro x hx
    have hx' := mem_filter.mp (mem_coe.mp hx)
    have hxlt : x ≤ X := by simpa only [mem_range, Nat.lt_succ_iff] using hx'.1
    apply mem_coe.mpr
    rw [mem_product]
    exact ⟨mem_filter.mpr ⟨mem_range.mpr
      (lt_of_le_of_lt ((Nat.div_le_self x m).trans hxlt) hX), hx'.2⟩,
      mem_range.mpr (Nat.mod_lt _ hm)⟩
  calc
    _ ≤ (missingBelow d k ×ˢ range m).card :=
      card_le_card_of_injOn _ hmap (quotientRemainder_injective m).injOn
    _ = m * (missingBelow d k).card := by rw [card_product, card_range, mul_comm]
    _ ≤ m * (2 * 9 ^ k) := Nat.mul_le_mul_left m
      (le_trans (Nat.le_succ _) (card_missingBelow d k))

private theorem card_quotients_missing_some_digit {m X k : ℕ} (hm : 0 < m)
    (hX : X < 10 ^ k) :
    ((range (X + 1)).filter (fun x => ∃ d : Fin 10, d.val ∉ Nat.digits 10 (x / m))).card ≤
      20 * m * 9 ^ k := by
  classical
  let A : Fin 10 → Finset ℕ :=
    fun d => (range (X + 1)).filter (fun x => d.val ∉ Nat.digits 10 (x / m))
  have he : (range (X + 1)).filter
      (fun x => ∃ d : Fin 10, d.val ∉ Nat.digits 10 (x / m)) = univ.biUnion A := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, A]
    tauto
  rw [he]
  calc
    _ ≤ ∑ d : Fin 10, (A d).card := card_biUnion_le
    _ ≤ ∑ _ : Fin 10, m * (2 * 9 ^ k) :=
      sum_le_sum (fun d _ => card_quotients_missing_digit d hm hX)
    _ = 20 * m * 9 ^ k := by simp; ring

private theorem decimal_power_gap (k : ℕ) : (9 + k) * 9 ^ k ≤ 9 * 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (9 + (k + 1)) * 9 ^ (k + 1) = (9 * (9 + (k + 1))) * 9 ^ k := by
          rw [pow_succ]
          ring
        _ ≤ (10 * (9 + k)) * 9 ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 10 * ((9 + k) * 9 ^ k) := by rw [mul_assoc]
        _ ≤ 10 * (9 * 10 ^ k) := Nat.mul_le_mul_left 10 ih
        _ = 9 * 10 ^ (k + 1) := by rw [pow_succ]; ring

/-- Quotients omitting any decimal digit occupy less than half of an eventually linear range. -/
theorem missingDigits_eventually_lt_half (m C : ℕ) (hm : 0 < m) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((range (C * n + 1)).filter (fun x => ∃ d : Fin 10, d.val ∉ Nat.digits 10 (x / m))).card
        < n / 2 := by
  classical
  let K := 6480 * m * C
  refine ⟨max 4 (10 ^ K), ?_⟩
  intro n hn
  have hn₄ : 4 ≤ n := (le_max_left _ _).trans hn
  have hCn : n ≤ C * n := by
    simpa only [one_mul] using (Nat.mul_le_mul_right n (by omega : 1 ≤ C))
  have hCn_pos : 0 < C * n := Nat.mul_pos hC (by omega)
  let k := Nat.log 10 (C * n)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide)
    ((le_max_right _ _).trans (hn.trans hCn))
  have hpow : 720 * m * C * 9 ^ k < 10 ^ k := by
    have hsmall : 9 * (720 * m * C) < 9 + k := by
      have hEq : 9 * (720 * m * C) = K := by dsimp [K]; ring
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 9 ^ k)
    rw [mul_assoc] at hmul
    exact Nat.lt_of_mul_lt_mul_left (hmul.trans_le (decimal_power_gap k))
  have hupper : 80 * m * C * 9 ^ (k + 1) < C * n := calc
    _ = 720 * m * C * 9 ^ k := by rw [pow_succ]; ring
    _ < 10 ^ k := hpow
    _ ≤ C * n := Nat.pow_log_le_self 10 hCn_pos.ne'
  have hcard := card_quotients_missing_some_digit hm (Nat.lt_pow_succ_log_self (by decide : 1 < 10)
    (C * n))
  have hcount : 4 * ((range (C * n + 1)).filter
      (fun x => ∃ d : Fin 10, d.val ∉ Nat.digits 10 (x / m))).card < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := C)
    calc
      _ ≤ C * (4 * (20 * m * 9 ^ (k + 1))) :=
        Nat.mul_le_mul_left C (Nat.mul_le_mul_left 4 hcard)
      _ = 80 * m * C * 9 ^ (k + 1) := by ring
      _ < C * n := hupper
  omega

end OMA.A265740

namespace OMA.A265740

open OMA.S_oeis_a265740

private def missesDigit (m x : ℕ) : Prop :=
  ∃ d : Fin 10, d.val ∉ Nat.digits 10 (x/m)

private theorem ok_when_no_missing {m x : ℕ} (h : ¬missesDigit m x) : Ok x m := by
  intro d hd
  have hlt : d < 10 := hd.elim (Nat.digits_lt_base (by decide)) (Nat.digits_lt_base (by decide))
  have hmem : d ∈ Nat.digits 10 (x/m) := by
    by_contra hneg
    exact h ⟨⟨d,hlt⟩,hneg⟩
  exact Or.inr (Or.inl hmem)

private theorem successor_lt_if_missed {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hmiss : ∀ j, 1 ≤ j → a j ≠ m) (ho : Ok (a i) m) :
    a (i+1) < m := by
  let k := i-1
  have hi' : i=k+1 := by dsimp [k]; omega
  have hnxt : a (i+1) = next (terms k) := by rw [hi']; exact a_next k
  have hhead : a i = (terms k).headD 0 := rfl
  have hused : m ∉ terms k := by
    intro h
    obtain ⟨j,hj,_,he⟩ := (mem_terms_iff _ _).1 h
    exact hmiss j hj he
  have hle := (least_next k).2 (show m ∈
      {v : ℕ | 1 ≤ v ∧ v ∉ terms k ∧ Ok ((terms k).headD 0) v} from
    ⟨hm,hused,hhead ▸ ho⟩)
  rw [← hnxt] at hle
  exact lt_of_le_of_ne hle (hmiss (i+1) (by omega))

/-- A sufficient uniform bound on the number of exceptions to a full quotient digit set. -/
abbrev SparseQuotients : Prop :=
  ∀ m C : ℕ, 0 < m → 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (C*n+1)).filter (fun x =>
      ∃ d : Fin 10, d.val ∉ Nat.digits 10 (x/m))).card < n/2

theorem solve_from_sparse (sparse : SparseQuotients) :
    type_of% @OMA.S_oeis_a265740.main := by
  classical
  refine ⟨fun i hi => (term_bounds hi).1, ?_, ?_⟩
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (term_distinct hi hlt he).elim
    · rfl
    · exact (term_distinct hj hgt he.symm).elim
  · intro m hm
    change 1 ≤ m at hm
    by_contra hnone
    have hmiss : ∀ j, 1 ≤ j → a j ≠ m := fun j hj he => hnone ⟨j,hj,he⟩
    obtain ⟨N,hN⟩ := sparse m linearConstant hm linearConstant_pos
    let n := max N (2*m+2)
    have hn := hN n (le_max_left _ _)
    have hlarge : 2*m+2 ≤ n := le_max_right _ _
    let I : Finset ℕ := Finset.Icc 1 n
    let B (i : ℕ) := missesDigit m (a i)
    have hinj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j) : i=j := by
      rcases lt_trichotomy i j with hl | e | hr
      · exact (term_distinct hi hl he).elim
      · exact e
      · exact (term_distinct hj hr he.symm).elim
    have hbad : (I.filter B).card < n/2 := by
      refine (Finset.card_le_card_of_injOn a (fun i hi => ?_) (fun i hi j hj he => ?_)).trans_lt hn
      · obtain ⟨hiI,hiB⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hiI
        have hv := (term_bounds hi1).2.trans (Nat.mul_le_mul_left linearConstant hin)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hiB⟩
      · exact hinj (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 he
    have hgood : (I.filter (fun i => ¬B i)).card ≤ m := by
      rw [← Finset.card_range m]
      refine Finset.card_le_card_of_injOn (fun i => a (i+1)) (fun i hi => ?_) (fun i _ j _ he => ?_)
      · obtain ⟨hiI,hiB⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_range.mpr
          (successor_lt_if_missed hm (Finset.mem_Icc.mp hiI).1 hmiss (ok_when_no_missing hiB))
      · have h := hinj (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1) he
        omega
    have hs := I.card_filter_add_card_filter_not B
    have hc : I.card = n := by change (Finset.Icc 1 n).card=n; simp [Nat.card_Icc]
    rw [hc] at hs
    omega

end OMA.A265740

theorem OMA.solution : type_of% @OMA.S_oeis_a265740.main :=
  OMA.A265740.solve_from_sparse OMA.A265740.missingDigits_eventually_lt_half
