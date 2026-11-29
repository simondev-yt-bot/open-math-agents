import OMAStatements.S_oeis_a167152
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

namespace OMA.A167152

open OMA.S_oeis_a167152

private theorem digitSum_step (m : ℕ) :
    digitSum m = m % 10 + digitSum (m / 10) := by
  by_cases hm : m = 0
  · simp [hm, digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm, List.sum_cons]

private theorem digitSum_append (q r : ℕ) (hr : r < 10) :
    digitSum (10*q+r) = digitSum q + r := by
  rw [digitSum_step, show (10*q+r)%10=r by omega, show (10*q+r)/10=q by omega]
  exact Nat.add_comm _ _

theorem digitSum_small {m : ℕ} (hm : m < 10) : digitSum m = m := by
  simpa [digitSum] using digitSum_append 0 m hm

private theorem digitSum_le (m : ℕ) : digitSum m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [digitSum_small hm]
    · have hq := ih (m/10) (by omega)
      have he := Nat.mod_add_div m 10
      rw [digitSum_step]
      omega

theorem digitSum_gap {m : ℕ} (hm : 10 ≤ m) : digitSum m + 9 ≤ m := by
  have hq := digitSum_le (m/10)
  have he := Nat.mod_add_div m 10
  rw [digitSum_step]
  omega

private def repunit : ℕ → ℕ
  | 0 => 0
  | i+1 => 10*repunit i+1

private theorem repunit_sum (i : ℕ) : digitSum (repunit i) = i := by
  induction i with
  | zero => exact digitSum_small (by decide)
  | succ i ih => rw [repunit,digitSum_append _ _ (by decide),ih]

private theorem repunit_ge (i : ℕ) : i ≤ repunit i := by
  induction i with
  | zero => decide
  | succ i ih => rw [repunit]; omega

private theorem digitSum_scale (m k : ℕ) : digitSum (10^k*m) = digitSum m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := digitSum_append (10^k*m) 0 (by decide)
    rw [Nat.add_zero, Nat.add_zero, ih] at h
    simpa only [pow_succ', Nat.mul_assoc] using h

private theorem exists_digitSum (n : ℕ) : ∃ m : ℕ, digitSum m = n :=
  ⟨repunit n, repunit_sum n⟩

/-- The smallest integer of a prescribed digit sum. -/
def digitMin (n : ℕ) : ℕ := Nat.find (exists_digitSum n)

theorem digitMin_spec (n : ℕ) : digitSum (digitMin n) = n :=
  Nat.find_spec (exists_digitSum n)

theorem digitMin_le {n m : ℕ} (h : digitSum m = n) : digitMin n ≤ m :=
  Nat.find_min' (exists_digitSum n) h

private theorem lower_digitSum (m : ℕ) (hm : 0 < m) :
    ∃ v : ℕ, v < m ∧ digitSum v + 1 = digitSum m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    let q := m/10
    let r := m%10
    have hr : r < 10 := Nat.mod_lt _ (by decide)
    have he : 10*q+r = m := by
      have h := Nat.mod_add_div m 10
      dsimp [q,r]
      omega
    by_cases hz : r=0
    · have hq : 0 < q := by omega
      obtain ⟨q',hq',hSum⟩ := ih q (by omega) hq
      refine ⟨10*q',by omega,?_⟩
      have he' : m = 10*q + 0 := by omega
      rw [show 10*q' = 10*q'+0 from (Nat.add_zero _).symm,he',
        digitSum_append _ _ (by decide),digitSum_append _ _ (by decide)]
      omega
    · refine ⟨10*q+(r-1),by omega,?_⟩
      rw [digitSum_append _ _ (by omega),← he,digitSum_append _ _ hr]
      omega

/-- A least decimal representative of a digit sum of at least ten ends in nine. -/
theorem digitMin_mod {n : ℕ} (hn : 10 ≤ n) : digitMin n % 10 = 9 := by
  let m := digitMin n
  have hs : digitSum m = n := digitMin_spec n
  have hm : 10 ≤ m := hn.trans (hs ▸ digitSum_le m)
  have hq : 0 < m/10 := by omega
  obtain ⟨v,hv,hd⟩ := lower_digitSum (m/10) hq
  change m%10 = 9
  by_contra hh
  have hr : m%10+1 < 10 := by have := Nat.mod_lt m (by decide : 0 < 10); omega
  have he : digitSum (10*v+(m%10+1)) = n := by
    rw [digitSum_append _ _ hr]
    rw [digitSum_step] at hs
    omega
  have hmin := digitMin_le he
  change m ≤ 10*v+(m%10+1) at hmin
  have hmod := Nat.mod_add_div m 10
  omega

/-- Prescribed digit sums can be realized above any fixed prefix bound. -/
theorem exists_tail (B : ℕ) :
    ∃ f : ℕ → ℕ, ∀ i, 1 ≤ i → B < f i ∧ i < f i ∧ digitSum (f i) = i := by
  let q := 10^(B+1)
  refine ⟨fun i => q*repunit i,fun i hi => ?_⟩
  have hq : B+1 < q := Nat.lt_pow_self (by decide : 1 < (10 : ℕ))
  have hge := repunit_ge i
  have hqpos : 1 < q := by omega
  have hqi : q ≤ q*repunit i := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (hi.trans hge)
  have hiq : i < q*i := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hqpos (show 0 < i from hi)
  exact ⟨(by omega : B < q).trans_le hqi,
    hiq.trans_le (Nat.mul_le_mul_left q hge),
    (digitSum_scale (repunit i) (B+1)).trans (repunit_sum i)⟩

end OMA.A167152

/-!
An unused value can be inserted after a valid prefix whenever it satisfies
the digit sum imposed at that index. Beyond the prefix, choose distinct large
values with prescribed digit sums. This extension makes the local comparisons
sufficient for lexicographic minimality.
-/

namespace OMA.A167152

open OMA.S_oeis_a167152

private def Past (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  ∃ i, 1 ≤ i ∧ i < n ∧ a i = v

private theorem past_mono {a : ℕ → ℕ} {i n v : ℕ} (h : i ≤ n) :
    Past a i v → Past a n v := by
  rintro ⟨j, hj, hji, hv⟩
  exact ⟨j, hj, hji.trans_le h, hv⟩

private theorem extension {a : ℕ → ℕ} (ha : Valid a) {n m : ℕ}
    (hn : 1 ≤ n) (hm : n ≤ m) (hfresh : ¬ Past a n m)
    (hsum : Past a n n ∨ m = n → digitSum m = n) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ i, 1 ≤ i → i < n → b i = a i) ∧ b n = m := by
  let B := (Finset.range n).sup a + m
  obtain ⟨f, hf⟩ := exists_tail B
  let b := fun i : ℕ => if i < n then a i else if i = n then m else f i
  have below {i : ℕ} (hi : i < n) : b i = a i := by simp [b, hi]
  have at_n : b n = m := by simp [b]
  have above {i : ℕ} (hi : n < i) : b i = f i := by
    simp [b, show ¬ i < n by omega, show i ≠ n by omega]
  have bound {i : ℕ} (hi : i ≤ n) : b i ≤ B := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · rw [below hlt]
      have hs : a i ≤ (Finset.range n).sup a :=
        Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
      dsimp [B]
      omega
    · rw [at_n]
      dsimp [B]
      omega
  have no_collision {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (he : b i = b j) : False := by
    by_cases hj : j < n
    · have hin := hij.trans hj
      rw [below hin, below hj] at he
      have h := ha.2.1 (show i ∈ {k : ℕ | 1 ≤ k} from hi)
        (show j ∈ {k : ℕ | 1 ≤ k} from (show 1 ≤ j by omega)) he
      omega
    by_cases hjn : j = n
    · subst j
      rw [below hij, at_n] at he
      exact hfresh ⟨i, hi, hij, he⟩
    have hnj : n < j := by omega
    rw [above hnj] at he
    by_cases hin : i ≤ n
    · have hlow := bound hin
      have hhigh := (hf j (by omega)).1
      omega
    · have hni : n < i := by omega
      rw [above hni] at he
      have hi' := (hf i hi).2.2
      have hj' := (hf j (by omega)).2.2
      have h := hi'.symm.trans ((congrArg digitSum he).trans hj')
      omega
  refine ⟨b, ⟨?_, ?_, ?_⟩, fun _ _ h => below h, at_n⟩
  · intro i hi
    by_cases hil : i < n
    · rw [below hil]
      exact ha.1 i hi
    by_cases hie : i = n
    · rw [hie, at_n]
      omega
    · rw [above (by omega)]
      have h := (hf i hi).2.1
      omega
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rcases lt_trichotomy i j with h | h | h
    · exact (no_collision hi h he).elim
    · exact h
    · exact (no_collision hj h he.symm).elim
  · intro i hi
    by_cases hin : i < n
    · rw [below hin]
      by_cases hv : a i < n
      · rw [below hv]
        exact ha.2.2 i hi
      by_cases he : a i = n
      · rw [he, at_n]
        exact (hsum (Or.inl ⟨i, hi, hin, he⟩)).symm
      · have hlarge : n < a i := by omega
        rw [above hlarge]
        exact (hf (a i) (ha.1 i hi)).2.2.symm
    by_cases hie : i = n
    · subst i
      rw [at_n]
      rcases lt_or_eq_of_le hm with hlt | heq
      · rw [above hlt]
        exact (hf m (by omega)).2.2.symm
      · have hb : b m = m := by simpa only [← heq] using at_n
        rw [hb]
        simpa only [heq] using (hsum (Or.inr heq.symm)).symm
    · have hni : n < i := by omega
      have hlarge := hni.trans (hf i hi).2.1
      rw [above hni, above hlarge]
      exact (hf (f i) (by omega)).2.2.symm

private theorem le_of_extension {a : ℕ → ℕ} (ha : IsLexEarliest a) {n m : ℕ}
    (hn : 1 ≤ n) (hm : n < m) (hf : ¬ Past a n m)
    (hs : Past a n n → digitSum m = n) : a n ≤ m := by
  obtain ⟨b, hb, hprefix, hval⟩ := extension ha.1 hn hm.le hf (by
    rintro (h | h)
    · exact hs h
    · omega)
  have h := ha.2 b hb n hn hprefix
  simpa only [hval] using h

private theorem digit_sum_at_hit {a : ℕ → ℕ} (ha : Valid a) {n : ℕ}
    (hn : Past a n n) : digitSum (a n) = n := by
  obtain ⟨j, hj, _, h⟩ := hn
  have hv := ha.2.2 j hj
  rw [h] at hv
  exact hv.symm

private theorem min_large {n : ℕ} (hn : 10 ≤ n) : n + 2 < digitMin n := by
  have he := digitMin_spec n
  have hl : digitSum (digitMin n) ≤ digitMin n := Nat.digit_sum_le _ _
  have hg := digitSum_gap (show 10 ≤ digitMin n by omega)
  omega

private structure Formula (a : ℕ → ℕ) (n : ℕ) : Prop where
  small : n < 10 → a n = n
  hit : 10 ≤ n → Past a n n → a n = digitMin n
  next : 10 ≤ n → ¬ Past a n n → ¬ Past a n (n + 1) → a n = n + 1
  skip : 10 ≤ n → ¬ Past a n n → Past a n (n + 1) → a n = n + 2

private theorem Formula.free_bounds {a : ℕ → ℕ} {n : ℕ} (h : Formula a n)
    (hn : 10 ≤ n) (hf : ¬ Past a n n) : n < a n ∧ a n ≤ n + 2 := by
  by_cases hn' : Past a n (n + 1)
  · rw [h.skip hn hf hn']
    omega
  · rw [h.next hn hf hn']
    omega

private theorem formula (a : ℕ → ℕ) (ha : IsLexEarliest a) (n : ℕ) :
    1 ≤ n → Formula a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hInj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j) : i = j :=
      ha.1.2.1 (show i ∈ {k : ℕ | 1 ≤ k} from hi)
        (show j ∈ {k : ℕ | 1 ≤ k} from hj) he
    have hsum : digitSum (a (a n)) = a n := (ha.1.2.2 n hn).symm
    by_cases hsmall : n < 10
    · refine ⟨fun _ => ?_, fun h => (by omega : False).elim,
        fun h => (by omega : False).elim, fun h => (by omega : False).elim⟩
      have h₁ : a n ≤ n := by
        have hf : ¬ Past a n n := by
          rintro ⟨i, hi, hin, hval⟩
          have he := (ih i hin hi).small (by omega)
          omega
        obtain ⟨b, hb, hprefix, hval⟩ :=
          extension ha.1 hn le_rfl hf (fun _ => digitSum_small hsmall)
        simpa only [hval] using ha.2 b hb n hn hprefix
      by_contra hne
      have hlt : a n < n := by omega
      have hp := ha.1.1 n hn
      have he := (ih (a n) hlt hp).small (by omega)
      have h := hInj hn hp he.symm
      omega
    · have hnLarge : 10 ≤ n := by omega
      have hhit (hp : Past a n n) : a n = digitMin n := by
        have hlarge := min_large hnLarge
        have hfresh : ¬ Past a n (digitMin n) := by
          rintro ⟨i, hi, hin, he⟩
          have h := ih i hin hi
          by_cases hsmall' : i < 10
          · rw [h.small hsmall'] at he
            omega
          have hiLarge : 10 ≤ i := by omega
          by_cases hp' : Past a i i
          · rw [h.hit hiLarge hp'] at he
            have hd := congrArg digitSum he
            rw [digitMin_spec, digitMin_spec] at hd
            omega
          · have hb := (h.free_bounds hiLarge hp').2
            omega
        have hup := le_of_extension ha hn (by omega) hfresh (fun _ => digitMin_spec n)
        have hlo := digitMin_le (digit_sum_at_hit ha.1 hp)
        exact le_antisymm hup hlo
      have habove (hf : ¬ Past a n n) : n < a n := by
        by_contra! hle
        rcases lt_or_eq_of_le hle with hlt | he
        · have hv := ha.1.1 n hn
          have h := ih (a n) hlt hv
          by_cases hvSmall : a n < 10
          · have heq := h.small hvSmall
            have hni := hInj hn hv heq.symm
            omega
          have hvLarge : 10 ≤ a n := by omega
          by_cases hvPast : Past a (a n) (a n)
          · obtain ⟨i, hi, hil, heq⟩ := hvPast
            have hni := hInj hi hn heq
            omega
          · have hb := h.free_bounds hvLarge hvPast
            have hg := digitSum_gap (show 10 ≤ a (a n) by omega)
            omega
        · have heq : digitSum n = n := by simpa only [he] using hsum
          have hg := digitSum_gap hnLarge
          omega
      have near_hit (hf : ¬ Past a n n) {v : ℕ} (hv : n + 1 ≤ v)
          (hp : Past a n v) : v % 10 = 9 := by
        obtain ⟨i, hi, hin, he⟩ := hp
        have h := ih i hin hi
        by_cases hiSmall : i < 10
        · rw [h.small hiSmall] at he
          omega
        have hiLarge : 10 ≤ i := by omega
        by_cases hiPast : Past a i i
        · rw [h.hit hiLarge hiPast] at he
          rw [← he]
          exact digitMin_mod hiLarge
        · by_cases hp' : Past a i (i + 1)
          · rw [h.skip hiLarge hiPast hp'] at he
            have heq : i + 1 = n := by omega
            have hp'' := past_mono (Nat.le_of_lt hin) hp'
            rw [heq] at hp''
            exact (hf hp'').elim
          · rw [h.next hiLarge hiPast hp'] at he
            omega
      refine ⟨fun h => (hsmall h).elim, fun _ => hhit, ?_, ?_⟩
      · intro _ hf hnext
        have hup := le_of_extension ha hn (by omega) hnext (fun h => (hf h).elim)
        have hlo := habove hf
        omega
      · intro _ hf hnext
        have hnine := near_hit hf (show n + 1 ≤ n + 1 by omega) hnext
        have hfresh : ¬ Past a n (n + 2) := by
          intro hp
          have hm := near_hit hf (show n + 1 ≤ n + 2 by omega) hp
          omega
        have hup := le_of_extension ha hn (by omega) hfresh (fun h => (hf h).elim)
        have hlo := habove hf
        have hne : a n ≠ n + 1 := by
          intro heq
          obtain ⟨i, hi, hin, he⟩ := hnext
          have hni := hInj hi hn (he.trans heq.symm)
          omega
        omega

end OMA.A167152

open OMA.S_oeis_a167152

theorem OMA.solution : type_of% @OMA.S_oeis_a167152.main := by
  intro a ha n hn hf
  have h := OMA.A167152.formula a ha n (by omega)
  have hfree : ¬ OMA.A167152.Past a n n := by
    rintro ⟨i, hi, hin, hv⟩
    exact hf i hi hin hv
  constructor
  · intro hnext
    exact h.next hn hfree (by
      rintro ⟨i, hi, hin, hv⟩
      exact hnext i hi hin hv)
  · exact h.skip hn hfree
