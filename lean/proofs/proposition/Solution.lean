import Target
import Mathlib






private def TFormula (n k : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 n,
    if m ∣ k then ((-1 : ℚ) ^ (k / m - 1)) * (Nat.choose (n - m) (k / m - 1) : ℚ) else 0

private lemma monomial_pow_nat (j : ℤ) (r : ℕ) :
    (HahnSeries.single j (1 : ℚ) : LaurentSeries ℚ) ^ r = HahnSeries.single (r * j) 1 := by
  induction r with
  | zero => simp [HahnSeries.single_zero_one]
  | succ r ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
    congr 1
    push_cast
    ring

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℚ) (t : ℤ) :
    (∑ i ∈ s, f i).coeff t = ∑ i ∈ s, (f i).coeff t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma neg_one_pow_eq_smul (i : ℕ) :
    (-1 : LaurentSeries ℚ) ^ i = ((-1 : ℚ) ^ i) • (1 : LaurentSeries ℚ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, ih, smul_mul_assoc, one_mul, mul_neg, mul_one, neg_smul, smul_neg]

private lemma one_sub_monomial_pow_nat (j : ℤ) (r : ℕ) :
    ((1 : LaurentSeries ℚ) - HahnSeries.single j 1) ^ r =
      ∑ i ∈ Finset.range (r + 1),
        (((-1 : ℚ) ^ i) * (Nat.choose r i : ℚ)) •
          (HahnSeries.single ((i : ℤ) * j) (1 : ℚ) : LaurentSeries ℚ) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, neg_pow, monomial_pow_nat, neg_one_pow_eq_smul]
  have h2 : (Nat.choose r i : LaurentSeries ℚ) = (Nat.choose r i : ℚ) • (1 : LaurentSeries ℚ) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  rw [h2]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_comm]

private lemma single_mul_one_sub_pow_nat_coeff (j : ℤ) (r : ℕ) (t : ℤ) :
    ((HahnSeries.single j (1 : ℚ) : LaurentSeries ℚ) *
      (1 - HahnSeries.single j 1) ^ r).coeff t =
    ∑ i ∈ Finset.range (r + 1),
      if ((i : ℤ) + 1) * j = t then ((-1 : ℚ) ^ i) * (Nat.choose r i : ℚ) else 0 := by
  rw [one_sub_monomial_pow_nat, Finset.mul_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, HahnSeries.single_mul_single, one_mul,
    HahnSeries.coeff_smul, HahnSeries.coeff_single]
  have hidx : j + (i : ℤ) * j = ((i : ℤ) + 1) * j := by ring
  rw [hidx]
  by_cases h : ((i : ℤ) + 1) * j = t
  · simp [h, smul_eq_mul]
  · have h' : t ≠ ((i : ℤ) + 1) * j := Ne.symm h
    simp [h, h']

private lemma coeff_pos_j_eq_zero {n k : ℕ} {j : ℤ} (hj : 0 < j) :
    ((HahnSeries.single j (1 : ℚ) : LaurentSeries ℚ) *
      (1 - HahnSeries.single j 1) ^ ((n : ℤ) + j)).coeff (-(k : ℤ)) = 0 := by
  have hnj : 0 ≤ (n : ℤ) + j := by omega
  lift (n : ℤ) + j to ℕ using hnj with r hr
  rw [zpow_natCast, single_mul_one_sub_pow_nat_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right_iff]
  intro h
  have h1 : (0 : ℤ) < ((i : ℤ) + 1) * j := mul_pos (by positivity) hj
  omega

private lemma coeff_zero_j_eq_zero {n k : ℕ} (hn : 1 ≤ n) :
    ((HahnSeries.single (0 : ℤ) (1 : ℚ) : LaurentSeries ℚ) *
      (1 - HahnSeries.single 0 1) ^ ((n : ℤ) + 0)).coeff (-(k : ℤ)) = 0 := by
  have h0 : (HahnSeries.single (0 : ℤ) (1 : ℚ) : LaurentSeries ℚ) = 1 :=
    HahnSeries.single_zero_one
  rw [h0, add_zero, sub_self, one_mul, zpow_natCast, zero_pow (by omega : n ≠ 0)]
  simp

private lemma coeff_neg_mid_j {n k : ℕ} {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((HahnSeries.single (-(m : ℤ)) (1 : ℚ) : LaurentSeries ℚ) *
      (1 - HahnSeries.single (-(m : ℤ)) 1) ^ ((n : ℤ) + -(m : ℤ))).coeff (-(k : ℤ)) =
    if k ≠ 0 ∧ m ∣ k then ((-1 : ℚ) ^ (k / m - 1)) * (Nat.choose (n - m) (k / m - 1) : ℚ) else 0 := by
  have hr : (n : ℤ) + -(m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
  rw [hr, zpow_natCast, single_mul_one_sub_pow_nat_coeff]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.cast_zero, neg_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right_iff]
    intro h
    have : (0 : ℤ) < ((i : ℤ) + 1) * (m : ℤ) := mul_pos (by positivity) (by omega)
    linarith
  · by_cases hdiv : m ∣ k
    · simp only [hk0, ne_eq, not_false_eq_true, hdiv, and_self, ↓reduceIte]
      have hkm_pos : 1 ≤ k / m := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)
      by_cases hle : k / m - 1 ≤ n - m
      · rw [Finset.sum_eq_single (k / m - 1)]
        · rw [ite_eq_left_iff]
          intro hne
          exfalso
          apply hne
          have hmul : (k / m) * m = k := Nat.div_mul_cancel hdiv
          have h1 : ((k / m - 1 : ℕ) : ℤ) + 1 = (k / m : ℕ) := by omega
          rw [h1]
          have : ((k / m : ℕ) : ℤ) * -(m : ℤ) = -(((k / m) * m : ℕ) : ℤ) := by push_cast; ring
          rw [this, hmul]
        · intro i _ hi
          rw [ite_eq_right_iff]
          intro heq
          exfalso
          have h2 : (i + 1) * m = k := by
            have : (((i + 1) * m : ℕ) : ℤ) = (k : ℤ) := by push_cast; linarith
            exact_mod_cast this
          have h3 : i + 1 = k / m := by
            have := congrArg (· / m) h2
            simpa [Nat.mul_div_cancel _ (by omega : 0 < m)] using this
          omega
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.mpr (by omega))
      · have hch : Nat.choose (n - m) (k / m - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch, Nat.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ite_eq_right_iff]
        intro heq
        exfalso
        have h2 : (i + 1) * m = k := by
          have : (((i + 1) * m : ℕ) : ℤ) = (k : ℤ) := by push_cast; linarith
          exact_mod_cast this
        have h3 : i + 1 = k / m := by
          have := congrArg (· / m) h2
          simpa [Nat.mul_div_cancel _ (by omega : 0 < m)] using this
        omega
    · simp only [hk0, ne_eq, not_false_eq_true, hdiv, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right_iff]
      intro heq
      exfalso
      apply hdiv
      refine ⟨i + 1, ?_⟩
      have : (((i + 1) * m : ℕ) : ℤ) = (k : ℤ) := by push_cast; linarith
      have h2 : (i + 1) * m = k := by exact_mod_cast this
      linarith [mul_comm (i + 1) m]


private lemma one_sub_single_pos_zpow_neg {m s : ℕ} (hm : 1 ≤ m) :
    ∃ f : PowerSeries ℚ,
      PowerSeries.constantCoeff f = 1 ∧
      ((1 : LaurentSeries ℚ) - HahnSeries.single (m : ℤ) 1) ^ (-(s : ℤ)) =
        (f : LaurentSeries ℚ) := by
  let g : PowerSeries ℚ := 1 - PowerSeries.X ^ m
  have hm0 : m ≠ 0 := by omega
  have hg0 : PowerSeries.constantCoeff g = 1 := by
    simp [g, PowerSeries.constantCoeff_X, hm0]
  have hgu : IsUnit g := (PowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hg0]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hgu
  refine ⟨((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) ^ s, ?_, ?_⟩
  · rw [map_pow]
    have h1 : PowerSeries.constantCoeff ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        PowerSeries.constantCoeff g = 1 := by
      rw [← map_mul, ← hu, Units.inv_mul, map_one]
    rw [hg0, mul_one] at h1
    rw [h1, one_pow]
  · have hcoe_g : (g : LaurentSeries ℚ) = (1 : LaurentSeries ℚ) - HahnSeries.single (m : ℤ) 1 := by
      simp only [g, map_sub, map_one, map_pow, PowerSeries.coe_X]
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [← hcoe_g, zpow_neg, zpow_natCast, map_pow, ← inv_pow]
    congr 1
    rw [← hu]
    have hmul : ((((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) : LaurentSeries ℚ)) *
        (((u : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) : LaurentSeries ℚ) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    exact (eq_inv_of_mul_eq_one_left hmul).symm

private lemma powerSeries_coe_coeff_neg (f : PowerSeries ℚ) {z : ℤ} (hz : z < 0) :
    ((f : LaurentSeries ℚ)).coeff z = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = z at hn
  omega

private lemma coeff_neg_large_j {n k m : ℕ} (hm : n + 1 ≤ m) :
    ((HahnSeries.single (-(m : ℤ)) (1 : ℚ) : LaurentSeries ℚ) *
      (1 - HahnSeries.single (-(m : ℤ)) 1) ^ ((n : ℤ) + -(m : ℤ))).coeff (-(k : ℤ)) =
    if m = n + 1 ∧ k = 0 then -1 else 0 := by
  set s : ℕ := m - n with hs_def
  have hs1 : 1 ≤ s := by omega
  have hnj : (n : ℤ) + -(m : ℤ) = -(s : ℤ) := by omega
  rw [hnj]
  have hfac : (1 : LaurentSeries ℚ) - HahnSeries.single (-(m : ℤ)) 1 =
      -(HahnSeries.single (-(m : ℤ)) (1 : ℚ)) * (1 - HahnSeries.single (m : ℤ) 1) := by
    rw [neg_mul, mul_sub, mul_one, HahnSeries.single_mul_single, one_mul, neg_add_cancel,
      HahnSeries.single_zero_one]
    ring
  rw [hfac, mul_zpow]
  have hneg : (-(HahnSeries.single (-(m : ℤ)) (1 : ℚ) : LaurentSeries ℚ)) ^ (-(s : ℤ)) =
      ((-1 : ℚ) ^ s) • (HahnSeries.single ((s : ℤ) * (m : ℤ)) (1 : ℚ) : LaurentSeries ℚ) := by
    rw [zpow_neg, zpow_natCast, neg_pow, monomial_pow_nat]
    have hinv : (HahnSeries.single ((s : ℤ) * -(m : ℤ)) (1 : ℚ) : LaurentSeries ℚ)⁻¹ =
        HahnSeries.single ((s : ℤ) * (m : ℤ)) 1 := by
      apply inv_eq_of_mul_eq_one_right
      rw [HahnSeries.single_mul_single, one_mul]
      have : (s : ℤ) * -(m : ℤ) + (s : ℤ) * (m : ℤ) = 0 := by ring
      rw [this, HahnSeries.single_zero_one]
    rw [mul_inv, hinv]
    have h1 : ((-1 : LaurentSeries ℚ) ^ s)⁻¹ = (-1 : LaurentSeries ℚ) ^ s := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_pow]
      norm_num
    rw [h1, neg_one_pow_eq_smul, smul_mul_assoc, one_mul]
  rw [hneg]
  obtain ⟨f, hf0, hf_eq⟩ := one_sub_single_pos_zpow_neg (m := m) (s := s) (by omega)
  rw [hf_eq]
  rw [← mul_assoc, mul_smul_comm, HahnSeries.single_mul_single, one_mul]
  rw [smul_mul_assoc, HahnSeries.coeff_smul, HahnSeries.coeff_single_mul]
  have hexp : -(m : ℤ) + (s : ℤ) * (m : ℤ) = ((s - 1 : ℕ) : ℤ) * (m : ℤ) := by
    have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    rw [this]; ring
  rw [hexp, one_mul]
  split_ifs with hcase
  · obtain ⟨hm_eq, hk_eq⟩ := hcase
    have hs_eq : s = 1 := by omega
    rw [hs_eq, hk_eq]
    simp [PowerSeries.coeff_coe, hf0]
  · have hneg_idx : -(k : ℤ) - ((s - 1 : ℕ) : ℤ) * (m : ℤ) < 0 := by
      by_cases hk0 : k = 0
      · have hs2 : 2 ≤ s := by omega
        have hpos : (0 : ℤ) < ((s - 1 : ℕ) : ℤ) * (m : ℤ) := mul_pos (by omega) (by omega)
        omega
      · have hnn : (0 : ℤ) ≤ ((s - 1 : ℕ) : ℤ) * (m : ℤ) := by positivity
        omega
    rw [powerSeries_coe_coeff_neg f hneg_idx, smul_zero]

private lemma T_zero_eq_neg_one {n : ℕ} (hn : 1 ≤ n) : HannaA391810.T n 0 = -1 := by
  unfold HannaA391810.T
  dsimp only
  rw [finsum_eq_single (a := -(n + 1 : ℤ))]
  · have := coeff_neg_large_j (n := n) (k := 0) (m := n + 1) (le_refl _)
    simpa using this
  · intro j hj
    rcases lt_trichotomy j 0 with hlt | rfl | hgt
    · have hm_pos : 1 ≤ (-j).toNat := by omega
      have hj_eq : j = -((-j).toNat : ℤ) := by omega
      rw [hj_eq]
      by_cases hmn : (-j).toNat ≤ n
      · rw [coeff_neg_mid_j hm_pos hmn]
        simp
      · rw [coeff_neg_large_j (by omega)]
        rw [ite_eq_right_iff]
        intro ⟨h1, _⟩
        exfalso
        apply hj
        omega
    · exact coeff_zero_j_eq_zero hn
    · exact coeff_pos_j_eq_zero hgt

private lemma T_eq_TFormula {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    HannaA391810.T n k = TFormula n k := by
  unfold HannaA391810.T TFormula
  dsimp only
  have hsupp : Function.support (fun j : ℤ =>
      ((HahnSeries.single j (1 : ℚ) : LaurentSeries ℚ) *
        (1 - HahnSeries.single j 1) ^ ((n : ℤ) + j)).coeff (-(k : ℤ))) ⊆
      (Finset.Icc (-(n : ℤ)) (-1) : Set ℤ) := by
    intro j hj
    rw [Function.mem_support] at hj
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hnot
    apply hj
    rcases lt_trichotomy j 0 with hlt | rfl | hgt
    · have hlt2 : j ≤ -(n + 1 : ℤ) := by omega
      have hj_eq : j = -((-j).toNat : ℤ) := by omega
      rw [hj_eq, coeff_neg_large_j (by omega)]
      rw [ite_eq_right_iff]
      intro ⟨_, h0⟩
      omega
    · exact coeff_zero_j_eq_zero hn
    · exact coeff_pos_j_eq_zero hgt
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_bij (fun j _ => (-j).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨-(m : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj_eq : j = -((-j).toNat : ℤ) := by omega
    conv_lhs => rw [hj_eq]
    rw [coeff_neg_mid_j (by omega) (by omega)]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]


private lemma nextPrime_prime (n : ℕ) : (HannaA391810.nextPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma lt_nextPrime (n : ℕ) : n < HannaA391810.nextPrime n := by
  unfold HannaA391810.nextPrime
  by_contra hle
  push Not at hle
  set q := Nat.nth Nat.Prime (Nat.primeCounting n)
  have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hcnt : Nat.count Nat.Prime q = Nat.primeCounting n :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hlt : Nat.count Nat.Prime q < Nat.count Nat.Prime (n + 1) := by
    have hq1 : q + 1 ≤ n + 1 := by omega
    calc Nat.count Nat.Prime q
        < Nat.count Nat.Prime (q + 1) := by rw [Nat.count_succ, ite_eq_left_iff.mpr (fun h => (h hq).elim)]; omega
      _ ≤ Nat.count Nat.Prime (n + 1) := Nat.count_monotone Nat.Prime hq1
  rw [hcnt] at hlt
  exact lt_irrefl _ hlt

private lemma nextPrime_le_of_prime {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    HannaA391810.nextPrime n ≤ p := by
  unfold HannaA391810.nextPrime
  have hcnt : Nat.primeCounting n ≤ Nat.count Nat.Prime p := by
    rw [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_monotone Nat.Prime hnp
  calc Nat.nth Nat.Prime (Nat.primeCounting n)
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hcnt
    _ = p := Nat.nth_count hp

private lemma nextPrime_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    HannaA391810.nextPrime n ≤ 2 * n := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact le_trans (nextPrime_le_of_prime hp hnp) hp2n

private lemma nextPrime_le_rowBound {n : ℕ} (hn : 5 ≤ n) :
    HannaA391810.nextPrime n ≤ HannaA391810.rowBound n := by
  unfold HannaA391810.rowBound
  by_cases hn7 : 7 ≤ n
  · have h2n := nextPrime_le_two_mul (n := n) (by omega)
    have hsq : 2 * n ≤ ((n + 1) / 2) ^ 2 := by
      have hdiv : n ≤ 2 * ((n + 1) / 2) := by omega
      have h4 : 4 ≤ (n + 1) / 2 := by omega
      nlinarith
    exact le_trans h2n hsq
  · interval_cases n
    · exact le_trans (nextPrime_le_of_prime (by norm_num : Nat.Prime 7) (by omega)) (by norm_num)
    · exact le_trans (nextPrime_le_of_prime (by norm_num : Nat.Prime 7) (by omega)) (by norm_num)

private lemma T_nextPrime_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    HannaA391810.T n (HannaA391810.nextPrime n) = 0 := by
  set q := HannaA391810.nextPrime n
  have hq_prime : q.Prime := nextPrime_prime n
  have hnq : n < q := lt_nextPrime n
  rw [T_eq_TFormula hn (by omega)]
  unfold TFormula
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  split_ifs with hdiv
  · have hm1 : m = 1 := by
      rcases hq_prime.eq_one_or_self_of_dvd m hdiv with rfl | rfl
      · rfl
      · omega
    subst hm1
    simp only [Nat.div_one]
    have hch : Nat.choose (n - 1) (q - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch, Nat.cast_zero, mul_zero]
  · rfl







private def TFormulaInt (n k : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 n,
    if m ∣ k then ((-1 : ℤ) ^ (k / m - 1)) * (Nat.choose (n - m) (k / m - 1) : ℤ) else 0

private lemma TFormulaInt_cast (n k : ℕ) : (TFormulaInt n k : ℚ) = TFormula n k := by
  unfold TFormulaInt TFormula
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp


private def gTerm (n k r : ℕ) : ℕ :=
  if k / r ≤ n then Nat.choose (n - k / r) (r - 1) else 0

private lemma TFormula_eq_sum_divisors {n k : ℕ} (hk : 1 ≤ k) :
    TFormula n k =
      ∑ r ∈ k.divisors, ((-1 : ℚ) ^ (r - 1)) * (gTerm n k r : ℚ) := by
  unfold TFormula gTerm
  have h1 :
      ∑ m ∈ Finset.Icc 1 n,
        (if m ∣ k then ((-1 : ℚ) ^ (k / m - 1)) * (Nat.choose (n - m) (k / m - 1) : ℚ) else 0) =
      ∑ m ∈ (Finset.Icc 1 n).filter (· ∣ k),
        ((-1 : ℚ) ^ (k / m - 1)) * (Nat.choose (n - m) (k / m - 1) : ℚ) := by
    rw [Finset.sum_filter]
  rw [h1]
  have h2 :
      ∑ r ∈ k.divisors, ((-1 : ℚ) ^ (r - 1)) *
          ((if k / r ≤ n then Nat.choose (n - k / r) (r - 1) else 0 : ℕ) : ℚ) =
      ∑ r ∈ k.divisors.filter (fun r => k / r ≤ n),
        ((-1 : ℚ) ^ (r - 1)) * (Nat.choose (n - k / r) (r - 1) : ℚ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [h2]
  refine Finset.sum_bij (fun m _ => k / m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hm ⊢
    obtain ⟨⟨hm1, hmn⟩, hdiv⟩ := hm
    have hk0 : k ≠ 0 := by omega
    have hkm_div : k / m ∣ k := Nat.div_dvd_of_dvd hdiv
    have hdiv_div : k / (k / m) = m := Nat.div_div_self hdiv hk0
    exact ⟨⟨hkm_div, hk0⟩, by omega⟩
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
    have hk0 : k ≠ 0 := by omega
    have h1 := Nat.div_div_self hm1.2 hk0
    have h2 := Nat.div_div_self hm2.2 hk0
    rw [← h1, ← h2, heq]
  · intro r hr
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hr ⊢
    obtain ⟨⟨hrdiv, hk0⟩, hkrn⟩ := hr
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrdiv (by omega)
    have hkr_pos : 1 ≤ k / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdiv) hr_pos
    exact ⟨k / r, ⟨⟨hkr_pos, hkrn⟩, Nat.div_dvd_of_dvd hrdiv⟩, Nat.div_div_self hrdiv hk0⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hdiv_div : k / (k / m) = m := Nat.div_div_self hm.2 (by omega)
    rw [hdiv_div]

private lemma sum_ne_zero_of_dominant {s : Finset ℕ} {g : ℕ → ℕ} {r₀ : ℕ}
    (hr₀ : r₀ ∈ s) (hdom : ∑ r ∈ s.erase r₀, g r < g r₀) :
    (∑ r ∈ s, ((-1 : ℚ) ^ (r - 1)) * (g r : ℚ)) ≠ 0 := by
  rw [← Finset.add_sum_erase _ _ hr₀]
  intro hzero
  have heq : ((-1 : ℚ) ^ (r₀ - 1)) * (g r₀ : ℚ) =
      -(∑ r ∈ s.erase r₀, ((-1 : ℚ) ^ (r - 1)) * (g r : ℚ)) := by linarith
  have habs : (g r₀ : ℚ) ≤ ∑ r ∈ s.erase r₀, (g r : ℚ) := by
    calc (g r₀ : ℚ) = |((-1 : ℚ) ^ (r₀ - 1)) * (g r₀ : ℚ)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      _ = |∑ r ∈ s.erase r₀, ((-1 : ℚ) ^ (r - 1)) * (g r : ℚ)| := by rw [heq, abs_neg]
      _ ≤ ∑ r ∈ s.erase r₀, |((-1 : ℚ) ^ (r - 1)) * (g r : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ s.erase r₀, (g r : ℚ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  have hlt : (∑ r ∈ s.erase r₀, (g r : ℚ)) < (g r₀ : ℚ) := by exact_mod_cast hdom
  linarith


private lemma choose_succ_mul (N j : ℕ) :
    (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j := by
  have h := Nat.choose_succ_right_eq N j
  linarith

private lemma choose_diag_mul (N j : ℕ) :
    (j + 1) * Nat.choose (N + 1) (j + 1) = (N + 1) * Nat.choose N j := by
  by_cases hj : j ≤ N
  · rw [Nat.choose_succ_succ, mul_add, choose_succ_mul]
    have : (j + 1) + (N - j) = N + 1 := by omega
    calc (j + 1) * Nat.choose N j + (N - j) * Nat.choose N j
        = ((j + 1) + (N - j)) * Nat.choose N j := by ring
      _ = (N + 1) * Nat.choose N j := by rw [this]
  · have h1 : Nat.choose N j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose (N + 1) (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2, mul_zero, mul_zero]

private lemma choose_top_mul {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    (N - j) * Nat.choose N j = N * Nat.choose (N - 1) j := by
  cases N with
  | zero => omega
  | succ M =>
    by_cases hjM : j ≤ M
    · have h2 : M + 1 - j = (M - j) + 1 := by omega
      have h3 := choose_diag_mul M (M - j)
      have h4 : Nat.choose (M + 1) (M + 1 - j) = Nat.choose (M + 1) j := Nat.choose_symm hj
      rw [← h2, h4, Nat.choose_symm hjM] at h3
      simpa using h3
    · have hj_eq : j = M + 1 := by omega
      subst hj_eq
      simp

private lemma choose_top_ratio {N j a b : ℕ} (hN : 1 ≤ N) (hj : j < N)
    (h : a * (N - j) ≤ b * N) :
    a * Nat.choose (N - 1) j ≤ b * Nat.choose N j := by
  have ht := choose_top_mul hN (le_of_lt hj)
  have hmul : (N - j) * (a * Nat.choose (N - 1) j) ≤ (N - j) * (b * Nat.choose N j) := by
    calc (N - j) * (a * Nat.choose (N - 1) j)
        = (a * (N - j)) * Nat.choose (N - 1) j := by ring
      _ ≤ (b * N) * Nat.choose (N - 1) j := Nat.mul_le_mul_right _ h
      _ = b * (N * Nat.choose (N - 1) j) := by ring
      _ = b * ((N - j) * Nat.choose N j) := by rw [← ht]
      _ = (N - j) * (b * Nat.choose N j) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma choose_top_ratio_rev {N j a b : ℕ} (hN : 1 ≤ N) (hj : j < N)
    (h : a * N ≤ b * (N - j)) :
    a * Nat.choose N j ≤ b * Nat.choose (N - 1) j := by
  have ht := choose_top_mul hN (le_of_lt hj)
  have hmul : (N - j) * (a * Nat.choose N j) ≤ (N - j) * (b * Nat.choose (N - 1) j) := by
    calc (N - j) * (a * Nat.choose N j)
        = a * ((N - j) * Nat.choose N j) := by ring
      _ = a * (N * Nat.choose (N - 1) j) := by rw [ht]
      _ = (a * N) * Nat.choose (N - 1) j := by ring
      _ ≤ (b * (N - j)) * Nat.choose (N - 1) j := Nat.mul_le_mul_right _ h
      _ = (N - j) * (b * Nat.choose (N - 1) j) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma choose_le_choose_succ_of_le_half {N j : ℕ} (h : 2 * (j + 1) ≤ N + 1) :
    Nat.choose N j ≤ Nat.choose N (j + 1) := by
  have hmul := choose_succ_mul N j
  have hle : (j + 1) * Nat.choose N j ≤ (N - j) * Nat.choose N j :=
    Nat.mul_le_mul_right _ (by omega)
  rw [← hmul] at hle
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma choose_mono_half {N j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (hhalf : 2 * j₂ ≤ N + 1) :
    Nat.choose N j₁ ≤ Nat.choose N j₂ := by
  induction j₂ with
  | zero =>
    have : j₁ = 0 := by omega
    subst this; exact le_refl _
  | succ j₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_trans (ih (by omega) (by omega)) (choose_le_choose_succ_of_le_half (by omega))

private lemma choose_le_of_symm {N j₁ j₂ : ℕ} (h1 : j₁ ≤ j₂) (h2 : j₁ + j₂ ≤ N) :
    Nat.choose N j₁ ≤ Nat.choose N j₂ := by
  by_cases hhalf : 2 * j₂ ≤ N + 1
  · exact choose_mono_half h1 hhalf
  · rw [← Nat.choose_symm (by omega : j₂ ≤ N)]
    exact choose_mono_half (by omega) (by omega)

private lemma two_mul_choose_le_succ {N j : ℕ} (h : 3 * (j + 1) ≤ N + 1) :
    2 * Nat.choose N j ≤ Nat.choose N (j + 1) := by
  have hmul := choose_succ_mul N j
  have hle : (j + 1) * (2 * Nat.choose N j) ≤ (j + 1) * Nat.choose N (j + 1) := by
    rw [hmul]
    have : 2 * (j + 1) ≤ N - j := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma sum_choose_range_le_two_mul {N R : ℕ} (h : 3 * R ≤ N + 1) :
    ∑ j ∈ Finset.range (R + 1), Nat.choose N j ≤ 2 * Nat.choose N R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have hih := ih (by omega)
    have hstep := two_mul_choose_le_succ (N := N) (j := R) (by omega)
    omega

private lemma nat_sum_union_le (s t : Finset ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma three_mul_succ_pow_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    3 * (p + 1) ^ (p - 1) ≤ 2 * p ^ p := by
  by_cases hp3_eq : p = 3
  · subst hp3_eq; norm_num
  · have hp5 : 5 ≤ p := by
      have : p ≠ 4 := by intro h; rw [h] at hp; norm_num at hp
      omega
    have hreal : ((p + 1 : ℕ) : ℝ) ^ (p - 1) ≤ 3 * ((p : ℕ) : ℝ) ^ (p - 1) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hdiv : ((p + 1 : ℕ) : ℝ) / (p : ℝ) = 1 + 1 / (p : ℝ) := by
        push_cast; field_simp
      have h1 : (1 + 1 / (p : ℝ)) ^ (p - 1) ≤ Real.exp (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
        calc (1 + 1 / (p : ℝ)) ^ (p - 1)
            ≤ (Real.exp (1 / (p : ℝ))) ^ (p - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (p : ℝ))]) _
          _ = Real.exp (((p - 1 : ℕ) : ℝ) * (1 / (p : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by ring_nf
      have h2 : Real.exp (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [div_le_one hp_pos]
        exact_mod_cast (by omega : p - 1 ≤ p)
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ^ (p - 1) ≤ 3 := by
        rw [hdiv]; linarith
      rw [div_pow, div_le_iff₀ (pow_pos hp_pos _)] at h4
      exact h4
    have hnat : (p + 1) ^ (p - 1) ≤ 3 * p ^ (p - 1) := by exact_mod_cast hreal
    have hpp_eq : p ^ p = p * p ^ (p - 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => arg 2; rw [hp1]
      rw [pow_succ, mul_comm]
    rw [hpp_eq]
    calc 3 * (p + 1) ^ (p - 1)
        ≤ 3 * (3 * p ^ (p - 1)) := Nat.mul_le_mul_left _ hnat
      _ = 9 * p ^ (p - 1) := by ring
      _ ≤ (2 * p) * p ^ (p - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (p * p ^ (p - 1)) := by ring


private def smallRowCheck (n : ℕ) : Bool :=
  let q := (List.range (2 * n + 1)).find? (fun p => n < p && Nat.Prime p) |>.getD 0
  (List.range q).all fun k =>
    if k == 0 then true else decide (TFormulaInt n k ≠ 0)

private lemma small_rows_ok : (List.range 36).all (fun i => smallRowCheck (i + 5)) = true := by
  decide

private lemma T_ne_zero_small {n k : ℕ} (hn5 : 5 ≤ n) (hn40 : n ≤ 40)
    (hkq : k < HannaA391810.nextPrime n) : HannaA391810.T n k ≠ 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [T_zero_eq_neg_one (by omega)]
    norm_num
  · rw [T_eq_TFormula (by omega) (by omega), ← TFormulaInt_cast]
    have hidx : n - 5 ∈ List.range 36 := List.mem_range.mpr (by omega)
    have hrow : smallRowCheck n = true := by
      have hall := List.all_eq_true.mp small_rows_ok (n - 5) hidx
      have hadd : n - 5 + 5 = n := by omega
      rwa [hadd] at hall
    unfold smallRowCheck at hrow
    set found := (List.range (2 * n + 1)).find? (fun p => n < p && Nat.Prime p) |>.getD 0
    have hq_le_found : HannaA391810.nextPrime n ≤ found := by
      have hex : ∃ p ∈ List.range (2 * n + 1), (n < p && Nat.Prime p) = true := by
        obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
        exact ⟨p, List.mem_range.mpr (by omega), by simp [hnp, hp]⟩
      cases hfind : (List.range (2 * n + 1)).find? (fun p => n < p && Nat.Prime p) with
      | none =>
        exfalso
        obtain ⟨p, hpmem, hpcond⟩ := hex
        exact (List.find?_eq_none.mp hfind p hpmem) hpcond
      | some p =>
        have hpcond := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpcond
        have hfound_eq : found = p := by simp [found, hfind]
        rw [hfound_eq]
        exact nextPrime_le_of_prime hpcond.2 hpcond.1
    have hk_mem : k ∈ List.range found := List.mem_range.mpr (by omega)
    have hk_ok := List.all_eq_true.mp hrow k hk_mem
    simp [hk0] at hk_ok
    exact_mod_cast hk_ok


private lemma even_tail_le {n k : ℕ} (hn : 41 ≤ n) (hk4 : 4 ≤ k) (hk_bound : 5 * k ≤ 6 * n) :
    ∑ r ∈ k.divisors.filter (fun r => r ≤ k / 4), gTerm n k r ≤
      if k < 8 then 1 else 2 * Nat.choose (n - 4) (k / 4 - 1) := by
  set tailSet := k.divisors.filter (fun r => r ≤ k / 4)
  split_ifs with hk8
  · have hsub : tailSet ⊆ {1} := by
      intro r hr
      simp only [tailSet, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton] at hr ⊢
      have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr.1.1 (by omega)
      omega
    calc ∑ r ∈ tailSet, gTerm n k r
        ≤ ∑ r ∈ ({1} : Finset ℕ), gTerm n k r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = gTerm n k 1 := Finset.sum_singleton _ _
      _ ≤ 1 := by unfold gTerm; split_ifs <;> simp
  · have hsub : tailSet.image (· - 1) ⊆ Finset.range (k / 4) := by
      intro j hj
      simp only [Finset.mem_image, tailSet, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_range] at hj ⊢
      obtain ⟨r, ⟨⟨hrd, _⟩, hrle⟩, rfl⟩ := hj
      have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrd (by omega)
      omega
    have hsum_le : ∑ r ∈ tailSet, gTerm n k r ≤
        ∑ j ∈ Finset.range (k / 4), Nat.choose (n - 4) j := by
      calc ∑ r ∈ tailSet, gTerm n k r
          ≤ ∑ r ∈ tailSet, Nat.choose (n - 4) (r - 1) := by
            refine Finset.sum_le_sum fun r hr => ?_
            simp only [tailSet, Finset.mem_filter, Nat.mem_divisors] at hr
            unfold gTerm
            split_ifs with hkr
            · have h4 : 4 ≤ k / r := by
                have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr.1.1 (by omega)
                have hmul : (k / r) * r = k := Nat.div_mul_cancel hr.1.1
                have : 4 * r ≤ k := by omega
                nlinarith
              exact Nat.choose_le_choose _ (by omega)
            · exact Nat.zero_le _
        _ = ∑ j ∈ tailSet.image (· - 1), Nat.choose (n - 4) j := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            dsimp only at hab
            simp only [Finset.mem_coe, tailSet, Finset.mem_filter, Nat.mem_divisors] at ha hb
            have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
            have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb.1.1 (by omega)
            omega
        _ ≤ ∑ j ∈ Finset.range (k / 4), Nat.choose (n - 4) j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hrange : k / 4 = (k / 4 - 1) + 1 := by omega
    rw [hrange] at hsum_le
    exact le_trans hsum_le (sum_choose_range_le_two_mul (by omega))

private lemma even_tail_vs_gp {n k : ℕ} (hn : 41 ≤ n) (hk4 : 4 ≤ k)
    (h2dvd : 2 ∣ k) (hk_bound : 5 * k ≤ 6 * n) :
    4 * (∑ r ∈ k.divisors.filter (fun r => r ≤ k / 4), gTerm n k r) ≤
      Nat.choose (n - 2) (k / 2 - 1) := by
  set tailSet := k.divisors.filter (fun r => r ≤ k / 4)
  set q₁ := k / 2
  have hq₁_eq : 2 * q₁ = k := Nat.mul_div_cancel' h2dvd
  have htail_bound := even_tail_le (n := n) (k := k) hn hk4 hk_bound
  by_cases hk8 : k < 8
  · have h1 : ∑ r ∈ tailSet, gTerm n k r ≤ 1 := by simpa [hk8] using htail_bound
    have h2 : 4 ≤ Nat.choose (n - 2) (q₁ - 1) := by
      calc 4 ≤ n - 2 := by omega
        _ = Nat.choose (n - 2) 1 := (Nat.choose_one_right _).symm
        _ ≤ Nat.choose (n - 2) (q₁ - 1) := choose_le_of_symm (by omega) (by omega)
    omega
  · have h1 : ∑ r ∈ tailSet, gTerm n k r ≤ 2 * Nat.choose (n - 4) (k / 4 - 1) := by
      simpa [hk8] using htail_bound
    set rt := k / 4
    by_cases hk12 : k < 12
    · have hrt_eq : rt = 2 := by omega
      have h1' : ∑ r ∈ tailSet, gTerm n k r ≤ 2 * (n - 4) := by
        simpa [hrt_eq] using h1
      have hch3 : Nat.choose (n - 2) 3 ≤ Nat.choose (n - 2) (q₁ - 1) :=
        choose_le_of_symm (by omega) (by omega)
      have h3val : 8 * (n - 4) ≤ Nat.choose (n - 2) 3 := by
        have ha := choose_succ_mul (n - 2) 2
        have hb := choose_succ_mul (n - 2) 1
        simp only [Nat.reduceAdd, Nat.choose_one_right] at ha hb
        have hs1 : n - 2 - 2 = n - 4 := by omega
        have hs2 : n - 2 - 1 = n - 3 := by omega
        rw [hs1] at ha; rw [hs2] at hb
        have h48 : 48 ≤ (n - 3) * (n - 2) := by
          have : 38 ≤ n - 3 := by omega
          have : 39 ≤ n - 2 := by omega
          nlinarith
        have hmul : 6 * (8 * (n - 4)) ≤ 6 * Nat.choose (n - 2) 3 := by
          calc 6 * (8 * (n - 4))
              = 48 * (n - 4) := by ring
            _ ≤ ((n - 3) * (n - 2)) * (n - 4) := Nat.mul_le_mul_right _ h48
            _ = (n - 4) * ((n - 3) * (n - 2)) := by ring
            _ = (n - 4) * (2 * Nat.choose (n - 2) 2) := by rw [← hb]
            _ = 2 * ((n - 4) * Nat.choose (n - 2) 2) := by ring
            _ = 2 * (3 * Nat.choose (n - 2) 3) := by rw [← ha]
            _ = 6 * Nat.choose (n - 2) 3 := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      omega
    · have hstep1 : 3 * Nat.choose (n - 3) (rt - 1) ≤ Nat.choose (n - 2) rt := by
        have hd := choose_diag_mul (n - 3) (rt - 1)
        have hsub1 : n - 3 + 1 = n - 2 := by omega
        have hsub2 : rt - 1 + 1 = rt := by omega
        rw [hsub1, hsub2] at hd
        have : rt * (3 * Nat.choose (n - 3) (rt - 1)) ≤ rt * Nat.choose (n - 2) rt := by
          rw [hd]
          calc rt * (3 * Nat.choose (n - 3) (rt - 1))
              = (3 * rt) * Nat.choose (n - 3) (rt - 1) := by ring
            _ ≤ (n - 2) * Nat.choose (n - 3) (rt - 1) := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hstep2 : 2 * Nat.choose (n - 2) rt ≤ Nat.choose (n - 2) (rt + 1) :=
        two_mul_choose_le_succ (by omega)
      have hstep3 : 4 * Nat.choose (n - 2) (rt + 1) ≤ 3 * Nat.choose (n - 2) (rt + 2) := by
        have hs := choose_succ_mul (n - 2) (rt + 1)
        have : (rt + 2) * (4 * Nat.choose (n - 2) (rt + 1)) ≤
            (rt + 2) * (3 * Nat.choose (n - 2) (rt + 2)) := by
          have : (rt + 2) * (3 * Nat.choose (n - 2) (rt + 2)) =
              3 * ((rt + 2) * Nat.choose (n - 2) (rt + 2)) := by ring
          rw [this, hs]
          calc (rt + 2) * (4 * Nat.choose (n - 2) (rt + 1))
              = (4 * (rt + 2)) * Nat.choose (n - 2) (rt + 1) := by ring
            _ ≤ (3 * (n - 2 - (rt + 1))) * Nat.choose (n - 2) (rt + 1) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = 3 * ((n - 2 - (rt + 1)) * Nat.choose (n - 2) (rt + 1)) := by ring
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have htop : Nat.choose (n - 4) (rt - 1) ≤ Nat.choose (n - 3) (rt - 1) :=
        Nat.choose_le_choose _ (by omega)
      have hsym2 : Nat.choose (n - 2) (rt + 2) ≤ Nat.choose (n - 2) (q₁ - 1) :=
        choose_le_of_symm (by omega) (by omega)
      omega

private lemma even_tail_vs_gp_small {n k : ℕ} (hn : 41 ≤ n) (hk20 : 20 ≤ k)
    (h2dvd : 2 ∣ k) (hk7 : 10 * k ≤ 7 * n) :
    8 * (∑ r ∈ k.divisors.filter (fun r => r ≤ k / 4), gTerm n k r) ≤
      Nat.choose (n - 2) (k / 2 - 1) := by
  set tailSet := k.divisors.filter (fun r => r ≤ k / 4)
  set q₁ := k / 2
  have hq₁_eq : 2 * q₁ = k := Nat.mul_div_cancel' h2dvd
  have htail_bound := even_tail_le (n := n) (k := k) hn (by omega) (by omega)
  have hk8 : ¬ k < 8 := by omega
  have h1 : ∑ r ∈ tailSet, gTerm n k r ≤ 2 * Nat.choose (n - 4) (k / 4 - 1) := by
    simpa [hk8] using htail_bound
  set rt := k / 4
  have hd := choose_diag_mul (n - 3) (rt - 1)
  have hsub1 : n - 3 + 1 = n - 2 := by omega
  have hsub2 : rt - 1 + 1 = rt := by omega
  rw [hsub1, hsub2] at hd
  have hstep1 : 4 * Nat.choose (n - 3) (rt - 1) ≤ Nat.choose (n - 2) rt := by
    have : rt * (4 * Nat.choose (n - 3) (rt - 1)) ≤ rt * Nat.choose (n - 2) rt := by
      rw [hd]
      calc rt * (4 * Nat.choose (n - 3) (rt - 1))
          = (4 * rt) * Nat.choose (n - 3) (rt - 1) := by ring
        _ ≤ (n - 2) * Nat.choose (n - 3) (rt - 1) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hstep2 : 2 * Nat.choose (n - 2) rt ≤ Nat.choose (n - 2) (rt + 1) :=
    two_mul_choose_le_succ (by omega)
  have hstep3 : 2 * Nat.choose (n - 2) (rt + 1) ≤ Nat.choose (n - 2) (rt + 2) :=
    two_mul_choose_le_succ (by omega)
  have htop : Nat.choose (n - 4) (rt - 1) ≤ Nat.choose (n - 3) (rt - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hsym : Nat.choose (n - 2) (rt + 2) ≤ Nat.choose (n - 2) (q₁ - 1) :=
    choose_le_of_symm (by omega) (by omega)
  omega

private lemma even_g3_vs_gp_small {n k : ℕ} (hn : 41 ≤ n) (hk20 : 20 ≤ k)
    (h2dvd : 2 ∣ k) (hk7 : 10 * k ≤ 7 * n) :
    8 * (if 3 ∣ k then gTerm n k (k / 3) else 0) ≤ Nat.choose (n - 2) (k / 2 - 1) := by
  set q₁ := k / 2
  have hq₁_eq : 2 * q₁ = k := Nat.mul_div_cancel' h2dvd
  by_cases h3 : 3 ∣ k
  · simp only [h3, ↓reduceIte, gTerm]
    have hdiv3 : k / (k / 3) = 3 := Nat.div_div_self h3 (by omega)
    rw [hdiv3, ite_eq_left_iff.mpr (fun h => (h (by omega : 3 ≤ n)).elim)]
    have hstep1 := choose_diag_mul (n - 3) (k / 3 - 1)
    have hsub1 : n - 3 + 1 = n - 2 := by omega
    have hsub2 : k / 3 - 1 + 1 = k / 3 := by omega
    rw [hsub1, hsub2] at hstep1
    have h1 : 3 * Nat.choose (n - 3) (k / 3 - 1) ≤ Nat.choose (n - 2) (k / 3) := by
      have : (k / 3) * (3 * Nat.choose (n - 3) (k / 3 - 1)) ≤
          (k / 3) * Nat.choose (n - 2) (k / 3) := by
        rw [hstep1]
        calc (k / 3) * (3 * Nat.choose (n - 3) (k / 3 - 1))
            = (3 * (k / 3)) * Nat.choose (n - 3) (k / 3 - 1) := by ring
          _ ≤ (n - 2) * Nat.choose (n - 3) (k / 3 - 1) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have h2 : 2 * Nat.choose (n - 2) (k / 3) ≤ Nat.choose (n - 2) (k / 3 + 1) :=
      two_mul_choose_le_succ (by omega)
    have h3s : 2 * Nat.choose (n - 2) (k / 3 + 1) ≤ Nat.choose (n - 2) (k / 3 + 2) :=
      two_mul_choose_le_succ (by omega)
    have hsym : Nat.choose (n - 2) (k / 3 + 2) ≤ Nat.choose (n - 2) (q₁ - 1) :=
      choose_le_of_symm (by omega) (by omega)
    omega
  · simp [h3]

private lemma even_other_split {n k : ℕ} (hk4 : 4 ≤ k) (h2dvd : 2 ∣ k) :
    ∀ s : Finset ℕ, s ⊆ (k.divisors.erase k).erase (k / 2) →
      ∑ r ∈ s, gTerm n k r ≤
        (if 3 ∣ k then gTerm n k (k / 3) else 0) +
          ∑ r ∈ k.divisors.filter (fun r => r ≤ k / 4), gTerm n k r := by
  intro s hs
  set tailSet := k.divisors.filter (fun r => r ≤ k / 4)
  have hq₁_eq : 2 * (k / 2) = k := Nat.mul_div_cancel' h2dvd
  have hsub : s ⊆ (if 3 ∣ k then {k / 3} else ∅) ∪ tailSet := by
    intro r hr
    have hr' := hs hr
    simp only [Finset.mem_erase, Nat.mem_divisors] at hr'
    obtain ⟨hrq₁, hrk, hrdvd, _⟩ := hr'
    have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrdvd (by omega)
    have hkr_pos : 1 ≤ k / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) hrpos
    have hmul : (k / r) * r = k := Nat.div_mul_cancel hrdvd
    have hm_ne1 : k / r ≠ 1 := by intro h; rw [h, one_mul] at hmul; exact hrk hmul
    have hm_ne2 : k / r ≠ 2 := by intro h; rw [h] at hmul; exact hrq₁ (by omega)
    by_cases hm3 : k / r = 3
    · rw [hm3] at hmul
      have h3dvd : 3 ∣ k := ⟨r, by linarith⟩
      have hr_eq : r = k / 3 := by omega
      simp [h3dvd, hr_eq]
    · have hm4 : 4 ≤ k / r := by omega
      have hr_le : r ≤ k / 4 := by
        have : 4 * r ≤ k := by nlinarith
        omega
      simp only [Finset.mem_union, tailSet, Finset.mem_filter, Nat.mem_divisors]
      right
      exact ⟨⟨hrdvd, by omega⟩, hr_le⟩
  calc ∑ r ∈ s, gTerm n k r
      ≤ ∑ r ∈ (if 3 ∣ k then ({k / 3} : Finset ℕ) else ∅) ∪ tailSet, gTerm n k r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ (∑ r ∈ (if 3 ∣ k then ({k / 3} : Finset ℕ) else ∅), gTerm n k r) +
        ∑ r ∈ tailSet, gTerm n k r := nat_sum_union_le _ _ _
    _ = (if 3 ∣ k then gTerm n k (k / 3) else 0) + ∑ r ∈ tailSet, gTerm n k r := by
        split_ifs <;> simp

private lemma TFormula_ne_zero_even {n k : ℕ} (hn : 41 ≤ n) (hk4 : 4 ≤ k)
    (h2dvd : 2 ∣ k) (hk_bound : 5 * k ≤ 6 * n) :
    (∑ r ∈ k.divisors, ((-1 : ℚ) ^ (r - 1)) * (gTerm n k r : ℚ)) ≠ 0 := by
  set q₁ := k / 2
  have hq₁_eq : 2 * q₁ = k := Nat.mul_div_cancel' h2dvd
  have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
  have hq₁_mem : q₁ ∈ k.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h2dvd, by omega⟩
  have hgp2 : gTerm n k q₁ = Nat.choose (n - 2) (q₁ - 1) := by
    unfold gTerm
    have hdiv : k / q₁ = 2 := Nat.div_div_self h2dvd (by omega)
    rw [hdiv, ite_eq_left_iff.mpr (fun h => (h (by omega : 2 ≤ n)).elim)]
  set tailSet := k.divisors.filter (fun r => r ≤ k / 4)
  set g3 := if 3 ∣ k then gTerm n k (k / 3) else 0
  have htail_vs_gp : 4 * (∑ r ∈ tailSet, gTerm n k r) ≤ gTerm n k q₁ := by
    rw [hgp2]; exact even_tail_vs_gp hn hk4 h2dvd hk_bound
  have hgp_pos : 0 < gTerm n k q₁ := by rw [hgp2]; exact Nat.choose_pos (by omega)
  by_cases hkn : k ≤ n
  · have hgk_eq : gTerm n k k = Nat.choose (n - 1) (k - 1) := by
      unfold gTerm; rw [Nat.div_self (by omega), ite_eq_left_iff.mpr (fun h => (h (by omega : 1 ≤ n)).elim)]
    have hg3_411 : 11 * g3 ≤ 4 * gTerm n k q₁ := by
      rw [hgp2]
      by_cases h3 : 3 ∣ k
      · simp only [g3, h3, ↓reduceIte, gTerm]
        have hdiv3 : k / (k / 3) = 3 := Nat.div_div_self h3 (by omega)
        rw [hdiv3, ite_eq_left_iff.mpr (fun h => (h (by omega : 3 ≤ n)).elim)]
        have h6 : 6 ≤ k := by
          have : 6 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2dvd h3
          exact Nat.le_of_dvd (by omega) this
        have hstep := choose_diag_mul (n - 3) (k / 3 - 1)
        have hsub1 : n - 3 + 1 = n - 2 := by omega
        have hsub2 : k / 3 - 1 + 1 = k / 3 := by omega
        rw [hsub1, hsub2] at hstep
        have hsym : Nat.choose (n - 2) (k / 3) ≤ Nat.choose (n - 2) (q₁ - 1) :=
          choose_le_of_symm (by omega) (by omega)
        have : (k / 3) * (11 * Nat.choose (n - 3) (k / 3 - 1)) ≤
            (k / 3) * (4 * Nat.choose (n - 2) (k / 3)) := by
          have : (k / 3) * (4 * Nat.choose (n - 2) (k / 3)) =
              4 * ((k / 3) * Nat.choose (n - 2) (k / 3)) := by ring
          rw [this, hstep]
          calc (k / 3) * (11 * Nat.choose (n - 3) (k / 3 - 1))
              = (11 * (k / 3)) * Nat.choose (n - 3) (k / 3 - 1) := by ring
            _ ≤ (4 * (n - 2)) * Nat.choose (n - 3) (k / 3 - 1) := Nat.mul_le_mul_right _ (by omega)
            _ = 4 * ((n - 2) * Nat.choose (n - 3) (k / 3 - 1)) := by ring
        have hle := Nat.le_of_mul_le_mul_left this (by omega)
        omega
      · simp [g3, h3]
    by_cases h3k : 3 * k ≤ 2 * n
    · apply sum_ne_zero_of_dominant hk_mem
      have hsplit : ∑ r ∈ k.divisors.erase k, gTerm n k r =
          gTerm n k q₁ + ∑ r ∈ (k.divisors.erase k).erase q₁, gTerm n k r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hq₁_mem⟩)]
      rw [hsplit]
      have hoth : ∑ r ∈ (k.divisors.erase k).erase q₁, gTerm n k r ≤
          g3 + ∑ r ∈ tailSet, gTerm n k r :=
        even_other_split (n := n) hk4 h2dvd ((k.divisors.erase k).erase q₁) (Finset.Subset.refl _)
      have hgk_big : 2 * gTerm n k q₁ < gTerm n k k := by
        rw [hgp2, hgk_eq]
        have hsym : Nat.choose (n - 1) q₁ ≤ Nat.choose (n - 1) (k - 1) :=
          choose_le_of_symm (by omega) (by omega)
        have hd := choose_diag_mul (n - 2) (q₁ - 1)
        have hsub1 : n - 2 + 1 = n - 1 := by omega
        have hsub2 : q₁ - 1 + 1 = q₁ := by omega
        rw [hsub1, hsub2] at hd
        have hpos : 0 < Nat.choose (n - 2) (q₁ - 1) := Nat.choose_pos (by omega)
        have : q₁ * (2 * Nat.choose (n - 2) (q₁ - 1)) < q₁ * Nat.choose (n - 1) q₁ := by
          rw [hd]
          calc q₁ * (2 * Nat.choose (n - 2) (q₁ - 1))
              = (2 * q₁) * Nat.choose (n - 2) (q₁ - 1) := by ring
            _ < (n - 1) * Nat.choose (n - 2) (q₁ - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        have hlt := Nat.lt_of_mul_lt_mul_left this
        omega
      omega
    · by_cases h3k2 : 3 * k ≤ 2 * n + 2
      · apply sum_ne_zero_of_dominant hk_mem
        have hsplit : ∑ r ∈ k.divisors.erase k, gTerm n k r =
            gTerm n k q₁ + ∑ r ∈ (k.divisors.erase k).erase q₁, gTerm n k r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hq₁_mem⟩)]
        rw [hsplit]
        have hoth : ∑ r ∈ (k.divisors.erase k).erase q₁, gTerm n k r ≤
            g3 + ∑ r ∈ tailSet, gTerm n k r :=
          even_other_split (n := n) hk4 h2dvd ((k.divisors.erase k).erase q₁) (Finset.Subset.refl _)
        have hgk_big : 7 * gTerm n k q₁ ≤ 5 * gTerm n k k := by
          rw [hgp2, hgk_eq]
          have hsym : Nat.choose (n - 1) (q₁ - 1) ≤ Nat.choose (n - 1) (k - 1) :=
            choose_le_of_symm (by omega) (by omega)
          have hrat := choose_top_ratio (N := n - 1) (j := q₁ - 1) (a := 7) (b := 5)
            (by omega) (by omega) (by omega)
          have hsub : n - 1 - 1 = n - 2 := by omega
          rw [hsub] at hrat
          omega
        have htail_8 : 8 * (∑ r ∈ tailSet, gTerm n k r) ≤ gTerm n k q₁ := by
          rw [hgp2]; exact even_tail_vs_gp_small hn (by omega) h2dvd (by omega)
        have hg3_8 : 8 * g3 ≤ gTerm n k q₁ := by
          rw [hgp2]; exact even_g3_vs_gp_small hn (by omega) h2dvd (by omega)
        omega
      · apply sum_ne_zero_of_dominant hq₁_mem
        have hq₁_lt_k : q₁ < k := by nlinarith
        have hsplit : ∑ r ∈ k.divisors.erase q₁, gTerm n k r =
            gTerm n k k + ∑ r ∈ (k.divisors.erase q₁).erase k, gTerm n k r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hk_mem⟩)]
        rw [hsplit]
        have hsub_eq : (k.divisors.erase q₁).erase k ⊆ (k.divisors.erase k).erase q₁ := by
          intro r hr; simp only [Finset.mem_erase] at hr ⊢; exact ⟨hr.2.1, hr.1, hr.2.2⟩
        have hoth : ∑ r ∈ (k.divisors.erase q₁).erase k, gTerm n k r ≤
            g3 + ∑ r ∈ tailSet, gTerm n k r :=
          even_other_split (n := n) hk4 h2dvd _ hsub_eq
        by_cases h7n : 10 * k ≤ 7 * n
        · have htail_8 : 8 * (∑ r ∈ tailSet, gTerm n k r) ≤ gTerm n k q₁ := by
            rw [hgp2]; exact even_tail_vs_gp_small hn (by omega) h2dvd h7n
          have hg3_8 : 8 * g3 ≤ gTerm n k q₁ := by
            rw [hgp2]; exact even_g3_vs_gp_small hn (by omega) h2dvd h7n
          by_cases hnk_eq : n - k = q₁ - 2
          · have hgk_34 : 4 * gTerm n k k < 3 * gTerm n k q₁ := by
              rw [hgp2, hgk_eq, ← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
              have hsub0 : n - 1 - (k - 1) = q₁ - 2 := by omega
              rw [hsub0]
              have ht := choose_top_mul (N := n - 1) (j := q₁ - 2) (by omega) (by omega)
              have hsub1 : n - 1 - 1 = n - 2 := by omega
              rw [hsub1] at ht
              have hs := choose_succ_mul (n - 2) (q₁ - 2)
              have hsub2 : q₁ - 2 + 1 = q₁ - 1 := by omega
              rw [hsub2] at hs
              have hpos : 0 < Nat.choose (n - 2) (q₁ - 2) := Nat.choose_pos (by omega)
              have hcross : 4 * (n - 1) * (q₁ - 1) <
                  3 * (n - 1 - (q₁ - 2)) * (n - 2 - (q₁ - 2)) := by
                set A := n - 1 - (q₁ - 2)
                set B := n - 2 - (q₁ - 2)
                set C := n - 1
                set D := q₁ - 1
                have hA : A = 2 * D + 1 := by omega
                have hB : B = 2 * D := by omega
                have hC : C = 3 * D := by omega
                have hD : 13 ≤ D := by omega
                nlinarith
              have hmul1 : (n - 1 - (q₁ - 2)) * (q₁ - 1) * (4 * Nat.choose (n - 1) (q₁ - 2)) <
                  (n - 1 - (q₁ - 2)) * (q₁ - 1) * (3 * Nat.choose (n - 2) (q₁ - 1)) := by
                calc (n - 1 - (q₁ - 2)) * (q₁ - 1) * (4 * Nat.choose (n - 1) (q₁ - 2))
                    = 4 * (q₁ - 1) * ((n - 1 - (q₁ - 2)) * Nat.choose (n - 1) (q₁ - 2)) := by ring
                  _ = 4 * (q₁ - 1) * ((n - 1) * Nat.choose (n - 2) (q₁ - 2)) := by rw [ht]
                  _ = (4 * (n - 1) * (q₁ - 1)) * Nat.choose (n - 2) (q₁ - 2) := by ring
                  _ < (3 * (n - 1 - (q₁ - 2)) * (n - 2 - (q₁ - 2))) * Nat.choose (n - 2) (q₁ - 2) :=
                      Nat.mul_lt_mul_of_pos_right hcross hpos
                  _ = 3 * (n - 1 - (q₁ - 2)) * ((n - 2 - (q₁ - 2)) * Nat.choose (n - 2) (q₁ - 2)) := by ring
                  _ = 3 * (n - 1 - (q₁ - 2)) * ((q₁ - 1) * Nat.choose (n - 2) (q₁ - 1)) := by rw [← hs]
                  _ = (n - 1 - (q₁ - 2)) * (q₁ - 1) * (3 * Nat.choose (n - 2) (q₁ - 1)) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul1
            omega
          · have hgk_half : 2 * gTerm n k k < gTerm n k q₁ := by
              rw [hgp2, hgk_eq, ← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
              have hsub0 : n - 1 - (k - 1) = n - k := by omega
              rw [hsub0]
              have hle1 : Nat.choose (n - 1) (n - k) ≤ Nat.choose (n - 1) (q₁ - 3) :=
                choose_le_of_symm (by omega) (by omega)
              have htop53 : 3 * Nat.choose (n - 1) (q₁ - 3) ≤ 5 * Nat.choose (n - 2) (q₁ - 3) := by
                have h := choose_top_ratio_rev (N := n - 1) (j := q₁ - 3) (a := 3) (b := 5)
                  (by omega) (by omega) (by omega)
                have hsub1 : n - 1 - 1 = n - 2 := by omega
                rwa [hsub1] at h
              have hs1 := choose_succ_mul (n - 2) (q₁ - 3)
              have hs2 := choose_succ_mul (n - 2) (q₁ - 2)
              have hsub2 : q₁ - 3 + 1 = q₁ - 2 := by omega
              have hsub3 : q₁ - 2 + 1 = q₁ - 1 := by omega
              rw [hsub2] at hs1; rw [hsub3] at hs2
              have hst1 : 13 * Nat.choose (n - 2) (q₁ - 3) ≤ 7 * Nat.choose (n - 2) (q₁ - 2) := by
                have : (q₁ - 2) * (13 * Nat.choose (n - 2) (q₁ - 3)) ≤
                    (q₁ - 2) * (7 * Nat.choose (n - 2) (q₁ - 2)) := by
                  have : (q₁ - 2) * (7 * Nat.choose (n - 2) (q₁ - 2)) =
                      7 * ((q₁ - 2) * Nat.choose (n - 2) (q₁ - 2)) := by ring
                  rw [this, hs1]
                  calc (q₁ - 2) * (13 * Nat.choose (n - 2) (q₁ - 3))
                      = (13 * (q₁ - 2)) * Nat.choose (n - 2) (q₁ - 3) := by ring
                    _ ≤ (7 * (n - 2 - (q₁ - 3))) * Nat.choose (n - 2) (q₁ - 3) :=
                        Nat.mul_le_mul_right _ (by omega)
                    _ = 7 * ((n - 2 - (q₁ - 3)) * Nat.choose (n - 2) (q₁ - 3)) := by ring
                exact Nat.le_of_mul_le_mul_left this (by omega)
              have hst2 : 13 * Nat.choose (n - 2) (q₁ - 2) ≤ 7 * Nat.choose (n - 2) (q₁ - 1) := by
                have : (q₁ - 1) * (13 * Nat.choose (n - 2) (q₁ - 2)) ≤
                    (q₁ - 1) * (7 * Nat.choose (n - 2) (q₁ - 1)) := by
                  have : (q₁ - 1) * (7 * Nat.choose (n - 2) (q₁ - 1)) =
                      7 * ((q₁ - 1) * Nat.choose (n - 2) (q₁ - 1)) := by ring
                  rw [this, hs2]
                  calc (q₁ - 1) * (13 * Nat.choose (n - 2) (q₁ - 2))
                      = (13 * (q₁ - 1)) * Nat.choose (n - 2) (q₁ - 2) := by ring
                    _ ≤ (7 * (n - 2 - (q₁ - 2))) * Nat.choose (n - 2) (q₁ - 2) :=
                        Nat.mul_le_mul_right _ (by omega)
                    _ = 7 * ((n - 2 - (q₁ - 2)) * Nat.choose (n - 2) (q₁ - 2)) := by ring
                exact Nat.le_of_mul_le_mul_left this (by omega)
              have hpos : 0 < Nat.choose (n - 2) (q₁ - 1) := Nat.choose_pos (by omega)
              omega
            omega
        · have hgk_38 : 133 * gTerm n k k ≤ 50 * gTerm n k q₁ := by
            rw [hgp2, hgk_eq, ← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
            have hsub0 : n - 1 - (k - 1) = n - k := by omega
            rw [hsub0]
            have htop32 : 2 * Nat.choose (n - 1) (n - k) ≤ 3 * Nat.choose (n - 2) (n - k) := by
              have h := choose_top_ratio_rev (N := n - 1) (j := n - k) (a := 2) (b := 3)
                (by omega) (by omega) (by omega)
              have hsub1 : n - 1 - 1 = n - 2 := by omega
              rwa [hsub1] at h
            have hs1 := choose_succ_mul (n - 2) (n - k)
            have hs2 := choose_succ_mul (n - 2) (n - k + 1)
            have hst1 : 21 * Nat.choose (n - 2) (n - k) ≤ 10 * Nat.choose (n - 2) (n - k + 1) := by
              have : (n - k + 1) * (21 * Nat.choose (n - 2) (n - k)) ≤
                  (n - k + 1) * (10 * Nat.choose (n - 2) (n - k + 1)) := by
                have : (n - k + 1) * (10 * Nat.choose (n - 2) (n - k + 1)) =
                    10 * ((n - k + 1) * Nat.choose (n - 2) (n - k + 1)) := by ring
                rw [this, hs1]
                calc (n - k + 1) * (21 * Nat.choose (n - 2) (n - k))
                    = (21 * (n - k + 1)) * Nat.choose (n - 2) (n - k) := by ring
                  _ ≤ (10 * (n - 2 - (n - k))) * Nat.choose (n - 2) (n - k) :=
                      Nat.mul_le_mul_right _ (by
                        by_cases hq21 : 21 ≤ q₁
                        · omega
                        · have hcases : q₁ = 15 ∨ q₁ = 16 ∨ q₁ = 17 ∨ q₁ = 18 ∨ q₁ = 19 ∨ q₁ = 20 := by omega
                          rcases hcases with h | h | h | h | h | h <;> omega)
                  _ = 10 * ((n - 2 - (n - k)) * Nat.choose (n - 2) (n - k)) := by ring
              exact Nat.le_of_mul_le_mul_left this (by omega)
            have hst2 : 19 * Nat.choose (n - 2) (n - k + 1) ≤ 10 * Nat.choose (n - 2) (n - k + 2) := by
              have : (n - k + 1 + 1) * (19 * Nat.choose (n - 2) (n - k + 1)) ≤
                  (n - k + 1 + 1) * (10 * Nat.choose (n - 2) (n - k + 2)) := by
                have : (n - k + 1 + 1) * (10 * Nat.choose (n - 2) (n - k + 2)) =
                    10 * ((n - k + 1 + 1) * Nat.choose (n - 2) (n - k + 1 + 1)) := by ring
                rw [this, hs2]
                calc (n - k + 1 + 1) * (19 * Nat.choose (n - 2) (n - k + 1))
                    = (19 * (n - k + 2)) * Nat.choose (n - 2) (n - k + 1) := by ring
                  _ ≤ (10 * (n - 2 - (n - k + 1))) * Nat.choose (n - 2) (n - k + 1) :=
                      Nat.mul_le_mul_right _ (by
                        by_cases hq21 : 21 ≤ q₁
                        · omega
                        · have hcases : q₁ = 15 ∨ q₁ = 16 ∨ q₁ = 17 ∨ q₁ = 18 ∨ q₁ = 19 ∨ q₁ = 20 := by omega
                          rcases hcases with h | h | h | h | h | h <;> omega)
                  _ = 10 * ((n - 2 - (n - k + 1)) * Nat.choose (n - 2) (n - k + 1)) := by ring
              exact Nat.le_of_mul_le_mul_left this (by omega)
            have hsym : Nat.choose (n - 2) (n - k + 2) ≤ Nat.choose (n - 2) (q₁ - 1) :=
              choose_le_of_symm (by omega) (by omega)
            omega
          have hgp_pos : 0 < gTerm n k q₁ := by
            rw [hgp2]; exact Nat.choose_pos (by omega)
          omega
  · apply sum_ne_zero_of_dominant hq₁_mem
    have hgk0 : gTerm n k k = 0 := by
      unfold gTerm
      rw [Nat.div_self (by omega), ite_eq_left_iff.mpr (fun h => (h (by omega : 1 ≤ n)).elim)]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hsplit : ∑ r ∈ k.divisors.erase q₁, gTerm n k r =
        gTerm n k k + ∑ r ∈ (k.divisors.erase q₁).erase k, gTerm n k r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hk_mem⟩)]
    rw [hsplit, hgk0, zero_add]
    have hsub_eq : (k.divisors.erase q₁).erase k ⊆ (k.divisors.erase k).erase q₁ := by
      intro r hr; simp only [Finset.mem_erase] at hr ⊢; exact ⟨hr.2.1, hr.1, hr.2.2⟩
    have hoth : ∑ r ∈ (k.divisors.erase q₁).erase k, gTerm n k r ≤
        g3 + ∑ r ∈ tailSet, gTerm n k r :=
      even_other_split (n := n) hk4 h2dvd _ hsub_eq
    have hg3_23 : 3 * g3 ≤ 2 * gTerm n k q₁ := by
      rw [hgp2]
      by_cases h3 : 3 ∣ k
      · simp only [g3, h3, ↓reduceIte, gTerm]
        have hdiv3 : k / (k / 3) = 3 := Nat.div_div_self h3 (by omega)
        rw [hdiv3, ite_eq_left_iff.mpr (fun h => (h (by omega : 3 ≤ n)).elim)]
        have hsym : Nat.choose (n - 2) (k / 3 - 1) ≤ Nat.choose (n - 2) (q₁ - 1) :=
          choose_le_of_symm (by omega) (by omega)
        have hrat := choose_top_ratio (N := n - 2) (j := k / 3 - 1) (a := 3) (b := 2)
          (by omega) (by omega) (by omega)
        have hsub : n - 2 - 1 = n - 3 := by omega
        rw [hsub] at hrat
        omega
      · simp [g3, h3]
    omega


private lemma odd_tail_vs_gp {n k : ℕ} (hn : 41 ≤ n) (hk2 : 2 ≤ k)
    (hkp : ¬ k.Prime) (hodd_k : ¬ 2 ∣ k) (hk_bound : 5 * k ≤ 6 * n) :
    3 * (∑ r ∈ (k.divisors.erase k).erase (k / k.minFac), gTerm n k r) <
      Nat.choose (n - k.minFac) (k / k.minFac - 1) := by
  set p := k.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    have : p ≠ 2 := by intro h; rw [h] at hp_dvd; exact hodd_k hp_dvd
    omega
  have hpp : p * p ≤ k := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hkp
  set q₁ := k / p
  have hq₁_mul : q₁ * p = k := Nat.div_mul_cancel hp_dvd
  have hq₁_ge_p : p ≤ q₁ := by nlinarith
  have hp5n : 5 * p ≤ n := by nlinarith
  have hq₁_ub : 5 * q₁ ≤ 2 * n := by nlinarith
  have h2q₁ : 2 * (q₁ - 1) ≤ n - p := by omega
  set tailSet := (k.divisors.erase k).erase q₁
  have hrt_bound : ∀ r ∈ tailSet, r ≤ k / (p + 2) ∧ p + 2 ≤ k / r := by
    intro r hr
    simp only [tailSet, Finset.mem_erase, Nat.mem_divisors] at hr
    obtain ⟨hrq₁, hrk, hrdvd, _⟩ := hr
    have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrdvd (by omega)
    have hkr_pos : 1 ≤ k / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) hrpos
    have hmul : (k / r) * r = k := Nat.div_mul_cancel hrdvd
    have hm_dvd : k / r ∣ k := Nat.div_dvd_of_dvd hrdvd
    have hm_ne1 : k / r ≠ 1 := by intro h; rw [h, one_mul] at hmul; exact hrk hmul
    have hm_ge_p : p ≤ k / r := Nat.minFac_le_of_dvd (by omega) hm_dvd
    have hm_ne_p : k / r ≠ p := by intro h; rw [h] at hmul; exact hrq₁ (by nlinarith)
    have hm_ne_p1 : k / r ≠ p + 1 := by
      intro h
      have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hp_odd
      have h2m : 2 ∣ k / r := ⟨t + 1, by omega⟩
      exact hodd_k (dvd_trans h2m hm_dvd)
    have hm_ge : p + 2 ≤ k / r := by omega
    have hr_le : r ≤ k / (p + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    exact ⟨hr_le, hm_ge⟩
  by_cases hrt2 : k / (p + 2) < 2
  · have hsub : tailSet ⊆ {1} := by
      intro r hr
      have h1 := (hrt_bound r hr).1
      simp only [tailSet, Finset.mem_erase, Nat.mem_divisors] at hr
      have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr.2.2.1 (by omega)
      simp only [Finset.mem_singleton]
      omega
    have hsum1 : ∑ r ∈ tailSet, gTerm n k r ≤ 1 := by
      calc ∑ r ∈ tailSet, gTerm n k r
          ≤ ∑ r ∈ ({1} : Finset ℕ), gTerm n k r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = gTerm n k 1 := Finset.sum_singleton _ _
        _ ≤ 1 := by unfold gTerm; split_ifs <;> simp
    have hch4 : 4 ≤ Nat.choose (n - p) (q₁ - 1) := by
      have hnp : 4 ≤ n - p := by omega
      calc 4 ≤ n - p := hnp
        _ = Nat.choose (n - p) 1 := (Nat.choose_one_right _).symm
        _ ≤ Nat.choose (n - p) (q₁ - 1) := choose_le_of_symm (by omega) (by omega)
    omega
  · set rt := k / (p + 2)
    have hrt_pos : 2 ≤ rt := by omega
    have hrt5 : 5 * rt ≤ k := by
      have : (p + 2) * rt ≤ k := Nat.mul_div_le k (p + 2)
      nlinarith
    have h3rt : 3 * rt ≤ n - p := by omega
    have hsub : tailSet.image (· - 1) ⊆ Finset.range rt := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
      obtain ⟨r, hr, rfl⟩ := hj
      have h1 := (hrt_bound r hr).1
      simp only [tailSet, Finset.mem_erase, Nat.mem_divisors] at hr
      have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr.2.2.1 (by omega)
      omega
    have hsum_le : ∑ r ∈ tailSet, gTerm n k r ≤ 2 * Nat.choose (n - (p + 2)) (rt - 1) := by
      have h1 : ∑ r ∈ tailSet, gTerm n k r ≤ ∑ j ∈ Finset.range rt, Nat.choose (n - (p + 2)) j := by
        calc ∑ r ∈ tailSet, gTerm n k r
            ≤ ∑ r ∈ tailSet, Nat.choose (n - (p + 2)) (r - 1) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have h2 := (hrt_bound r hr).2
              unfold gTerm
              split_ifs with hkr
              · exact Nat.choose_le_choose _ (by omega)
              · exact Nat.zero_le _
          _ = ∑ j ∈ tailSet.image (· - 1), Nat.choose (n - (p + 2)) j := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              dsimp only at hab
              simp only [Finset.mem_coe, tailSet, Finset.mem_erase, Nat.mem_divisors] at ha hb
              have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.2.2.1 (by omega)
              have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb.2.2.1 (by omega)
              omega
          _ ≤ ∑ j ∈ Finset.range rt, Nat.choose (n - (p + 2)) j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      have hrange : rt = (rt - 1) + 1 := by omega
      rw [hrange] at h1
      exact le_trans h1 (sum_choose_range_le_two_mul (by omega))
    have hrt2_q₁ : rt + 2 ≤ q₁ := by
      have h1 : (p + 2) * rt ≤ k := Nat.mul_div_le k (p + 2)
      nlinarith
    have hd := choose_diag_mul (n - p - 1) (rt - 1)
    have hsub1 : n - p - 1 + 1 = n - p := by omega
    have hsub2 : rt - 1 + 1 = rt := by omega
    rw [hsub1, hsub2] at hd
    have hstep1 : 3 * Nat.choose (n - p - 1) (rt - 1) ≤ Nat.choose (n - p) rt := by
      have : rt * (3 * Nat.choose (n - p - 1) (rt - 1)) ≤ rt * Nat.choose (n - p) rt := by
        rw [hd]
        calc rt * (3 * Nat.choose (n - p - 1) (rt - 1))
            = (3 * rt) * Nat.choose (n - p - 1) (rt - 1) := by ring
          _ ≤ (n - p) * Nat.choose (n - p - 1) (rt - 1) := Nat.mul_le_mul_right _ h3rt
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hstep2 : 2 * Nat.choose (n - p) rt < Nat.choose (n - p) (rt + 1) := by
      have hs := choose_succ_mul (n - p) rt
      have hpos : 0 < Nat.choose (n - p) rt := Nat.choose_pos (by omega)
      have hlt : 2 * (rt + 1) < n - p - rt := by omega
      have : (rt + 1) * (2 * Nat.choose (n - p) rt) < (rt + 1) * Nat.choose (n - p) (rt + 1) := by
        rw [hs]
        calc (rt + 1) * (2 * Nat.choose (n - p) rt)
            = (2 * (rt + 1)) * Nat.choose (n - p) rt := by ring
          _ < (n - p - rt) * Nat.choose (n - p) rt := Nat.mul_lt_mul_of_pos_right hlt hpos
      exact Nat.lt_of_mul_lt_mul_left this
    have htop : Nat.choose (n - (p + 2)) (rt - 1) ≤ Nat.choose (n - p - 1) (rt - 1) :=
      Nat.choose_le_choose _ (by omega)
    have hsym : Nat.choose (n - p) (rt + 1) ≤ Nat.choose (n - p) (q₁ - 1) :=
      choose_le_of_symm (by omega) (by omega)
    omega

private lemma odd_gk_le_two_thirds_gp {n k p q₁ : ℕ} (hp_prime : p.Prime) (hp3 : 3 ≤ p)
    (hpq : q₁ * p = k) (hq₁_ge_p : p ≤ q₁) (hkn : k ≤ n) (hnk_lt : n - k + 2 ≤ q₁) :
    3 * Nat.choose (n - 1) (k - 1) ≤ 2 * Nat.choose (n - p) (q₁ - 1) := by
  have hp_le_n : p ≤ n := by nlinarith
  have hp_lt_k : p < k := by nlinarith
  have hq₁_lt_k : q₁ < k := by nlinarith
  have h2q₁_le_k : 2 * q₁ ≤ k := by nlinarith
  have hpq_le_k : p + q₁ ≤ k := by nlinarith
  have hpq_eq : p * (q₁ - 1) + p = k := by
    have : p * (q₁ - 1) + p * 1 = p * q₁ := by rw [← Nat.mul_add]; congr 1; omega
    nlinarith
  rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
  have hsub0 : n - 1 - (k - 1) = n - k := by omega
  rw [hsub0]
  have hbot : p * Nat.choose (n - p) (n - k) ≤ Nat.choose (n - p) (q₁ - 1) := by
    have hs1 := choose_succ_mul (n - p) (q₁ - 2)
    have hq2 : q₁ - 2 + 1 = q₁ - 1 := by omega
    rw [hq2] at hs1
    by_cases hjeq : n - k = q₁ - 2
    · rw [hjeq]
      have hnp_ge : p * (q₁ - 1) ≤ n - p - (q₁ - 2) := by omega
      have : (q₁ - 1) * (p * Nat.choose (n - p) (q₁ - 2)) ≤
          (q₁ - 1) * Nat.choose (n - p) (q₁ - 1) := by
        rw [hs1]
        calc (q₁ - 1) * (p * Nat.choose (n - p) (q₁ - 2))
            = (p * (q₁ - 1)) * Nat.choose (n - p) (q₁ - 2) := by ring
          _ ≤ (n - p - (q₁ - 2)) * Nat.choose (n - p) (q₁ - 2) := Nat.mul_le_mul_right _ hnp_ge
      exact Nat.le_of_mul_le_mul_left this (by omega)
    · have hle : Nat.choose (n - p) (n - k) ≤ Nat.choose (n - p) (q₁ - 3) :=
        choose_le_of_symm (by omega) (by omega)
      have hpm1_mul : (p - 1) * (q₁ - 1) ≤ n - p - (q₁ - 2) := by
        have h1 : (p - 1) * (q₁ - 1) + (q₁ - 1) = p * (q₁ - 1) := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hstep1 : (p - 1) * Nat.choose (n - p) (q₁ - 2) ≤ Nat.choose (n - p) (q₁ - 1) := by
        have : (q₁ - 1) * ((p - 1) * Nat.choose (n - p) (q₁ - 2)) ≤
            (q₁ - 1) * Nat.choose (n - p) (q₁ - 1) := by
          rw [hs1]
          calc (q₁ - 1) * ((p - 1) * Nat.choose (n - p) (q₁ - 2))
              = ((p - 1) * (q₁ - 1)) * Nat.choose (n - p) (q₁ - 2) := by ring
            _ ≤ (n - p - (q₁ - 2)) * Nat.choose (n - p) (q₁ - 2) := Nat.mul_le_mul_right _ hpm1_mul
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hs0 := choose_succ_mul (n - p) (q₁ - 3)
      have hq3 : q₁ - 3 + 1 = q₁ - 2 := by omega
      rw [hq3] at hs0
      have hpm1_mul0 : (p - 1) * (q₁ - 2) ≤ n - p - (q₁ - 3) := by
        have : (p - 1) * (q₁ - 2) ≤ (p - 1) * (q₁ - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hstep0 : (p - 1) * Nat.choose (n - p) (q₁ - 3) ≤ Nat.choose (n - p) (q₁ - 2) := by
        have : (q₁ - 2) * ((p - 1) * Nat.choose (n - p) (q₁ - 3)) ≤
            (q₁ - 2) * Nat.choose (n - p) (q₁ - 2) := by
          rw [hs0]
          calc (q₁ - 2) * ((p - 1) * Nat.choose (n - p) (q₁ - 3))
              = ((p - 1) * (q₁ - 2)) * Nat.choose (n - p) (q₁ - 3) := by ring
            _ ≤ (n - p - (q₁ - 3)) * Nat.choose (n - p) (q₁ - 3) := Nat.mul_le_mul_right _ hpm1_mul0
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hp_le_sq : p ≤ (p - 1) * (p - 1) := by
        have h1 : 2 * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      calc p * Nat.choose (n - p) (n - k)
          ≤ ((p - 1) * (p - 1)) * Nat.choose (n - p) (q₁ - 3) := Nat.mul_le_mul hp_le_sq hle
        _ = (p - 1) * ((p - 1) * Nat.choose (n - p) (q₁ - 3)) := by ring
        _ ≤ (p - 1) * Nat.choose (n - p) (q₁ - 2) := Nat.mul_le_mul_left _ hstep0
        _ ≤ Nat.choose (n - p) (q₁ - 1) := hstep1
  have htop_pow : ∀ t : ℕ, t ≤ p - 1 →
      p ^ t * Nat.choose (n - p + t) (n - k) ≤ (p + 1) ^ t * Nat.choose (n - p) (n - k) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hih := ih (by omega)
      have hstep := choose_top_mul (N := n - p + (t + 1)) (j := n - k) (by omega) (by omega)
      have hsub : n - p + (t + 1) - 1 = n - p + t := by omega
      rw [hsub] at hstep
      have hratio : p * (n - p + (t + 1)) ≤ (p + 1) * (n - p + (t + 1) - (n - k)) := by
        have h1 : n - p + (t + 1) - (n - k) = k - p + t + 1 := by omega
        rw [h1]
        have hnk_mul : p * (n - k) ≤ k - 2 * p := by
          have h1' : p * (n - k) ≤ p * (q₁ - 2) := Nat.mul_le_mul_left p (by omega)
          have h2' : p * (q₁ - 2) + 2 * p = k := by
            have : p * (q₁ - 2) + p * 2 = p * q₁ := by rw [← Nat.mul_add]; congr 1; omega
            nlinarith
          omega
        have hnk_eq2 : n - p + (t + 1) = (k - p + t + 1) + (n - k) := by omega
        rw [hnk_eq2, Nat.mul_add]
        have hadd : (p + 1) * (k - p + t + 1) = p * (k - p + t + 1) + (k - p + t + 1) := by ring
        rw [hadd]
        omega
      have h1step : p * Nat.choose (n - p + (t + 1)) (n - k) ≤
          (p + 1) * Nat.choose (n - p + t) (n - k) :=
        choose_top_ratio_rev (N := n - p + (t + 1)) (j := n - k) (a := p) (b := p + 1)
          (by omega) (by omega) hratio |> fun h => by rwa [hsub] at h
      calc p ^ (t + 1) * Nat.choose (n - p + (t + 1)) (n - k)
          = p ^ t * (p * Nat.choose (n - p + (t + 1)) (n - k)) := by rw [pow_succ]; ring
        _ ≤ p ^ t * ((p + 1) * Nat.choose (n - p + t) (n - k)) := Nat.mul_le_mul_left _ h1step
        _ = (p + 1) * (p ^ t * Nat.choose (n - p + t) (n - k)) := by ring
        _ ≤ (p + 1) * ((p + 1) ^ t * Nat.choose (n - p) (n - k)) := Nat.mul_le_mul_left _ hih
        _ = (p + 1) ^ (t + 1) * Nat.choose (n - p) (n - k) := by rw [pow_succ]; ring
  have htop_p := htop_pow (p - 1) (le_refl _)
  have hsub_p : n - p + (p - 1) = n - 1 := by omega
  rw [hsub_p] at htop_p
  have hpow3 := three_mul_succ_pow_le hp_prime hp3
  have hpp_eq : p ^ p = p * p ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hp1]
    rw [pow_succ, mul_comm]
  have : p ^ p * (3 * Nat.choose (n - 1) (n - k)) ≤ p ^ p * (2 * Nat.choose (n - p) (q₁ - 1)) := by
    calc p ^ p * (3 * Nat.choose (n - 1) (n - k))
        = 3 * p * (p ^ (p - 1) * Nat.choose (n - 1) (n - k)) := by rw [hpp_eq]; ring
      _ ≤ 3 * p * ((p + 1) ^ (p - 1) * Nat.choose (n - p) (n - k)) :=
          Nat.mul_le_mul_left _ htop_p
      _ = (3 * (p + 1) ^ (p - 1)) * (p * Nat.choose (n - p) (n - k)) := by ring
      _ ≤ (2 * p ^ p) * Nat.choose (n - p) (q₁ - 1) := Nat.mul_le_mul hpow3 hbot
      _ = p ^ p * (2 * Nat.choose (n - p) (q₁ - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left this (pow_pos (by omega) _)


private lemma TFormula_ne_zero_odd_comp {n k : ℕ} (hn : 41 ≤ n) (hk2 : 2 ≤ k)
    (hkp : ¬ k.Prime) (hodd_k : ¬ 2 ∣ k) (hk_bound : 5 * k ≤ 6 * n) :
    (∑ r ∈ k.divisors, ((-1 : ℚ) ^ (r - 1)) * (gTerm n k r : ℚ)) ≠ 0 := by
  set p := k.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    have : p ≠ 2 := by intro h; rw [h] at hp_dvd; exact hodd_k hp_dvd
    omega
  have hpp : p * p ≤ k := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hkp
  set q₁ := k / p
  have hq₁_mul : q₁ * p = k := Nat.div_mul_cancel hp_dvd
  have hq₁_ge_p : p ≤ q₁ := by nlinarith
  have hq₁_dvd : q₁ ∣ k := Nat.div_dvd_of_dvd hp_dvd
  have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
  have hq₁_mem : q₁ ∈ k.divisors := Nat.mem_divisors.mpr ⟨hq₁_dvd, by omega⟩
  have hp_le_n : p ≤ n := by nlinarith
  have hgp_eq : gTerm n k q₁ = Nat.choose (n - p) (q₁ - 1) := by
    unfold gTerm
    have hdiv : k / q₁ = p := Nat.div_div_self hp_dvd (by omega)
    rw [hdiv, ite_eq_left_iff.mpr (fun h => (h hp_le_n).elim)]
  have hq₁_lt_k : q₁ < k := by nlinarith
  have hp_lt_k : p < k := by nlinarith
  have h3q₁_le_k : 3 * q₁ ≤ k := by nlinarith
  have hpq_le_k : p + q₁ ≤ k := by nlinarith
  set tailSet := (k.divisors.erase k).erase q₁
  have htail_vs_gp : 3 * (∑ r ∈ tailSet, gTerm n k r) < gTerm n k q₁ := by
    rw [hgp_eq]; exact odd_tail_vs_gp hn hk2 hkp hodd_k hk_bound
  by_cases hkn : k ≤ n
  · have hgk_eq : gTerm n k k = Nat.choose (n - 1) (k - 1) := by
      unfold gTerm; rw [Nat.div_self (by omega), ite_eq_left_iff.mpr (fun h => (h (by omega : 1 ≤ n)).elim)]
    by_cases hnk_ge : q₁ ≤ n - k
    · apply sum_ne_zero_of_dominant hk_mem
      have hsplit : ∑ r ∈ k.divisors.erase k, gTerm n k r =
          gTerm n k q₁ + ∑ r ∈ tailSet, gTerm n k r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hq₁_mem⟩)]
      rw [hsplit]
      have hgk_big : 2 * gTerm n k q₁ ≤ gTerm n k k := by
        rw [hgp_eq, hgk_eq]
        have hsym : Nat.choose (n - 1) q₁ ≤ Nat.choose (n - 1) (k - 1) :=
          choose_le_of_symm (by omega) (by omega)
        have htop : Nat.choose (n - p + 1) q₁ ≤ Nat.choose (n - 1) q₁ :=
          Nat.choose_le_choose _ (by omega)
        have hd := choose_diag_mul (n - p) (q₁ - 1)
        have hsub : q₁ - 1 + 1 = q₁ := by omega
        rw [hsub] at hd
        have h2q : 2 * q₁ ≤ n - p + 1 := by
          have : 5 * q₁ ≤ 2 * n := by nlinarith
          have : 4 * p ≤ n := by nlinarith
          omega
        have : q₁ * (2 * Nat.choose (n - p) (q₁ - 1)) ≤ q₁ * Nat.choose (n - p + 1) q₁ := by
          rw [hd]
          calc q₁ * (2 * Nat.choose (n - p) (q₁ - 1))
              = (2 * q₁) * Nat.choose (n - p) (q₁ - 1) := by ring
            _ ≤ (n - p + 1) * Nat.choose (n - p) (q₁ - 1) := Nat.mul_le_mul_right _ h2q
        have hle := Nat.le_of_mul_le_mul_left this (by omega)
        omega
      omega
    · by_cases hnk_eq : n - k = q₁ - 1
      · apply sum_ne_zero_of_dominant hk_mem
        have hsplit : ∑ r ∈ k.divisors.erase k, gTerm n k r =
            gTerm n k q₁ + ∑ r ∈ tailSet, gTerm n k r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hq₁_mem⟩)]
        rw [hsplit]
        have hpascal : ∀ t : ℕ, Nat.choose (n - p) (q₁ - 1) + t * Nat.choose (n - p) (q₁ - 2) ≤
            Nat.choose (n - p + t) (q₁ - 1) := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have hq2 : q₁ - 1 = (q₁ - 2) + 1 := by omega
            have hstep : Nat.choose (n - p + (t + 1)) (q₁ - 1) =
                Nat.choose (n - p + t) (q₁ - 2) + Nat.choose (n - p + t) (q₁ - 1) := by
              rw [← Nat.add_assoc, hq2, Nat.choose_succ_succ, add_comm]
            have hmono : Nat.choose (n - p) (q₁ - 2) ≤ Nat.choose (n - p + t) (q₁ - 2) :=
              Nat.choose_le_choose _ (by omega)
            rw [hstep, Nat.succ_mul]
            omega
        have hp_app := hpascal (p - 1)
        have hsub : n - p + (p - 1) = n - 1 := by omega
        rw [hsub] at hp_app
        have hs := choose_succ_mul (n - p) (q₁ - 2)
        have hq2 : q₁ - 2 + 1 = q₁ - 1 := by omega
        rw [hq2] at hs
        have h3ge : n - p - (q₁ - 2) ≤ 3 * (p - 1) * (q₁ - 1) := by
          set P := p - 1
          set Q := q₁ - 1
          have hpP : p = P + 1 := by omega
          have hqQ : q₁ = Q + 1 := by omega
          have hkPQ : k = (Q + 1) * (P + 1) := by rw [← hq₁_mul, hpP, hqQ]
          have hP2 : 2 ≤ P := by omega
          have hQ2 : 2 ≤ Q := by omega
          have hPQ1 : 2 * Q ≤ P * Q := Nat.mul_le_mul_right Q hP2
          have hPQ2 : 2 * P ≤ P * Q := by
            rw [mul_comm P Q]; exact Nat.mul_le_mul_right P hQ2
          have hk_exp : k = P * Q + P + Q + 1 := by rw [hkPQ]; ring
          have hn_le : n ≤ P * Q + P + 2 * Q + 1 := by omega
          have hstep : P * Q + P + 2 * Q + 1 ≤ 3 * P * Q := by
            have : 3 * P * Q = P * Q + P * Q + P * Q := by ring
            omega
          omega
        have hdiff : Nat.choose (n - p) (q₁ - 1) ≤ 3 * ((p - 1) * Nat.choose (n - p) (q₁ - 2)) := by
          have hpos_den : 0 < n - p - (q₁ - 2) := by
            have : p < k := by nlinarith
            omega
          have hmul : (n - p - (q₁ - 2)) * Nat.choose (n - p) (q₁ - 1) ≤
              (n - p - (q₁ - 2)) * (3 * ((p - 1) * Nat.choose (n - p) (q₁ - 2))) := by
            calc (n - p - (q₁ - 2)) * Nat.choose (n - p) (q₁ - 1)
                ≤ (3 * (p - 1) * (q₁ - 1)) * Nat.choose (n - p) (q₁ - 1) :=
                  Nat.mul_le_mul_right _ h3ge
              _ = 3 * (p - 1) * ((q₁ - 1) * Nat.choose (n - p) (q₁ - 1)) := by ring
              _ = 3 * (p - 1) * ((n - p - (q₁ - 2)) * Nat.choose (n - p) (q₁ - 2)) := by rw [hs]
              _ = (n - p - (q₁ - 2)) * (3 * ((p - 1) * Nat.choose (n - p) (q₁ - 2))) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hpos_den
        have hgk_sym : gTerm n k k = Nat.choose (n - 1) (q₁ - 1) := by
          rw [hgk_eq, ← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
          congr 1; omega
        rw [hgk_sym, hgp_eq] at *
        omega
      · apply sum_ne_zero_of_dominant hq₁_mem
        have hsplit : ∑ r ∈ k.divisors.erase q₁, gTerm n k r =
            gTerm n k k + ∑ r ∈ (k.divisors.erase q₁).erase k, gTerm n k r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hk_mem⟩)]
        rw [hsplit]
        have htail_eq : (k.divisors.erase q₁).erase k = tailSet := by
          ext r; simp only [tailSet, Finset.mem_erase]; tauto
        rw [htail_eq]
        have hgk_23 : 3 * gTerm n k k ≤ 2 * gTerm n k q₁ := by
          rw [hgk_eq, hgp_eq]
          exact odd_gk_le_two_thirds_gp hp_prime hp3 hq₁_mul hq₁_ge_p hkn (by omega)
        omega
  · apply sum_ne_zero_of_dominant hq₁_mem
    have hq₁_lt_k : q₁ < k := by nlinarith
    have hgk0 : gTerm n k k = 0 := by
      unfold gTerm; rw [Nat.div_self (by omega), ite_eq_left_iff.mpr (fun h => (h (by omega : 1 ≤ n)).elim)]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hsplit : ∑ r ∈ k.divisors.erase q₁, gTerm n k r =
        gTerm n k k + ∑ r ∈ (k.divisors.erase q₁).erase k, gTerm n k r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hk_mem⟩)]
    rw [hsplit, hgk0, zero_add]
    have htail_eq : (k.divisors.erase q₁).erase k = tailSet := by
      ext r; simp only [tailSet, Finset.mem_erase]; tauto
    rw [htail_eq]
    omega


private lemma TFormula_ne_zero_of_le_six_fifths {n k : ℕ} (hn : 41 ≤ n) (hk1 : 1 ≤ k)
    (hk_bound : 5 * k ≤ 6 * n) (hk_comp : k ≤ n ∨ ¬ k.Prime) :
    TFormula n k ≠ 0 := by
  rw [TFormula_eq_sum_divisors hk1]
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    simp [gTerm, show 1 ≤ n by omega]
  by_cases hkp : k.Prime
  · have hkn : k ≤ n := hk_comp.resolve_right (not_not.mpr hkp)
    have hdivs : k.divisors = {1, k} := hkp.divisors
    rw [hdivs, Finset.sum_pair (by omega : (1 : ℕ) ≠ k)]
    simp only [Nat.sub_self, pow_zero, one_mul, gTerm, Nat.div_one, Nat.div_self (by omega : 0 < k),
      hkn, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one]
    have h1n : 1 ≤ n := by omega
    simp only [h1n, ↓reduceIte]
    by_cases hkeqn : k = n
    · subst hkeqn
      have hodd : Odd k := hkp.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hodd
      have hpow : (-1 : ℚ) ^ (k - 1) = 1 := by
        have : k - 1 = 2 * t := by omega
        rw [this, pow_mul]
        norm_num
      rw [hpow, Nat.choose_self]
      norm_num
    · have hch : 2 ≤ Nat.choose (n - 1) (k - 1) := by
        have h1 : 1 ≤ k - 1 := by have := hkp.two_le; omega
        have h2 : k - 1 ≤ n - 2 := by omega
        calc 2 ≤ n - 1 := by omega
          _ = Nat.choose (n - 1) 1 := (Nat.choose_one_right _).symm
          _ ≤ Nat.choose (n - 1) (k - 1) := choose_le_of_symm h1 (by omega)
      intro hzero
      have habs : (Nat.choose (n - 1) (k - 1) : ℚ) = 1 := by
        have h1 : ((-1 : ℚ) ^ (k - 1)) * (Nat.choose (n - 1) (k - 1) : ℚ) = -1 := by linarith
        have := congrArg abs h1
        simpa [abs_mul, abs_pow] using this
      have : Nat.choose (n - 1) (k - 1) = 1 := by exact_mod_cast habs
      omega
  · by_cases h2dvd : 2 ∣ k
    · have hk4 : 4 ≤ k := by
        have : k ≠ 2 := by intro h; subst h; exact hkp (by norm_num)
        have : k ≠ 3 := by intro h; subst h; exact hkp (by norm_num)
        omega
      exact TFormula_ne_zero_even hn hk4 h2dvd hk_bound
    · exact TFormula_ne_zero_odd_comp hn (by omega) hkp h2dvd hk_bound








private def isLadder : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (5 * b ≤ 6 * a) && isLadder (b :: t)

private lemma exists_prime_of_ladder {L : List ℕ} (hL : L ≠ [])
    (hprime : ∀ p ∈ L, p.Prime)
    (hstep : isLadder L = true)
    {n : ℕ} (hlo : 5 * L.head hL ≤ 6 * n) (hhi : n < L.getLast hL) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons a t ih =>
    by_cases hna : n < a
    · exact ⟨a, hprime a (by simp), hna, hlo⟩
    · cases t with
      | nil =>
        simp at hhi
        omega
      | cons b t' =>
        simp only [isLadder, Bool.and_eq_true, decide_eq_true_eq] at hstep
        have hstep_ab : 5 * b ≤ 6 * a := hstep.1
        have hstep_t : isLadder (b :: t') = true := hstep.2
        have hprime_t : ∀ p ∈ (b :: t'), p.Prime := fun p hp => hprime p (List.mem_cons_of_mem a hp)
        have hlo_b : 5 * (b :: t').head (List.cons_ne_nil b t') ≤ 6 * n := by
          simp only [List.head_cons]
          omega
        have hhi_b : n < (b :: t').getLast (List.cons_ne_nil b t') := by
          simpa using hhi
        exact ih (List.cons_ne_nil b t') hprime_t hstep_t hlo_b hhi_b

private def primeLadder : List ℕ :=
  [43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409,
   487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159,
   4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727,
   36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989,
   227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081,
   1176089, 1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009,
   5056781]

private lemma primeLadder_primes : ∀ p ∈ primeLadder, p.Prime := by
  intro p hp
  simp only [primeLadder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma primeLadder_chain : isLadder primeLadder = true := by
  decide

private lemma exists_prime_six_fifths_small {n : ℕ} (hn1 : 41 ≤ n) (hn2 : n ≤ 5000000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  apply exists_prime_of_ladder (L := primeLadder) (by decide) primeLadder_primes primeLadder_chain
  · simp [primeLadder]; omega
  · simp [primeLadder]; omega



private noncomputable def T_log (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (k : ℝ)

private noncomputable def U_cheb (x : ℝ) : ℝ :=
  T_log x - T_log (x / 2) - T_log (x / 3) - T_log (x / 5) + T_log (x / 30)

private def c_30 (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
      (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

private def S_30 (M : ℕ) : ℤ :=
  (M : ℤ) - (M / 2 : ℕ) - (M / 3 : ℕ) - (M / 5 : ℕ) + (M / 30 : ℕ)

private lemma S_30_zero : S_30 0 = 0 := by decide

private lemma S_30_succ (m : ℕ) : S_30 (m + 1) - S_30 m = c_30 (m + 1) := by
  unfold S_30 c_30
  have hdiv : ∀ d : ℕ, 0 < d →
      (((m + 1) / d : ℕ) : ℤ) - ((m / d : ℕ) : ℤ) = if d ∣ m + 1 then 1 else 0 := by
    intro d hd
    by_cases h : d ∣ m + 1
    · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
      obtain ⟨q, hq⟩ := h
      have hq1 : 1 ≤ q := by nlinarith
      have h1 : (m + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
      have h2 : m / d = q - 1 := by
        have hm : m = d * (q - 1) + (d - 1) := by
          have : d * (q - 1) + d = d * q := by rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hm, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
      rw [h1, h2]; omega
    · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
      have hmod : (m + 1) % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      have h1 : (m + 1) / d = m / d := by
        have hm1 := Nat.div_add_mod m d
        have hm2 := Nat.div_add_mod (m + 1) d
        have hlt1 : m % d < d := Nat.mod_lt m hd
        have hlt2 : (m + 1) % d < d := Nat.mod_lt (m + 1) hd
        have hlt3 : m % d + 1 < d := by
          by_contra hge
          have heq : m % d + 1 = d := by omega
          have : d ∣ m + 1 := ⟨m / d + 1, by linarith⟩
          exact h this
        have : m + 1 = d * (m / d) + (m % d + 1) := by omega
        rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt3, add_zero]
      rw [h1]; ring
  have h2 := hdiv 2 (by norm_num)
  have h3 := hdiv 3 (by norm_num)
  have h5 := hdiv 5 (by norm_num)
  have h30 := hdiv 30 (by norm_num)
  omega

private lemma S_30_bounds (M : ℕ) : 0 ≤ S_30 M ∧ S_30 M ≤ 1 := by
  unfold S_30
  omega

private lemma S_30_vals :
    S_30 1 = 1 ∧ S_30 2 = 1 ∧ S_30 3 = 1 ∧ S_30 4 = 1 ∧ S_30 5 = 1 ∧
    S_30 6 = 0 ∧ S_30 7 = 1 ∧ S_30 8 = 1 ∧ S_30 9 = 1 ∧ S_30 10 = 0 := by
  decide

private lemma T_log_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T_log x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / (m : ℝ)) := by
  unfold T_log
  have hlog : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (k : ℝ) = ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d := fun k _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  rw [Finset.sum_congr rfl hlog]
  have hpsi : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
      Chebyshev.psi (x / (m : ℝ)) = ∑ d ∈ Finset.Icc 1 (⌊x⌋₊ / m), ArithmeticFunction.vonMangoldt d := by
    intro m hm
    rw [Chebyshev.psi_eq_sum_Icc]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      positivity
    have hfl : ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
      apply Nat.floor_eq_iff (div_nonneg hx (le_of_lt hm_pos)) |>.mpr
      constructor
      · rw [le_div_iff₀ hm_pos]
        have h1 : (⌊x⌋₊ / m * m : ℕ) ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ m
        have h2 : ((⌊x⌋₊ / m * m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
        have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
        push_cast at h2; linarith
      · rw [div_lt_iff₀ hm_pos]
        have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
        have h1 : ⌊x⌋₊ < (⌊x⌋₊ / m + 1) * m := by
          have := Nat.div_add_mod ⌊x⌋₊ m
          have := Nat.mod_lt ⌊x⌋₊ hm1
          nlinarith
        have h2 : (⌊x⌋₊ + 1 : ℕ) ≤ (⌊x⌋₊ / m + 1) * m := h1
        have h3 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (((⌊x⌋₊ / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast h2
        have h4 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        push_cast at h3; linarith
    rw [hfl]
    have h0 : Finset.Icc 0 (⌊x⌋₊ / m) = insert 0 (Finset.Icc 1 (⌊x⌋₊ / m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [Finset.sum_congr rfl hpsi]
  
  rw [← Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun k => k.divisors) (fun p => ArithmeticFunction.vonMangoldt p.2),
      ← Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun m => Finset.Icc 1 (⌊x⌋₊ / m)) (fun p => ArithmeticFunction.vonMangoldt p.2)]
  refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkx⟩, ⟨hd_dvd, hk0⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    refine ⟨⟨hkd_pos, le_trans (Nat.div_le_self k d) hkx⟩, ⟨hd_pos, ?_⟩⟩
    rw [Nat.le_div_iff_mul_le hkd_pos, Nat.mul_div_cancel' hd_dvd]
    exact hkx
  · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hq, hd⟩
    subst hd
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have hk1 : k₁ = d₁ * (k₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
    have hk2 : k₂ = d₁ * (k₂ / d₁) := (Nat.mul_div_cancel' hp₂.2.1).symm
    rw [hq] at hk1
    ext <;> [exact hk1.trans hk2.symm; rfl]
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hm1, hmx⟩, ⟨hd1, hdm⟩⟩
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hdm_le : d * m ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le (by omega)).mp hdm
      refine ⟨⟨by nlinarith, hdm_le⟩, ⟨dvd_mul_right d m, by nlinarith⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Nat.mul_div_cancel_left m (by omega), trivial⟩
  · intro ⟨k, d⟩ _; rfl

private lemma T_log_div_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T_log (x / (d : ℝ)) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, if d ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [T_log_eq_sum_psi (div_nonneg hx (le_of_lt hd_pos))]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun q _ => d * q) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_Icc, Finset.mem_filter] at hq ⊢
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d q⟩
    have hq_le : (q : ℝ) ≤ x / (d : ℝ) := le_trans (Nat.cast_le.mpr hq.2) (Nat.floor_le (div_nonneg hx (le_of_lt hd_pos)))
    have hmul : ((d * q : ℕ) : ℝ) ≤ x := by push_cast; rwa [le_div_iff₀ hd_pos, mul_comm] at hq_le
    exact Nat.le_floor hmul
  · intro q₁ _ q₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmx⟩, ⟨q, hq⟩⟩
    refine ⟨q, ?_, hq.symm⟩
    simp only [Finset.mem_Icc]
    refine ⟨by nlinarith, ?_⟩
    apply Nat.le_floor
    rw [le_div_iff₀ hd_pos]
    have : ((d * q : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast (hq ▸ hmx)) (Nat.floor_le hx)
    push_cast at this; linarith
  · intro q _
    rw [div_div]; push_cast; rfl

private lemma U_cheb_eq_sum_S30 {x : ℝ} (hx : 0 ≤ x) :
    U_cheb x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
      (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
  unfold U_cheb
  have h2 := T_log_div_eq_sum_psi hx (d := 2) (by norm_num); norm_num at h2
  have h3 := T_log_div_eq_sum_psi hx (d := 3) (by norm_num); norm_num at h3
  have h5 := T_log_div_eq_sum_psi hx (d := 5) (by norm_num); norm_num at h5
  have h30 := T_log_div_eq_sum_psi hx (d := 30) (by norm_num); norm_num at h30
  rw [T_log_eq_sum_psi hx, h2, h3, h5, h30]
  
  have hcomb :
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / (m : ℝ))
      - ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (if 2 ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0)
      - ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (if 3 ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0)
      - ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (if 5 ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0)
      + ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (if 30 ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0)
      = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (c_30 m : ℝ) * Chebyshev.psi (x / (m : ℝ)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold c_30
    split_ifs <;> push_cast <;> ring
  rw [hcomb]
  
  have hab : ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, (c_30 m : ℝ) * Chebyshev.psi (x / (m : ℝ)) =
        (∑ m ∈ Finset.Icc 1 N, (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)))) +
        (S_30 N : ℝ) * Chebyshev.psi (x / ((N + 1 : ℕ) : ℝ)) := by
    intro N
    induction N with
    | zero => simp [S_30_zero]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
      have hdiff : (c_30 (N + 1) : ℝ) = (S_30 (N + 1) : ℝ) - (S_30 N : ℝ) := by
        exact_mod_cast (S_30_succ N).symm
      rw [hdiff]; ring
  rw [hab ⌊x⌋₊]
  have hzero : Chebyshev.psi (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    push_cast; linarith
  rw [hzero, mul_zero, add_zero]

private lemma psi_div_mono_step {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) := by
    apply div_le_div_of_nonneg_left hx hm_pos
    exact_mod_cast Nat.le_succ m
  linarith [Chebyshev.psi_mono hle]

private lemma U_cheb_le_psi {x : ℝ} (hx : 0 ≤ x) : U_cheb x ≤ Chebyshev.psi x := by
  rw [U_cheb_eq_sum_S30 hx]
  calc ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)))
      ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, 1 * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hS : (S_30 m : ℝ) ≤ 1 := by exact_mod_cast (S_30_bounds m).2
        exact mul_le_mul_of_nonneg_right hS (psi_div_mono_step hx m (Finset.mem_Icc.mp hm).1)
    _ = Chebyshev.psi x := by
        simp only [one_mul]
        have htel : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
            Chebyshev.psi x - Chebyshev.psi (x / ((N + 1 : ℕ) : ℝ)) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
            ring
        rw [htel ⌊x⌋₊]
        have hzero : Chebyshev.psi (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
          apply Chebyshev.psi_eq_zero_of_lt_two
          have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          have hpos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
          rw [div_lt_iff₀ hpos]; push_cast; linarith
        rw [hzero, sub_zero]

private lemma psi_sub_psi_div_six_le_U {x : ℝ} (hx : 10 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ U_cheb x := by
  rw [U_cheb_eq_sum_S30 (by linarith)]
  have hsub : Finset.Icc 1 5 ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro m hm; simp only [Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1, le_trans hm.2 (Nat.le_floor (by norm_num; linarith))⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)))) hsub (fun m hm _ => by
    have hS : (0 : ℝ) ≤ (S_30 m : ℝ) := by exact_mod_cast (S_30_bounds m).1
    exact mul_nonneg hS (psi_div_mono_step (by linarith) m (Finset.mem_Icc.mp hm).1))
  have heval : ∑ m ∈ Finset.Icc 1 5, (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) := by
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 5),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
        Finset.Icc_self, Finset.sum_singleton]
    rcases S_30_vals with ⟨h1, h2, h3, h4, h5', _, _, _, _, _⟩
    rw [h1, h2, h3, h4, h5']
    push_cast; norm_num
  linarith

private lemma psi_refined_le_U {x : ℝ} (hx : 10 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) ≤ U_cheb x := by
  rw [U_cheb_eq_sum_S30 (by linarith)]
  have hsub : Finset.Icc 1 9 ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro m hm; simp only [Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1, le_trans hm.2 (Nat.le_floor (by norm_num; linarith))⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)))) hsub (fun m hm _ => by
    have hS : (0 : ℝ) ≤ (S_30 m : ℝ) := by exact_mod_cast (S_30_bounds m).1
    exact mul_nonneg hS (psi_div_mono_step (by linarith) m (Finset.mem_Icc.mp hm).1))
  have heval : ∑ m ∈ Finset.Icc 1 9, (S_30 m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) := by
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 9),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 8),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 7),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 6),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 5),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
        Finset.Icc_self, Finset.sum_singleton]
    rcases S_30_vals with ⟨h1, h2, h3, h4, h5', h6, h7, h8, h9', _⟩
    rw [h1, h2, h3, h4, h5', h6, h7, h8, h9']
    push_cast; norm_num; ring
  linarith



private noncomputable def f_stirl (t : ℝ) : ℝ := t * Real.log t - t

private lemma f_stirl_sub_bounds {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * Real.log a ≤ f_stirl b - f_stirl a ∧
    f_stirl b - f_stirl a ≤ (b - a) * Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog_ba : Real.log (b / a) = Real.log b - Real.log a :=
    Real.log_div (ne_of_gt hb0) (ne_of_gt ha0)
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have hlog_ab : Real.log (a / b) = Real.log a - Real.log b :=
    Real.log_div (ne_of_gt ha0) (ne_of_gt hb0)
  have hmul1 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left (hlog_ba ▸ h1) (le_of_lt ha0)
    have hr : a * (b / a - 1) = b - a := by field_simp
    linarith
  have hmul2 : b - a ≤ b * (Real.log b - Real.log a) := by
    have := mul_le_mul_of_nonneg_left (hlog_ab ▸ h2) (le_of_lt hb0)
    have hr : b * (a / b - 1) = a - b := by field_simp
    linarith
  unfold f_stirl
  constructor <;> linarith

private lemma T_log_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    f_stirl (n : ℝ) + 1 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ∧
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤ f_stirl ((n + 1 : ℕ) : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one,
        f_stirl, mul_zero, zero_sub]
      constructor
      · linarith
      · have h2 : (1 : ℝ) ≤ 2 := by norm_num
        have hb := (f_stirl_sub_bounds (a := 1) (b := 2) le_rfl h2).1
        simp only [f_stirl, Real.log_one, mul_zero, zero_sub] at hb
        push_cast; linarith
    · have hm1 : 1 ≤ m := by omega
      rcases ih hm1 with ⟨ih_lo, ih_hi⟩
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hstep_lo := (f_stirl_sub_bounds hm_r (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))).2
      have hstep_hi := (f_stirl_sub_bounds (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        (by push_cast; linarith : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ))).1
      have hdiff1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      have hdiff2 : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [hdiff1, one_mul] at hstep_lo
      rw [hdiff2, one_mul] at hstep_hi
      constructor <;> linarith

private lemma T_log_bounds {x : ℝ} (hx : 1 ≤ x) :
    f_stirl x - Real.log x + 1 ≤ T_log x ∧ T_log x ≤ f_stirl x + Real.log (x + 1) + 1 := by
  unfold T_log
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  rcases T_log_nat_bounds ⌊x⌋₊ hfl1 with ⟨hlo, hhi⟩
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfl_ge1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl1
  have hb1 := (f_stirl_sub_bounds hfl_ge1 hfl_le).2
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hdx1 : (x - (⌊x⌋₊ : ℝ)) * Real.log x ≤ Real.log x := by nlinarith
  have hb2 := (f_stirl_sub_bounds hx (by push_cast; linarith : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ))).2
  have hlog_le : Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (x + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  have hlog1_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hdx2 : (((⌊x⌋₊ + 1 : ℕ) : ℝ) - x) * Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (x + 1) := by
    have hnn : 0 ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) - x := by push_cast; linarith
    have hle1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) - x ≤ 1 := by push_cast; linarith
    calc (((⌊x⌋₊ + 1 : ℕ) : ℝ) - x) * Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ)
        ≤ (((⌊x⌋₊ + 1 : ℕ) : ℝ) - x) * Real.log (x + 1) := mul_le_mul_of_nonneg_left hlog_le hnn
      _ ≤ 1 * Real.log (x + 1) := mul_le_mul_of_nonneg_right hle1 hlog1_nn
      _ = Real.log (x + 1) := one_mul _
  constructor <;> linarith

private noncomputable def A_cheb : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma A_cheb_eq_pos_comb :
    A_cheb = (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by
  unfold A_cheb
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  rw [h30]; ring

private lemma A_cheb_ge_nine_tenths : (9 / 10 : ℝ) ≤ A_cheb := by
  rw [A_cheb_eq_pos_comb]
  have h2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  
  
  
  
  have h3 : (11 / 7 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have hpow : (2 : ℝ) ^ 11 ≤ (3 : ℝ) ^ 7 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have h5 : (23 / 10 : ℝ) * Real.log 2 ≤ Real.log 5 := by
    have hpow : (2 : ℝ) ^ 23 ≤ (5 : ℝ) ^ 10 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have h2' : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

private lemma f_stirl_cheb_id {x : ℝ} (hx : 0 < x) :
    f_stirl x - f_stirl (x / 2) - f_stirl (x / 3) - f_stirl (x / 5) + f_stirl (x / 30) =
      A_cheb * x := by
  unfold f_stirl A_cheb
  rw [Real.log_div (ne_of_gt hx) (by norm_num),
      Real.log_div (ne_of_gt hx) (by norm_num),
      Real.log_div (ne_of_gt hx) (by norm_num),
      Real.log_div (ne_of_gt hx) (by norm_num)]
  ring

private lemma U_cheb_bounds {x : ℝ} (hx : 30 ≤ x) :
    A_cheb * x - 5 * Real.log (x + 1) - 1 ≤ U_cheb x ∧
    U_cheb x ≤ A_cheb * x + 5 * Real.log (x + 1) + 2 := by
  unfold U_cheb
  rcases T_log_bounds (by linarith : (1 : ℝ) ≤ x) with ⟨h1l, h1u⟩
  rcases T_log_bounds (by linarith : (1 : ℝ) ≤ x / 2) with ⟨h2l, h2u⟩
  rcases T_log_bounds (by linarith : (1 : ℝ) ≤ x / 3) with ⟨h3l, h3u⟩
  rcases T_log_bounds (by linarith : (1 : ℝ) ≤ x / 5) with ⟨h5l, h5u⟩
  rcases T_log_bounds (by linarith : (1 : ℝ) ≤ x / 30) with ⟨h30l, h30u⟩
  have hid := f_stirl_cheb_id (by linarith : (0 : ℝ) < x)
  have hlog_le : ∀ y : ℝ, 1 ≤ y → y ≤ x + 1 → Real.log y ≤ Real.log (x + 1) := fun y hy1 hy2 =>
    Real.log_le_log (by linarith) hy2
  have hl1 : Real.log x ≤ Real.log (x + 1) := hlog_le x (by linarith) (by linarith)
  have hl2 : Real.log (x / 2) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl2p : Real.log (x / 2 + 1) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl3p : Real.log (x / 3 + 1) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl5p : Real.log (x / 5 + 1) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  have hl30p : Real.log (x / 30 + 1) ≤ Real.log (x + 1) := hlog_le _ (by linarith) (by linarith)
  constructor <;> linarith



private lemma psi_le_180_of_lt_30 {x : ℝ} (hx0 : 0 ≤ x) (hx30 : x < 30) : Chebyshev.psi x ≤ 180 := by
  have h1 : Chebyshev.psi x ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx0
  have h4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast; linarith
  nlinarith

private lemma psi_lower_ge30 {x : ℝ} (hx : 30 ≤ x) :
    A_cheb * x - 5 * Real.log (x + 1) - 1 ≤ Chebyshev.psi x :=
  le_trans (U_cheb_bounds hx).1 (U_cheb_le_psi (by linarith))

private lemma psi_lower_all {x : ℝ} (hx : 1 ≤ x) :
    A_cheb * x - 5 * Real.log (x + 1) - 35 ≤ Chebyshev.psi x := by
  by_cases h30 : 30 ≤ x
  · linarith [psi_lower_ge30 h30]
  · have hA : A_cheb ≤ 1 := by
      rw [A_cheb_eq_pos_comb]
      have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
      have h3 : Real.log 3 ≤ 12 / 10 := by
        have hpow : (3 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 16 := by norm_num
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog; linarith
      have h5 : Real.log 5 ≤ 17 / 10 := by
        have hpow : (5 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 7 := by norm_num
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog; linarith
      linarith
    have hlog_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    nlinarith

private lemma log_six_pos : (0 : ℝ) < Real.log 6 :=
  Real.log_pos (by norm_num)

private lemma psi_coarse_upper {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (6 / 5 : ℝ) * A_cheb * x +
      (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180 := by
  
  suffices h : ∀ N : ℕ, ∀ x : ℝ, 1 ≤ x → ⌊x⌋₊ ≤ N →
      Chebyshev.psi x ≤ (6 / 5 : ℝ) * A_cheb * x +
        (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx hfl
    by_cases h30 : x < 30
    · have h180 := psi_le_180_of_lt_30 (by linarith) h30
      have hA_nn : 0 ≤ A_cheb := by linarith [A_cheb_ge_nine_tenths]
      have hlog1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
      have hdiv_nn : 0 ≤ Real.log x / Real.log 6 := div_nonneg hlogx (le_of_lt log_six_pos)
      nlinarith
    · push Not at h30
      have hstep : Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ A_cheb * x + 5 * Real.log (x + 1) + 2 :=
        le_trans (psi_sub_psi_div_six_le_U (by linarith)) (U_cheb_bounds h30).2
      have hfl6_lt : ⌊x / 6⌋₊ < N := by
        have h1 : ⌊x / 6⌋₊ < ⌊x⌋₊ := by
          have : (⌊x / 6⌋₊ : ℝ) ≤ x / 6 := Nat.floor_le (by linarith)
          have : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          have : (⌊x / 6⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
          exact_mod_cast this
        omega
      have hih := ih ⌊x / 6⌋₊ hfl6_lt (x / 6) (by linarith) le_rfl
      have hlog6 : Real.log (x / 6) / Real.log 6 + 1 = Real.log x / Real.log 6 := by
        rw [Real.log_div (by linarith) (by norm_num), sub_div, div_self (ne_of_gt log_six_pos)]
        ring
      have hlog_mono : Real.log (x / 6 + 1) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hdiv_nn : 0 ≤ Real.log x / Real.log 6 :=
        div_nonneg (Real.log_nonneg hx) (le_of_lt log_six_pos)
      rw [hlog6] at hih
      nlinarith

private lemma psi_refined_upper {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (1026 / 875 : ℝ) * A_cheb * x +
      (Real.log x / Real.log 6 + 1) *
        (10 * Real.log (x + 1) + 37 +
         (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180) + 180 := by
  suffices h : ∀ N : ℕ, ∀ x : ℝ, 1 ≤ x → ⌊x⌋₊ ≤ N →
      Chebyshev.psi x ≤ (1026 / 875 : ℝ) * A_cheb * x +
        (Real.log x / Real.log 6 + 1) *
          (10 * Real.log (x + 1) + 37 +
           (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180) + 180 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx hfl
    by_cases h30 : x < 30
    · have h180 := psi_le_180_of_lt_30 (by linarith) h30
      have hA_nn : 0 ≤ A_cheb := by linarith [A_cheb_ge_nine_tenths]
      have hlog1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      have hdiv_nn : 0 ≤ Real.log x / Real.log 6 :=
        div_nonneg (Real.log_nonneg hx) (le_of_lt log_six_pos)
      have hprod1 : 0 ≤ (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hprod2 : 0 ≤ (Real.log x / Real.log 6 + 1) *
          (10 * Real.log (x + 1) + 37 + (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · push Not at h30
      have hU := psi_refined_le_U (by linarith : 10 ≤ x)
      have hU_hi := (U_cheb_bounds h30).2
      have h7 := psi_lower_all (by linarith : (1 : ℝ) ≤ x / 7)
      have h10 := psi_coarse_upper (by linarith : (1 : ℝ) ≤ x / 10)
      have hlog7 : Real.log (x / 7 + 1) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog10 : Real.log (x / 10 + 1) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog10x : Real.log (x / 10) / Real.log 6 + 1 ≤ Real.log x / Real.log 6 + 1 := by
        have : Real.log (x / 10) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
        have := div_le_div_of_nonneg_right this (le_of_lt log_six_pos)
        linarith
      have hlog1_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      have hK10_nn : 0 ≤ Real.log (x / 10) / Real.log 6 + 1 := by
        have : 0 ≤ Real.log (x / 10) := Real.log_nonneg (by linarith)
        have := div_nonneg this (le_of_lt log_six_pos)
        linarith
      have h10_simp : Chebyshev.psi (x / 10) ≤ (6 / 5 : ℝ) * A_cheb * (x / 10) +
          (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180 := by
        have hmul : (5 * Real.log (x / 10 + 1) + 2) * (Real.log (x / 10) / Real.log 6 + 1) ≤
            (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) := by
          apply mul_le_mul (by linarith) hlog10x hK10_nn (by linarith)
        linarith
      have hstep : Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ (171 / 175 : ℝ) * A_cheb * x +
          (10 * Real.log (x + 1) + 37 +
           (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180) := by
        linarith
      have hfl6_lt : ⌊x / 6⌋₊ < N := by
        have h1 : ⌊x / 6⌋₊ < ⌊x⌋₊ := by
          have : (⌊x / 6⌋₊ : ℝ) ≤ x / 6 := Nat.floor_le (by linarith)
          have : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          have : (⌊x / 6⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
          exact_mod_cast this
        omega
      have hih := ih ⌊x / 6⌋₊ hfl6_lt (x / 6) (by linarith) le_rfl
      have hlog6 : Real.log (x / 6) / Real.log 6 + 1 = Real.log x / Real.log 6 := by
        rw [Real.log_div (by linarith) (by norm_num), sub_div, div_self (ne_of_gt log_six_pos)]
        ring
      have hlog6p : Real.log (x / 6 + 1) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hK_nn : 0 ≤ Real.log x / Real.log 6 :=
        div_nonneg (Real.log_nonneg hx) (le_of_lt log_six_pos)
      rw [hlog6] at hih
      have hB_le :
          10 * Real.log (x / 6 + 1) + 37 + (5 * Real.log (x / 6 + 1) + 2) * (Real.log x / Real.log 6) + 180 ≤
          10 * Real.log (x + 1) + 37 + (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180 := by
        nlinarith
      have hmul_ih : (Real.log x / Real.log 6) *
          (10 * Real.log (x / 6 + 1) + 37 + (5 * Real.log (x / 6 + 1) + 2) * (Real.log x / Real.log 6) + 180) ≤
          (Real.log x / Real.log 6) *
          (10 * Real.log (x + 1) + 37 + (5 * Real.log (x + 1) + 2) * (Real.log x / Real.log 6 + 1) + 180) :=
        mul_le_mul_of_nonneg_left hB_le hK_nn
      linarith



private lemma theta_lt_six_fifths {n : ℕ} (hn : 5000000 ≤ n) :
    Chebyshev.theta (n : ℝ) < Chebyshev.theta ((6 : ℝ) * (n : ℝ) / 5) := by
  have hn_r : (5000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set y : ℝ := (6 : ℝ) * (n : ℝ) / 5
  have hy_ge : (6000000 : ℝ) ≤ y := by dsimp [y]; linarith
  
  have hth_y : Chebyshev.psi y - 2 * Real.sqrt y * Real.log y ≤ Chebyshev.theta y := by
    linarith [Chebyshev.psi_sub_theta_le (by linarith : (1 : ℝ) ≤ y)]
  have hpsi_y := psi_lower_ge30 (by linarith : (30 : ℝ) ≤ y)
  
  have hth_n : Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) := Chebyshev.theta_le_psi (n : ℝ)
  have hpsi_n := psi_refined_upper (by linarith : (1 : ℝ) ≤ (n : ℝ))
  
  set u : ℝ := Real.sqrt (Real.sqrt ((n : ℝ) / 5000000))
  have hu2 : u ^ 2 = Real.sqrt ((n : ℝ) / 5000000) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (n : ℝ) / 5000000 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, hu2, Real.sq_sqrt (by linarith)]
  have hu1 : 1 ≤ u := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / 5000000 := by linarith
    have h2 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / 5000000) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  have hn_u : (n : ℝ) = 5000000 * u ^ 4 := by linarith
  have hy_u : y = 6000000 * u ^ 4 := by dsimp [y]; linarith
  
  have hsqrt_y : Real.sqrt y ≤ 2450 * u ^ 2 := by
    rw [hy_u, Real.sqrt_mul (by norm_num)]
    have h1 : Real.sqrt 6000000 ≤ 2450 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : Real.sqrt (u ^ 4) = u ^ 2 := by
      have : u ^ 4 = (u ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  
  have hlog_y1 : Real.log (y + 1) ≤ 12 + 4 * u := by
    have hy1_le : y + 1 ≤ 7000000 * u ^ 4 := by
      have hu4_ge : 1 ≤ u ^ 4 := by nlinarith
      linarith
    have h1 : Real.log (y + 1) ≤ Real.log (7000000 * u ^ 4) :=
      Real.log_le_log (by linarith) hy1_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog7e6 : Real.log 7000000 ≤ 16 := by
      have hpow : (7000000 : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
      have hl := Real.log_le_log (by norm_num) hpow
      rw [Real.log_pow] at hl
      have h2 := Real.log_two_lt_d9
      push_cast at hl; linarith
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast at h1; linarith
  have hlog_n : Real.log (n : ℝ) ≤ 12 + 4 * u :=
    le_trans (Real.log_le_log (by linarith) (by linarith : (n : ℝ) ≤ y + 1)) hlog_y1
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 12 + 4 * u :=
    le_trans (Real.log_le_log (by linarith) (by linarith : (n : ℝ) + 1 ≤ y + 1)) hlog_y1
  have hlog_y : Real.log y ≤ 12 + 4 * u :=
    le_trans (Real.log_le_log (by linarith) (by linarith : y ≤ y + 1)) hlog_y1
  
  have hlog6_ge : (178 / 100 : ℝ) ≤ Real.log 6 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
    have h2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : (11 / 7 : ℝ) * Real.log 2 ≤ Real.log 3 := by
      have hpow : (2 : ℝ) ^ 11 ≤ (3 : ℝ) ^ 7 := by norm_num
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith
    linarith
  have hK_le : Real.log (n : ℝ) / Real.log 6 + 1 ≤ 8 + 3 * u := by
    have h1 : Real.log (n : ℝ) / Real.log 6 ≤ (12 + 4 * u) / (178 / 100) := by
      calc Real.log (n : ℝ) / Real.log 6
          ≤ (12 + 4 * u) / Real.log 6 := div_le_div_of_nonneg_right hlog_n (le_of_lt log_six_pos)
        _ ≤ (12 + 4 * u) / (178 / 100) := div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog6_ge
    linarith
  
  have hu2_ge : u ≤ u ^ 2 := by nlinarith
  have hu3_ge : u ^ 2 ≤ u ^ 3 := by nlinarith
  have hu4_ge : u ^ 3 ≤ u ^ 4 := by nlinarith
  have h1_u : (1 : ℝ) ≤ u := hu1
  have h1_u2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
  have h1_u3 : (1 : ℝ) ≤ u ^ 3 := by nlinarith
  have hK_nn : 0 ≤ Real.log (n : ℝ) / Real.log 6 + 1 := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have := div_nonneg this (le_of_lt log_six_pos)
    linarith
  have hlog_n1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  
  have herr_c : (5 * Real.log ((n : ℝ) + 1) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) + 180 ≤
      1090 * u ^ 2 := by
    have hmul : (5 * Real.log ((n : ℝ) + 1) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) ≤
        (5 * (12 + 4 * u) + 2) * (8 + 3 * u) :=
      mul_le_mul (by linarith) hK_le hK_nn (by linarith)
    have hpoly : (5 * (12 + 4 * u) + 2) * (8 + 3 * u) + 180 = 676 + 346 * u + 60 * u ^ 2 := by ring
    linarith
  
  have herr_r : (Real.log (n : ℝ) / Real.log 6 + 1) *
        (10 * Real.log ((n : ℝ) + 1) + 37 +
         (5 * Real.log ((n : ℝ) + 1) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) + 180) + 180 ≤
      14500 * u ^ 3 := by
    have hinner : 10 * Real.log ((n : ℝ) + 1) + 37 +
        (5 * Real.log ((n : ℝ) + 1) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) + 180 ≤
        1300 * u ^ 2 := by
      linarith
    have hinner_nn : 0 ≤ 10 * Real.log ((n : ℝ) + 1) + 37 +
        (5 * Real.log ((n : ℝ) + 1) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) + 180 := by
      have hp := mul_nonneg (by linarith : 0 ≤ 5 * Real.log ((n : ℝ) + 1) + 2) hK_nn
      linarith
    have hmul : (Real.log (n : ℝ) / Real.log 6 + 1) *
        (10 * Real.log ((n : ℝ) + 1) + 37 +
         (5 * Real.log ((n : ℝ) + 1) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) + 180) ≤
        (8 + 3 * u) * (1300 * u ^ 2) :=
      mul_le_mul hK_le hinner hinner_nn (by linarith)
    have hpoly : (8 + 3 * u) * (1300 * u ^ 2) = 10400 * u ^ 2 + 3900 * u ^ 3 := by ring
    linarith
  
  have herr_th : 2 * Real.sqrt y * Real.log y ≤ 78400 * u ^ 3 := by
    have hmul : Real.sqrt y * Real.log y ≤ (2450 * u ^ 2) * (12 + 4 * u) :=
      mul_le_mul hsqrt_y hlog_y hlog_y_nn (by positivity)
    have hpoly : 2 * ((2450 * u ^ 2) * (12 + 4 * u)) = 58800 * u ^ 2 + 19600 * u ^ 3 := by ring
    linarith
  
  have herr_lo : 5 * Real.log (y + 1) + 1 ≤ 100 * u ^ 3 := by linarith
  
  have hgap : (123000 : ℝ) * u ^ 3 ≤ A_cheb * y - (1026 / 875 : ℝ) * A_cheb * (n : ℝ) := by
    have heq : A_cheb * y - (1026 / 875 : ℝ) * A_cheb * (n : ℝ) =
        (24 / 875 : ℝ) * A_cheb * (5000000 * u ^ 4) := by
      rw [hy_u, hn_u]; ring
    rw [heq]
    have hA := A_cheb_ge_nine_tenths
    have h1 : (24 / 875 : ℝ) * (9 / 10) * (5000000 * u ^ 3) ≤
        (24 / 875 : ℝ) * A_cheb * (5000000 * u ^ 4) := by
      have ha : (24 / 875 : ℝ) * (9 / 10) ≤ (24 / 875 : ℝ) * A_cheb := by linarith
      have hb : 5000000 * u ^ 3 ≤ 5000000 * u ^ 4 := by linarith
      exact mul_le_mul ha hb (by positivity) (by linarith)
    linarith
  linarith

private lemma exists_prime_six_fifths_large {n : ℕ} (hn : 5000000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  have hlt := theta_lt_six_fifths hn
  rw [Chebyshev.theta_eq_theta_coe_floor ((6 : ℝ) * (n : ℝ) / 5)] at hlt
  rw [Chebyshev.theta_eq_sum_primesLE_log n, Chebyshev.theta_eq_sum_primesLE_log ⌊(6 : ℝ) * (n : ℝ) / 5⌋₊] at hlt
  by_contra hno
  push Not at hno
  have hsub : Nat.primesLE ⌊(6 : ℝ) * (n : ℝ) / 5⌋₊ ⊆ Nat.primesLE n := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hgt
    push Not at hgt
    have hp_le : (p : ℝ) ≤ (6 : ℝ) * (n : ℝ) / 5 :=
      le_trans (Nat.cast_le.mpr hp.1) (Nat.floor_le (by positivity))
    have h5p : 5 * p ≤ 6 * n := by
      have : (5 : ℝ) * (p : ℝ) ≤ (6 : ℝ) * (n : ℝ) := by linarith
      exact_mod_cast this
    exact absurd h5p (not_le.mpr (hno p hp.2 hgt))
  have hle : ∑ p ∈ Nat.primesLE ⌊(6 : ℝ) * (n : ℝ) / 5⌋₊, Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by
        have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
        exact_mod_cast (by omega : 1 ≤ p)))
  linarith


private theorem nextPrime_le_six_fifths {n : ℕ} (hn : 41 ≤ n) :
    5 * HannaA391810.nextPrime n ≤ 6 * n := by
  have hex : ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
    by_cases h5M : n ≤ 5000000
    · exact exists_prime_six_fifths_small hn h5M
    · exact exists_prime_six_fifths_large (by omega)
  rcases hex with ⟨p, hp, hnp, h5p⟩
  have hle := nextPrime_le_of_prime hp hnp
  omega



theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  refine ⟨nextPrime_le_rowBound hn, T_nextPrime_eq_zero (by omega), ?_⟩
  intro k hk
  by_cases h40 : n ≤ 40
  · exact T_ne_zero_small hn h40 hk
  · have hn41 : 41 ≤ n := by omega
    by_cases hk0 : k = 0
    · subst hk0
      rw [T_zero_eq_neg_one (by omega)]
      norm_num
    · have hk1 : 1 ≤ k := by omega
      rw [T_eq_TFormula (by omega) hk1]
      have h5q : 5 * HannaA391810.nextPrime n ≤ 6 * n := nextPrime_le_six_fifths hn41
      have h5k : 5 * k ≤ 6 * n := by omega
      have hcomp_or_le : k ≤ n ∨ ¬ k.Prime := by
        by_cases hkn : k ≤ n
        · exact Or.inl hkn
        · right
          intro hkp
          have hle : HannaA391810.nextPrime n ≤ k := nextPrime_le_of_prime hkp (by omega)
          omega
      exact TFormula_ne_zero_of_le_six_fifths hn41 hk1 h5k hcomp_or_le
