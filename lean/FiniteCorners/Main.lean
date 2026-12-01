import Mathlib
import FiniteCorners.Defs
import FiniteCorners.BallCount
import FiniteCorners.PhiA

namespace FiniteCorners

private lemma factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hpow : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k
    have hle : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ k := le_trans ih hpow
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (k + 1))

private lemma sqrt_three_div_two_pow_even (ℓ : ℕ) :
    (Real.sqrt 3 / 2) ^ (2 * ℓ) = (3 / 4 : ℝ) ^ ℓ := by
  rw [pow_mul, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Main Explicit Finite-Group Theorem: for EVERY modulus `m ≥ 2` and EVERY even dimension
`n = 2 * ℓ ≥ 4` (with zero coprimality restriction between `m` and any auxiliary prime), there
exists a corner-free subset `A ⊆ (ZMod m)^{2ℓ} × (ZMod m)^{2ℓ}` of size at least
`((√3 / 2)^{2ℓ} * m^{4ℓ - 2}) / (2120000 * (2ℓ)^4)`. -/
theorem finite_corners_main {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ A : Finset ((Fin (2 * ℓ) → ZMod m) × (Fin (2 * ℓ) → ZMod m)),
      CornerFreeGroup A ∧
      ((Real.sqrt 3 / 2) ^ (2 * ℓ) * (m : ℝ) ^ (4 * ℓ - 2)) /
        (2120000 * (2 * (ℓ : ℝ)) ^ 4) ≤ (A.card : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hm1 : 1 ≤ m := by omega
  have hD1 : 1 ≤ 2 * ℓ := by omega
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hD_ge4 : (4 : ℝ) ≤ 2 * (ℓ : ℝ) := by linarith
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * (ℓ : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * (ℓ : ℝ)) := by linarith
  have hsqrt_sq : Real.sqrt (2 * (ℓ : ℝ)) ^ 2 = 2 * (ℓ : ℝ) := Real.sq_sqrt (by positivity)
  set r₀ : ℕ := Nat.ceil (2 * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ)))
  have hr₀_ge : 2 * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ)) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_lt : (r₀ : ℝ) < 2 * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hr₀_ge_8ℓ : 8 * (ℓ : ℝ) ≤ (r₀ : ℝ) := by nlinarith
  have hr₀_ge16 : (16 : ℝ) ≤ (r₀ : ℝ) := by linarith
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by linarith
  have hr₀_le_17_8 : (r₀ : ℝ) ≤ (17 / 8 : ℝ) * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ)) := by
    have h8 : (8 : ℝ) ≤ (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ)) := by nlinarith
    linarith
  set V_up : ℝ := ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))
  have hV_up_ge : 24 * (r₀ : ℝ) ≤ V_up := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hfac : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := factorial_le_pow_self ℓ
    have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := by positivity
    have hbase_ge : (r₀ : ℝ) ≤ (r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ)) := by linarith
    have hpow_ge : (r₀ : ℝ) ^ (2 * ℓ) ≤ ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (2 * ℓ) :=
      pow_le_pow_left₀ (le_of_lt hr₀_pos) hbase_ge (2 * ℓ)
    have hpi_div : (3 : ℝ) ^ ℓ / (ℓ : ℝ) ^ ℓ ≤ Real.pi ^ ℓ / (ℓ.factorial : ℝ) := by
      calc
        (3 : ℝ) ^ ℓ / (ℓ : ℝ) ^ ℓ
            ≤ Real.pi ^ ℓ / (ℓ : ℝ) ^ ℓ :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hpi3 ℓ) (by positivity)
        _ ≤ Real.pi ^ ℓ / (ℓ.factorial : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
    have hprod_ge : ((r₀ : ℝ) ^ 2 * 3 / (ℓ : ℝ)) ^ ℓ ≤ V_up := by
      have hlhs : ((r₀ : ℝ) ^ 2 * 3 / (ℓ : ℝ)) ^ ℓ =
          (r₀ : ℝ) ^ (2 * ℓ) * ((3 : ℝ) ^ ℓ / (ℓ : ℝ) ^ ℓ) := by
        rw [div_pow, mul_pow, ← pow_mul]
        ring
      rw [hlhs]
      exact mul_le_mul hpow_ge hpi_div (by positivity) (by positivity)
    have hstep1 : 24 * (r₀ : ℝ) ≤ (r₀ : ℝ) ^ 2 * 3 / (ℓ : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ))]
      nlinarith
    have hge1 : (1 : ℝ) ≤ 24 * (r₀ : ℝ) := by linarith
    have hpow1 : 24 * (r₀ : ℝ) ≤ (24 * (r₀ : ℝ)) ^ ℓ := by
      calc
        24 * (r₀ : ℝ) = (24 * (r₀ : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (24 * (r₀ : ℝ)) ^ ℓ := pow_le_pow_right₀ hge1 hℓ1
    exact le_trans hpow1 (le_trans (pow_le_pow_left₀ (by positivity) hstep1 ℓ) hprod_ge)
  set X_nat : ℕ := Nat.floor ((9 / 2 : ℝ) * V_up)
  have hX_gt_2r : 2 * r₀ < X_nat := by
    have hreal : (2 * r₀ + 1 : ℝ) ≤ (9 / 2 : ℝ) * V_up := by linarith
    have hnat_le : 2 * r₀ + 1 ≤ X_nat := Nat.le_floor (by exact_mod_cast hreal)
    omega
  have hX_ne0 : X_nat ≠ 0 := by omega
  obtain ⟨p, hp_prime, hX_lt_p, hp_le_2X⟩ := Nat.exists_prime_lt_and_le_two_mul X_nat hX_ne0
  have h2r_lt_p : 2 * r₀ < p := lt_trans hX_gt_2r hX_lt_p
  have hp_gt_real : (9 / 2 : ℝ) * V_up < (p : ℝ) := by
    have h1 : (9 / 2 : ℝ) * V_up < (X_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (X_nat : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hX_lt_p
    linarith
  have hp_le_real : (p : ℝ) ≤ 9 * V_up := by
    have h1 : (p : ℝ) ≤ 2 * (X_nat : ℝ) := by exact_mod_cast hp_le_2X
    have h2 : (X_nat : ℝ) ≤ (9 / 2 : ℝ) * V_up := Nat.floor_le (by positivity)
    linarith
  have hM : ∀ u ∈ intBall (2 * ℓ) (m * r₀),
      9 * (cosetBall (2 * ℓ) m (m * r₀) u).card ≤ 2 * p := by
    intro u _
    have hvol := card_cosetBall_le_vol hℓ1 hm1 r₀ u
    have hreal : (9 * (cosetBall (2 * ℓ) m (m * r₀) u).card : ℝ) ≤ (2 * p : ℝ) := by
      have : (9 : ℝ) * ((cosetBall (2 * ℓ) m (m * r₀) u).card : ℝ) ≤ 9 * V_up :=
        mul_le_mul_of_nonneg_left hvol (by norm_num)
      have : (9 : ℝ) * ((cosetBall (2 * ℓ) m (m * r₀) u).card : ℝ) < 2 * (p : ℝ) := by linarith
      linarith
    exact_mod_cast hreal
  obtain ⟨A, hAcf, hAcard⟩ := exists_cornerFreeGroup_of_intBall hp_prime hm1 hD1 h2r_lt_p hM
  refine ⟨A, hAcf, ?_⟩
  set r' : ℝ := (m : ℝ) * (r₀ : ℝ) - 2 * Real.sqrt (2 * (ℓ : ℝ))
  have hr'_ge_m : (m : ℝ) * ((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) ≤ r' := by
    have hsub : 2 * Real.sqrt (2 * (ℓ : ℝ)) ≤ (m : ℝ) * Real.sqrt (2 * (ℓ : ℝ)) := by nlinarith
    simp only [r']
    linarith
  have hr₀_sub_pos : 0 < (r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ)) := by nlinarith
  have hr'_pos : 0 < r' := lt_of_lt_of_le (mul_pos (by linarith) hr₀_sub_pos) hr'_ge_m
  have hr'_le : r' + 2 * Real.sqrt (2 * (ℓ : ℝ)) ≤ ((m * r₀ : ℕ) : ℝ) := by
    simp only [r', Nat.cast_mul]
    linarith
  have hpairs := card_intBallPairs_ge hℓ (m * r₀) hr'_pos hr'_le
  -- Shrinkage factor: ((r₀ - √(2ℓ)) / (r₀ + √(2ℓ)))^(4ℓ) ≥ 1 / 16 via Bernoulli
  have hratio_ge : 1 - 1 / (2 * (ℓ : ℝ)) ≤
      ((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) / ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (1 - 1 / (2 * (ℓ : ℝ))) * ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) =
        ((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) +
          (4 * (ℓ : ℝ) * Real.sqrt (2 * (ℓ : ℝ)) - ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ)))) /
            (2 * (ℓ : ℝ)) := by
      field_simp
      ring
    rw [h1]
    have hnum : 4 * (ℓ : ℝ) * Real.sqrt (2 * (ℓ : ℝ)) - ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ≤ 0 := by
      linarith
    have hdiv : (4 * (ℓ : ℝ) * Real.sqrt (2 * (ℓ : ℝ)) - ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ)))) /
        (2 * (ℓ : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
    linarith
  have hbern_half : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (ℓ : ℝ))) ^ ℓ := by
    have hx1 : 1 / (2 * (ℓ : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hb := bernoulli_sub hx1 ℓ
    have hsimp : 1 - (ℓ : ℝ) * (1 / (2 * (ℓ : ℝ))) = 1 / 2 := by
      field_simp
      ring
    linarith
  have hshrink_pow : (1 / 16 : ℝ) ≤
      (((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) / ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ)))) ^ (4 * ℓ) := by
    have h1 : (1 / 16 : ℝ) = ((1 / 2 : ℝ)) ^ 4 := by norm_num
    have h2 : (1 / 16 : ℝ) ≤ ((1 - 1 / (2 * (ℓ : ℝ))) ^ ℓ) ^ 4 := by
      rw [h1]
      exact pow_le_pow_left₀ (by norm_num) hbern_half 4
    have h3 : ((1 - 1 / (2 * (ℓ : ℝ))) ^ ℓ) ^ 4 = (1 - 1 / (2 * (ℓ : ℝ))) ^ (4 * ℓ) := by
      rw [← pow_mul]
      congr 1
      ring
    have hnn : 0 ≤ 1 - 1 / (2 * (ℓ : ℝ)) := by
      have : 1 / (2 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    rw [h3] at h2
    exact le_trans h2 (pow_le_pow_left₀ hnn hratio_ge (4 * ℓ))
  -- Compare ((r')^(2ℓ) * (π^ℓ / ℓ!))^2 ≥ (1/16) * m^(4ℓ) * V_up^2
  have hV_sq : (1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) * V_up ^ 2 ≤
      ((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) ^ 2 := by
    have hpos_den : 0 < ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) := by positivity
    have hpow_r' : (m : ℝ) ^ (4 * ℓ) * ((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) ≤
        ((r') ^ (2 * ℓ)) ^ 2 := by
      rw [← mul_pow, ← pow_mul]
      have h4 : 2 * ℓ * 2 = 4 * ℓ := by ring
      rw [h4]
      exact pow_le_pow_left₀ (by positivity) hr'_ge_m (4 * ℓ)
    have hmul_shrink :
        (1 / 16 : ℝ) * ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) ≤
          ((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) := by
      rwa [div_pow, le_div_iff₀ hpos_den] at hshrink_pow
    have hV_up_sq : V_up ^ 2 =
        ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) ^ 2 := by
      simp only [V_up, mul_pow, ← pow_mul]
      congr 2
      ring
    rw [hV_up_sq, mul_pow]
    calc
      (1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) *
          (((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) *
            (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) ^ 2)
          = (m : ℝ) ^ (4 * ℓ) *
              ((1 / 16 : ℝ) * ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ)) *
              (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) ^ 2 := by ring
      _ ≤ (m : ℝ) ^ (4 * ℓ) * ((r₀ : ℝ) - Real.sqrt (2 * (ℓ : ℝ))) ^ (4 * ℓ) *
            (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hmul_shrink (by positivity)
      _ ≤ ((r') ^ (2 * ℓ)) ^ 2 * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_r' (by positivity)
  -- Upper bound on slicing divisor 4 * (m * r₀)^2 + 1 ≤ (145/8) * (2ℓ)^3 * m^2
  have hslice_ub : 4 * ((m * r₀ : ℕ) : ℝ) ^ 2 + 1 ≤
      (145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2 := by
    have hr₀_sq : (r₀ : ℝ) ^ 2 ≤ (289 / 64 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 := by
      have h1 : (r₀ : ℝ) ^ 2 ≤ ((17 / 8 : ℝ) * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hr₀_pos) hr₀_le_17_8 2
      have h2 : ((17 / 8 : ℝ) * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ))) ^ 2 =
          (289 / 64 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 := by
        calc
          ((17 / 8 : ℝ) * (2 * (ℓ : ℝ)) * Real.sqrt (2 * (ℓ : ℝ))) ^ 2
              = (289 / 64 : ℝ) * (2 * (ℓ : ℝ)) ^ 2 * Real.sqrt (2 * (ℓ : ℝ)) ^ 2 := by ring
          _ = (289 / 64 : ℝ) * (2 * (ℓ : ℝ)) ^ 2 * (2 * (ℓ : ℝ)) := by rw [hsqrt_sq]
          _ = (289 / 64 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 := by ring
      linarith
    have h1_le : (1 : ℝ) ≤ (1 / 16 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2 := by
      have h64 : (64 : ℝ) ≤ (2 * (ℓ : ℝ)) ^ 3 := by
        calc (64 : ℝ) = 4 ^ 3 := by norm_num
          _ ≤ (2 * (ℓ : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hD_ge4 3
      have h4m : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hm_real 2
      have h256 : (256 : ℝ) ≤ (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2 :=
        by calc (256 : ℝ) = 64 * 4 := by norm_num
          _ ≤ (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2 := mul_le_mul h64 h4m (by norm_num) (by positivity)
      linarith
    rw [Nat.cast_mul, mul_pow]
    have h4r : 4 * ((m : ℝ) ^ 2 * (r₀ : ℝ) ^ 2) ≤ (289 / 16 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hr₀_sq (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2)
      linarith
    linarith
  -- Upper bound on 3 * p^2 * (4 * (m * r₀)^2 + 1) ≤ (440437.5) * ... * (2ℓ)^3 * m^2 * V_up^2
  have hden_ub : 3 * (p : ℝ) ^ 2 * (4 * ((m * r₀ : ℕ) : ℝ) ^ 2 + 1) ≤
      3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2) := by
    have hp_sq : (p : ℝ) ^ 2 ≤ 81 * V_up ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_real 2
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp_sq (by norm_num)) hslice_ub
      (by positivity) (by positivity)
  have hAcard_real : ((intBallPairs (2 * ℓ) (m * r₀)).card : ℝ) ≤
      3 * (p : ℝ) ^ 2 * (4 * ((m * r₀ : ℕ) : ℝ) ^ 2 + 1) * (A.card : ℝ) := by
    exact_mod_cast hAcard
  have hV_up_pos : 0 < V_up := by linarith
  have hden_pos : 0 < 3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2) := by
    positivity
  have hchain :
      (1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ * ((1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) * V_up ^ 2) ≤
      (3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2)) * (A.card : ℝ) := by
    calc
      (1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ * ((1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) * V_up ^ 2)
          ≤ (1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
              (((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hV_sq (by positivity)
      _ ≤ ((intBallPairs (2 * ℓ) (m * r₀)).card : ℝ) := hpairs
      _ ≤ 3 * (p : ℝ) ^ 2 * (4 * ((m * r₀ : ℕ) : ℝ) ^ 2 + 1) * (A.card : ℝ) := hAcard_real
      _ ≤ (3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2)) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hden_ub (Nat.cast_nonneg A.card)
  have hm_pow_split : (m : ℝ) ^ (4 * ℓ) = (m : ℝ) ^ (4 * ℓ - 2) * (m : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [sqrt_three_div_two_pow_even, div_le_iff₀ (by positivity)]
  have htarget_mul :
      (3 / 4 : ℝ) ^ ℓ * (m : ℝ) ^ (4 * ℓ - 2) *
          (3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2)) ≤
      ((A.card : ℝ) * (2120000 * (2 * (ℓ : ℝ)) ^ 4)) *
          (3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2)) := by
    have hconst : (2114100 : ℝ) ≤ (2120000 : ℝ) := by norm_num
    have hcoef :
        (3 / 4 : ℝ) ^ ℓ * (m : ℝ) ^ (4 * ℓ - 2) *
            (3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2))
        = (2114100 * (2 * (ℓ : ℝ)) ^ 4) *
            ((1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
              ((1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) * V_up ^ 2)) := by
      rw [hm_pow_split]
      field_simp
      ring
    rw [hcoef]
    calc
      (2114100 * (2 * (ℓ : ℝ)) ^ 4) *
          ((1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
            ((1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) * V_up ^ 2))
          ≤ (2120000 * (2 * (ℓ : ℝ)) ^ 4) *
              ((1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
                ((1 / 16 : ℝ) * (m : ℝ) ^ (4 * ℓ) * V_up ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hconst (by positivity)
      _ ≤ (2120000 * (2 * (ℓ : ℝ)) ^ 4) *
            ((3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2)) *
              (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = ((A.card : ℝ) * (2120000 * (2 * (ℓ : ℝ)) ^ 4)) *
            (3 * (81 * V_up ^ 2) * ((145 / 8 : ℝ) * (2 * (ℓ : ℝ)) ^ 3 * (m : ℝ) ^ 2)) := by ring
  exact le_of_mul_le_mul_right htarget_mul hden_pos

/-- Explicit rate `2 * √3 ≈ 3.46410` per coordinate for corners in `𝔽_2^{2ℓ} × 𝔽_2^{2ℓ}`. -/
theorem f2_corners_rate_main {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ A : Finset ((Fin (2 * ℓ) → ZMod 2) × (Fin (2 * ℓ) → ZMod 2)),
      CornerFreeGroup A ∧
      (2 * Real.sqrt 3) ^ (2 * ℓ) / (4 * 2120000 * (2 * (ℓ : ℝ)) ^ 4) ≤ (A.card : ℝ) := by
  obtain ⟨A, hAcf, hAcard⟩ := finite_corners_main (m := 2) (by norm_num) hℓ
  refine ⟨A, hAcf, ?_⟩
  have hnum : (2 * Real.sqrt 3) ^ (2 * ℓ) / (4 * 2120000 * (2 * (ℓ : ℝ)) ^ 4) =
      ((Real.sqrt 3 / 2) ^ (2 * ℓ) * ((2 : ℕ) : ℝ) ^ (4 * ℓ - 2)) /
        (2120000 * (2 * (ℓ : ℝ)) ^ 4) := by
    have h4 : (2 : ℝ) ^ (4 * ℓ - 2) * (4 : ℝ) = (2 : ℝ) ^ (4 * ℓ) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_add]
      congr 1
      omega
    have hbase : (2 * Real.sqrt 3) ^ (2 * ℓ) = (Real.sqrt 3 / 2) ^ (2 * ℓ) * (2 : ℝ) ^ (4 * ℓ) := by
      have h1 : (2 : ℝ) ^ (4 * ℓ) = (4 : ℝ) ^ (2 * ℓ) := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, ← pow_mul]
        congr 1
        ring
      rw [h1, ← mul_pow]
      congr 1
      ring
    push_cast
    rw [hbase, ← h4]
    field_simp
  rwa [hnum]

/-- Explicit rate `9 * √3 / 2 ≈ 7.79423` per coordinate for corners in `𝔽_3^{2ℓ} × 𝔽_3^{2ℓ}`. -/
theorem f3_corners_rate_main {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ A : Finset ((Fin (2 * ℓ) → ZMod 3) × (Fin (2 * ℓ) → ZMod 3)),
      CornerFreeGroup A ∧
      (9 * Real.sqrt 3 / 2) ^ (2 * ℓ) / (9 * 2120000 * (2 * (ℓ : ℝ)) ^ 4) ≤ (A.card : ℝ) := by
  obtain ⟨A, hAcf, hAcard⟩ := finite_corners_main (m := 3) (by norm_num) hℓ
  refine ⟨A, hAcf, ?_⟩
  have hnum : (9 * Real.sqrt 3 / 2) ^ (2 * ℓ) / (9 * 2120000 * (2 * (ℓ : ℝ)) ^ 4) =
      ((Real.sqrt 3 / 2) ^ (2 * ℓ) * ((3 : ℕ) : ℝ) ^ (4 * ℓ - 2)) /
        (2120000 * (2 * (ℓ : ℝ)) ^ 4) := by
    have h9 : (3 : ℝ) ^ (4 * ℓ - 2) * (9 : ℝ) = (3 : ℝ) ^ (4 * ℓ) := by
      have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_add]
      congr 1
      omega
    have hbase : (9 * Real.sqrt 3 / 2) ^ (2 * ℓ) =
        (Real.sqrt 3 / 2) ^ (2 * ℓ) * (3 : ℝ) ^ (4 * ℓ) := by
      have h1 : (3 : ℝ) ^ (4 * ℓ) = (9 : ℝ) ^ (2 * ℓ) := by
        have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, ← pow_mul]
        congr 1
        ring
      rw [h1, ← mul_pow]
      congr 1
      ring
    push_cast
    rw [hbase, ← h9]
    field_simp
  rwa [hnum]

/-- World-Record Corollary over `𝔽_2`: for all sufficiently large `ℓ`, the corner-free set in
`𝔽_2^{2ℓ} × 𝔽_2^{2ℓ}` strictly beats DeepMind FunSearch's `137^{(2ℓ)/4} = 137^{ℓ/2}` benchmark. -/
theorem beats_funsearch_f2 :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod 2) × (Fin (2 * ℓ) → ZMod 2)),
        CornerFreeGroup A ∧ (137 : ℝ) ^ ((ℓ : ℝ) / 2) < (A.card : ℝ) := by
  -- Use elementary Bernoulli inequality: ((144/137)^q)^9 >= ((7/137)*q)^9 > C_sq * ℓ^8
  -- Choose L₀ = 9 * 10^38 (zero logarithms needed!)
  refine ⟨9 * 10 ^ 38, fun ℓ hℓ => ?_⟩
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨A, hAcf, hAcard⟩ := f2_corners_rate_main hℓ2
  refine ⟨A, hAcf, lt_of_lt_of_le ?_ hAcard⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  set D_den : ℝ := 4 * 2120000 * (2 * (ℓ : ℝ)) ^ 4
  have hD_pos : 0 < D_den := by positivity
  -- Show LHS^2 < RHS^2 where LHS = 137^(ℓ/2) and RHS = (2√3)^(2ℓ) / D_den
  have hlhs_sq : ((137 : ℝ) ^ ((ℓ : ℝ) / 2)) ^ 2 = (137 : ℝ) ^ ℓ := by
    rw [← Real.rpow_natCast ((137 : ℝ) ^ ((ℓ : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    have hexp : (ℓ : ℝ) / 2 * (2 : ℕ) = (ℓ : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hrhs_sq : ((2 * Real.sqrt 3) ^ (2 * ℓ)) ^ 2 = (144 : ℝ) ^ ℓ := by
    rw [← pow_mul]
    have h4 : 2 * ℓ * 2 = 4 * ℓ := by ring
    rw [h4, pow_mul]
    have hbase : (2 * Real.sqrt 3) ^ 4 = (144 : ℝ) := by
      have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      calc
        (2 * Real.sqrt 3) ^ 4 = ((2 * Real.sqrt 3) ^ 2) ^ 2 := by ring
        _ = 12 ^ 2 := by rw [hsq]
        _ = 144 := by norm_num
    rw [hbase]
  -- Bernoulli bound on (144 / 137)^ℓ with q = ℓ / 9
  set q : ℕ := ℓ / 9
  have hq_ge : (10 : ℝ) ^ 38 ≤ (q : ℝ) := by
    have : 10 ^ 38 ≤ q := by omega
    exact_mod_cast this
  have hℓ_le_10q : (ℓ : ℝ) ≤ 10 * (q : ℝ) := by
    have : ℓ ≤ 10 * q := by omega
    exact_mod_cast this
  have h9q_le : 9 * q ≤ ℓ := by omega
  have hbern_q : (7 / 137 : ℝ) * (q : ℝ) ≤ (144 / 137 : ℝ) ^ q := by
    have h1 : 1 + (q : ℝ) * (7 / 137 : ℝ) ≤ (1 + (7 / 137 : ℝ)) ^ q :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 7 / 137) q
    have h2 : (1 : ℝ) + 7 / 137 = 144 / 137 := by norm_num
    rw [h2] at h1
    linarith
  have hpow_ge : ((7 / 137 : ℝ) * (q : ℝ)) ^ 9 ≤ (144 / 137 : ℝ) ^ ℓ := by
    calc
      ((7 / 137 : ℝ) * (q : ℝ)) ^ 9
          ≤ ((144 / 137 : ℝ) ^ q) ^ 9 := pow_le_pow_left₀ (by positivity) hbern_q 9
      _ = (144 / 137 : ℝ) ^ (9 * q) := by rw [← pow_mul, mul_comm]
      _ ≤ (144 / 137 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) h9q_le
  have hpoly_lt : D_den ^ 2 < ((7 / 137 : ℝ) * (q : ℝ)) ^ 9 := by
    have hD_le : D_den ≤ (2 : ℝ) * 10 ^ 12 * (q : ℝ) ^ 4 := by
      have hℓ4 : (ℓ : ℝ) ^ 4 ≤ (10 * (q : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hℓ_le_10q 4
      have hD_eq : D_den = 135680000 * (ℓ : ℝ) ^ 4 := by simp only [D_den]; ring
      rw [hD_eq]
      nlinarith
    have hD_sq_le : D_den ^ 2 ≤ (4 : ℝ) * 10 ^ 24 * (q : ℝ) ^ 8 := by
      have := pow_le_pow_left₀ (le_of_lt hD_pos) hD_le 2
      have heq : ((2 : ℝ) * 10 ^ 12 * (q : ℝ) ^ 4) ^ 2 = (4 : ℝ) * 10 ^ 24 * (q : ℝ) ^ 8 := by ring
      linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hcoef : (4 : ℝ) * 10 ^ 24 < ((7 / 137 : ℝ) ^ 9) * (q : ℝ) := by
      have h7 : (1 : ℝ) / 10 ^ 12 < (7 / 137 : ℝ) ^ 9 := by norm_num
      calc
        (4 : ℝ) * 10 ^ 24 < ((1 : ℝ) / 10 ^ 12) * (10 : ℝ) ^ 38 := by norm_num
        _ ≤ ((1 : ℝ) / 10 ^ 12) * (q : ℝ) := mul_le_mul_of_nonneg_left hq_ge (by positivity)
        _ < ((7 / 137 : ℝ) ^ 9) * (q : ℝ) := mul_lt_mul_of_pos_right h7 hq_pos
    have hmul : (4 : ℝ) * 10 ^ 24 * (q : ℝ) ^ 8 < (((7 / 137 : ℝ) ^ 9) * (q : ℝ)) * (q : ℝ) ^ 8 :=
      mul_lt_mul_of_pos_right hcoef (by positivity)
    have hrhs_eq : (((7 / 137 : ℝ) ^ 9) * (q : ℝ)) * (q : ℝ) ^ 8 = ((7 / 137 : ℝ) * (q : ℝ)) ^ 9 := by
      ring
    linarith
  have hsq_lt : ((137 : ℝ) ^ ((ℓ : ℝ) / 2)) ^ 2 < ((2 * Real.sqrt 3) ^ (2 * ℓ) / D_den) ^ 2 := by
    rw [hlhs_sq, div_pow, hrhs_sq, lt_div_iff₀ (pow_pos hD_pos 2)]
    have hdiv_lt : D_den ^ 2 < (144 / 137 : ℝ) ^ ℓ := lt_of_lt_of_le hpoly_lt hpow_ge
    rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < (137 : ℝ) ^ ℓ)] at hdiv_lt
    linarith
  have hpos_r : 0 ≤ (2 * Real.sqrt 3) ^ (2 * ℓ) / D_den := by positivity
  have hpos_l : 0 ≤ (137 : ℝ) ^ ((ℓ : ℝ) / 2) := by positivity
  nlinarith

/-- World-Record Corollary over `𝔽_3`: for all sufficiently large `ℓ`, the corner-free set in
`𝔽_3^{2ℓ} × 𝔽_3^{2ℓ}` strictly beats DeepMind FunSearch's `53^{(2ℓ)/2} = 53^ℓ` benchmark. -/
theorem beats_funsearch_f3 :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod 3) × (Fin (2 * ℓ) → ZMod 3)),
        CornerFreeGroup A ∧ (53 : ℝ) ^ ℓ < (A.card : ℝ) := by
  refine ⟨5 * 10 ^ 18, fun ℓ hℓ => ?_⟩
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨A, hAcf, hAcard⟩ := f3_corners_rate_main hℓ2
  refine ⟨A, hAcf, lt_of_lt_of_le ?_ hAcard⟩
  set D_den : ℝ := 9 * 2120000 * (2 * (ℓ : ℝ)) ^ 4
  have hD_pos : 0 < D_den := by positivity
  have hrhs_eq : (9 * Real.sqrt 3 / 2) ^ (2 * ℓ) = (243 / 4 : ℝ) ^ ℓ := by
    rw [pow_mul]
    have hbase : (9 * Real.sqrt 3 / 2) ^ 2 = (243 / 4 : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hbase]
  set q : ℕ := ℓ / 5
  have hq_ge : (10 : ℝ) ^ 18 ≤ (q : ℝ) := by
    have : 10 ^ 18 ≤ q := by omega
    exact_mod_cast this
  have hℓ_le_6q : (ℓ : ℝ) ≤ 6 * (q : ℝ) := by
    have : ℓ ≤ 6 * q := by omega
    exact_mod_cast this
  have h5q_le : 5 * q ≤ ℓ := by omega
  have hbern_q : (31 / 212 : ℝ) * (q : ℝ) ≤ (243 / 212 : ℝ) ^ q := by
    have h1 : 1 + (q : ℝ) * (31 / 212 : ℝ) ≤ (1 + (31 / 212 : ℝ)) ^ q :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 31 / 212) q
    have h2 : (1 : ℝ) + 31 / 212 = 243 / 212 := by norm_num
    rw [h2] at h1
    linarith
  have hpow_ge : ((31 / 212 : ℝ) * (q : ℝ)) ^ 5 ≤ (243 / 212 : ℝ) ^ ℓ := by
    calc
      ((31 / 212 : ℝ) * (q : ℝ)) ^ 5
          ≤ ((243 / 212 : ℝ) ^ q) ^ 5 := pow_le_pow_left₀ (by positivity) hbern_q 5
      _ = (243 / 212 : ℝ) ^ (5 * q) := by rw [← pow_mul, mul_comm]
      _ ≤ (243 / 212 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) h5q_le
  have hD_lt : D_den < ((31 / 212 : ℝ) * (q : ℝ)) ^ 5 := by
    have hℓ4 : (ℓ : ℝ) ^ 4 ≤ (6 * (q : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hℓ_le_6q 4
    have hD_eq : D_den = 305280000 * (ℓ : ℝ) ^ 4 := by simp only [D_den]; ring
    have hD_le : D_den ≤ (4 : ℝ) * 10 ^ 11 * (q : ℝ) ^ 4 := by
      rw [hD_eq]
      have : (6 * (q : ℝ)) ^ 4 = 1296 * (q : ℝ) ^ 4 := by ring
      nlinarith
    have hcoef : (4 : ℝ) * 10 ^ 11 < ((31 / 212 : ℝ) ^ 5) * (q : ℝ) := by
      have h31 : (1 : ℝ) / 10 ^ 5 < (31 / 212 : ℝ) ^ 5 := by norm_num
      nlinarith
    have hmul : (4 : ℝ) * 10 ^ 11 * (q : ℝ) ^ 4 < (((31 / 212 : ℝ) ^ 5) * (q : ℝ)) * (q : ℝ) ^ 4 :=
      mul_lt_mul_of_pos_right hcoef (by positivity)
    have hrhs5 : (((31 / 212 : ℝ) ^ 5) * (q : ℝ)) * (q : ℝ) ^ 4 = ((31 / 212 : ℝ) * (q : ℝ)) ^ 5 := by
      ring
    linarith
  rw [hrhs_eq, lt_div_iff₀ hD_pos]
  have hdiv : D_den < (243 / 212 : ℝ) ^ ℓ := lt_of_lt_of_le hD_lt hpow_ge
  have hfrac : (243 / 212 : ℝ) ^ ℓ = (243 / 4 : ℝ) ^ ℓ / (53 : ℝ) ^ ℓ := by
    rw [← div_pow]
    congr 1
    norm_num
  rw [hfrac, lt_div_iff₀ (by positivity : (0 : ℝ) < (53 : ℝ) ^ ℓ)] at hdiv
  linarith

end FiniteCorners
