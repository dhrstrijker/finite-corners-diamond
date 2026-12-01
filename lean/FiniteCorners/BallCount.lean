import Mathlib
import FiniteCorners.Defs

namespace FiniteCorners

open MeasureTheory

/-- Embed an integer lattice vector into `EuclideanSpace ℝ (Fin D)`. -/
def intToEuclid {D : ℕ} (u : Fin D → ℤ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i : Fin D => (u i : ℝ))

/-- The half-open unit cube `∏ i, [u i, u i + 1)` inside `EuclideanSpace ℝ (Fin D)`. -/
def unitCube {D : ℕ} (u : Fin D → ℤ) : Set (EuclideanSpace ℝ (Fin D)) :=
  (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun i : Fin D => Set.Ico (u i : ℝ) ((u i : ℝ) + 1))

private lemma measurableSet_unitCube {D : ℕ} (u : Fin D → ℤ) :
    MeasurableSet (unitCube u) := by
  have hpi : MeasurableSet
      (Set.univ.pi (fun i : Fin D => Set.Ico (u i : ℝ) ((u i : ℝ) + 1))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  exact hpi.preimage (PiLp.volume_preserving_ofLp (Fin D)).measurable

private lemma volume_unitCube {D : ℕ} (u : Fin D → ℤ) :
    volume (unitCube u) = 1 := by
  have hpi : MeasurableSet
      (Set.univ.pi (fun i : Fin D => Set.Ico (u i : ℝ) ((u i : ℝ) + 1))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  rw [unitCube, (PiLp.volume_preserving_ofLp (Fin D)).measure_preimage hpi.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  have h1 : ∀ i : Fin D, volume (Set.Ico (u i : ℝ) ((u i : ℝ) + 1)) = 1 := by
    intro i
    rw [Real.volume_Ico]
    simp
  simp [h1]

private lemma disjoint_unitCube {D : ℕ} {u v : Fin D → ℤ} (huv : u ≠ v) :
    Disjoint (unitCube u) (unitCube v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  apply huv
  funext i
  have hu : (u i : ℝ) ≤ x i ∧ x i < (u i : ℝ) + 1 := hxu i (Set.mem_univ i)
  have hv : (v i : ℝ) ≤ x i ∧ x i < (v i : ℝ) + 1 := hxv i (Set.mem_univ i)
  have h1 : (u i : ℝ) < (v i : ℝ) + 1 := lt_of_le_of_lt hu.1 hv.2
  have h2 : (v i : ℝ) < (u i : ℝ) + 1 := lt_of_le_of_lt hv.1 hu.2
  have h1z : u i < v i + 1 := by exact_mod_cast h1
  have h2z : v i < u i + 1 := by exact_mod_cast h2
  omega

private lemma norm_sq_intToEuclid {D : ℕ} (u : Fin D → ℤ) :
    ‖intToEuclid u‖ ^ 2 = (sqNorm u : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [intToEuclid, sqNorm, Int.cast_sum, Int.cast_pow, Real.norm_eq_abs, sq_abs]

private lemma norm_sub_le_sqrt_of_mem_unitCube {D : ℕ} {u : Fin D → ℤ}
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ unitCube u) :
    ‖x - intToEuclid u‖ ≤ Real.sqrt (D : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    ∑ i : Fin D, ‖(x - intToEuclid u) i‖ ^ 2
        ≤ ∑ _i : Fin D, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi : (u i : ℝ) ≤ x i ∧ x i < (u i : ℝ) + 1 := hx i (Set.mem_univ i)
          have habs : |x i - (u i : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hsub : ‖(x - intToEuclid u) i‖ = |x i - (u i : ℝ)| := by
            simp [intToEuclid, Real.norm_eq_abs]
          rw [hsub]
          nlinarith [abs_nonneg (x i - (u i : ℝ))]
    _ = (D : ℝ) := by simp

private lemma volume_closedBall_even {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x₀ : EuclideanSpace ℝ (Fin (2 * ℓ)))
    (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall x₀ r) =
      ENNReal.ofReal (r ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * ℓ))) := by
    have hpos : 0 < 2 * ℓ := by omega
    have : Nonempty (Fin (2 * ℓ)) := Fin.pos_iff_nonempty.mp hpos
    exact inferInstance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * ℓ))) = 2 * ℓ := by
    simp [finrank_euclideanSpace]
  rw [InnerProductSpace.volume_closedBall_of_dim_even hdim, hdim]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]

/-- Upper bound on the coset lattice ball cardinality `|(u + mℤ^{2ℓ}) ∩ B(0, m * r₀)|` via
shifted unit-cube packing (zero Gamma functions, zero Wendel). -/
theorem card_cosetBall_le_vol {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (r₀ : ℕ)
    (u : Fin (2 * ℓ) → ℤ) :
    ((cosetBall (2 * ℓ) m (m * r₀) u).card : ℝ) ≤
      ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) := by
  classical
  set rad : ℝ := (r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))
  have hrad : 0 ≤ rad := by positivity
  set x₀ : EuclideanSpace ℝ (Fin (2 * ℓ)) := -((m : ℝ)⁻¹ • intToEuclid u)
  let shiftDiv : (Fin (2 * ℓ) → ℤ) → (Fin (2 * ℓ) → ℤ) :=
    fun w i => (w i - u i) / (m : ℤ)
  have hinj : Set.InjOn shiftDiv (cosetBall (2 * ℓ) m (m * r₀) u : Set (Fin (2 * ℓ) → ℤ)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hd₁ := (Finset.mem_filter.mp hw₁).2
    have hd₂ := (Finset.mem_filter.mp hw₂).2
    funext i
    have hi : (w₁ i - u i) / (m : ℤ) = (w₂ i - u i) / (m : ℤ) := congrFun heq i
    have h1 := Int.mul_ediv_cancel' (hd₁ i)
    have h2 := Int.mul_ediv_cancel' (hd₂ i)
    rw [hi] at h1
    linarith
  set Zset := (cosetBall (2 * ℓ) m (m * r₀) u).image shiftDiv
  have hZcard : Zset.card = (cosetBall (2 * ℓ) m (m * r₀) u).card :=
    Finset.card_image_of_injOn hinj
  have hsub : (⋃ z ∈ Zset, unitCube z) ⊆ Metric.closedBall x₀ rad := by
    intro y hy
    rw [Set.mem_iUnion₂] at hy
    rcases hy with ⟨z, hz, hyz⟩
    rw [Finset.mem_image] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwB : w ∈ intBall (2 * ℓ) (m * r₀) := (Finset.mem_filter.mp hw).1
    have hwdvd : ∀ i : Fin (2 * ℓ), (m : ℤ) ∣ (w i - u i) := (Finset.mem_filter.mp hw).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hshift_eq : intToEuclid (shiftDiv w) - x₀ = (m : ℝ)⁻¹ • intToEuclid w := by
      ext i
      have hd := Int.mul_ediv_cancel' (hwdvd i)
      have hd_real : (m : ℝ) * (((w i - u i) / (m : ℤ) : ℤ) : ℝ) = (w i : ℝ) - (u i : ℝ) := by
        exact_mod_cast hd
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      change (((w i - u i) / (m : ℤ) : ℤ) : ℝ) - (-((m : ℝ)⁻¹ * (u i : ℝ))) = (m : ℝ)⁻¹ * (w i : ℝ)
      field_simp [hm_ne]
      linarith
    have hw_norm : ‖intToEuclid w‖ ≤ (m : ℝ) * (r₀ : ℝ) := by
      have hsq : (sqNorm w : ℝ) ≤ ((m : ℝ) * (r₀ : ℝ)) ^ 2 := by
        have := (mem_intBall_iff w).mp hwB
        exact_mod_cast this
      have h1 : ‖intToEuclid w‖ ^ 2 ≤ ((m : ℝ) * (r₀ : ℝ)) ^ 2 := by
        rwa [norm_sq_intToEuclid]
      nlinarith [norm_nonneg (intToEuclid w), mul_nonneg (le_of_lt hm_pos) (Nat.cast_nonneg r₀)]
    have hz_norm : ‖intToEuclid (shiftDiv w) - x₀‖ ≤ (r₀ : ℝ) := by
      rw [hshift_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
      calc
        (m : ℝ)⁻¹ * ‖intToEuclid w‖ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (r₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_norm (by positivity)
        _ = (r₀ : ℝ) := by field_simp [ne_of_gt hm_pos]
    have hdiff : ‖y - intToEuclid (shiftDiv w)‖ ≤ Real.sqrt (2 * (ℓ : ℝ)) := by
      have h := norm_sub_le_sqrt_of_mem_unitCube hyz
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖y - x₀‖ = ‖(y - intToEuclid (shiftDiv w)) + (intToEuclid (shiftDiv w) - x₀)‖ := by
        congr 1; abel
      _ ≤ ‖y - intToEuclid (shiftDiv w)‖ + ‖intToEuclid (shiftDiv w) - x₀‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * (ℓ : ℝ)) + (r₀ : ℝ) := add_le_add hdiff hz_norm
      _ = rad := by ring
  have hdisj : Set.PairwiseDisjoint (Zset : Set (Fin (2 * ℓ) → ℤ)) unitCube := by
    intro z₁ _ z₂ _ hne
    exact disjoint_unitCube hne
  have hmeas_union : volume (⋃ z ∈ Zset, unitCube z) = (Zset.card : ENNReal) := by
    rw [measure_biUnion_finset hdisj (fun z _ => measurableSet_unitCube z)]
    simp [volume_unitCube]
  have hle : ((cosetBall (2 * ℓ) m (m * r₀) u).card : ENNReal) ≤
      ENNReal.ofReal (rad ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) := by
    rw [← hZcard, ← hmeas_union, ← volume_closedBall_even hℓ x₀ rad hrad]
    exact measure_mono hsub
  have hrhs_nn : 0 ≤ rad ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) := by positivity
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hrhs_nn] at htoReal
  exact htoReal

/-- Set of pairs `(x, y)` in `B(0, r')^2` with `x + y ∈ B(0, r')`. -/
def ballPairsSet (D : ℕ) (r' : ℝ) :
    Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) :=
  { xy | ‖xy.1‖ ≤ r' ∧ ‖xy.2‖ ≤ r' ∧ ‖xy.1 + xy.2‖ ≤ r' }

private lemma measurableSet_ballPairsSet (D : ℕ) (r' : ℝ) :
    MeasurableSet (ballPairsSet D r') := by
  have h1 : MeasurableSet { xy : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) |
      ‖xy.1‖ ≤ r' } :=
    isClosed_le (continuous_norm.comp continuous_fst) continuous_const |>.measurableSet
  have h2 : MeasurableSet { xy : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) |
      ‖xy.2‖ ≤ r' } :=
    isClosed_le (continuous_norm.comp continuous_snd) continuous_const |>.measurableSet
  have h3 : MeasurableSet { xy : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) |
      ‖xy.1 + xy.2‖ ≤ r' } :=
    isClosed_le (continuous_norm.comp (continuous_fst.add continuous_snd))
      continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

/-- Covering `ballPairsSet (2 * ℓ) r'` by product unit cubes indexed by `intBallPairs (2 * ℓ) R`. -/
private lemma vol_ballPairs_le_card_intBallPairs {ℓ : ℕ} (R : ℕ) {r' : ℝ}
    (hr' : r' + 2 * Real.sqrt (2 * (ℓ : ℝ)) ≤ (R : ℝ)) :
    volume (ballPairsSet (2 * ℓ) r') ≤ ((intBallPairs (2 * ℓ) R).card : ENNReal) := by
  have hsub : ballPairsSet (2 * ℓ) r' ⊆
      ⋃ uv ∈ intBallPairs (2 * ℓ) R, (unitCube uv.1 ×ˢ unitCube uv.2) := by
    intro xy hxy
    rcases hxy with ⟨hx, hy, hxy_sum⟩
    set u : Fin (2 * ℓ) → ℤ := fun i => ⌊xy.1 i⌋
    set v : Fin (2 * ℓ) → ℤ := fun i => ⌊xy.2 i⌋
    have hxu : xy.1 ∈ unitCube u := by
      intro i _
      exact ⟨Int.floor_le (xy.1 i), Int.lt_floor_add_one (xy.1 i)⟩
    have hyv : xy.2 ∈ unitCube v := by
      intro i _
      exact ⟨Int.floor_le (xy.2 i), Int.lt_floor_add_one (xy.2 i)⟩
    have hdu : ‖xy.1 - intToEuclid u‖ ≤ Real.sqrt (2 * (ℓ : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using norm_sub_le_sqrt_of_mem_unitCube hxu
    have hdv : ‖xy.2 - intToEuclid v‖ ≤ Real.sqrt (2 * (ℓ : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using norm_sub_le_sqrt_of_mem_unitCube hyv
    have hmem_of_norm : ∀ w : Fin (2 * ℓ) → ℤ, ‖intToEuclid w‖ ≤ (R : ℝ) →
        w ∈ intBall (2 * ℓ) R := by
      intro w hw
      rw [mem_intBall_iff]
      have hsq : (sqNorm w : ℝ) ≤ (R : ℝ) ^ 2 := by
        rw [← norm_sq_intToEuclid]
        nlinarith [norm_nonneg (intToEuclid w)]
      exact_mod_cast hsq
    have huB : u ∈ intBall (2 * ℓ) R := by
      apply hmem_of_norm
      have h1 : ‖intToEuclid u‖ = ‖xy.1 - (xy.1 - intToEuclid u)‖ := by simp
      have h2 : ‖xy.1 - (xy.1 - intToEuclid u)‖ ≤ ‖xy.1‖ + ‖xy.1 - intToEuclid u‖ :=
        norm_sub_le _ _
      have hsqrt_nn : 0 ≤ Real.sqrt (2 * (ℓ : ℝ)) := Real.sqrt_nonneg _
      linarith
    have hvB : v ∈ intBall (2 * ℓ) R := by
      apply hmem_of_norm
      have h1 : ‖intToEuclid v‖ = ‖xy.2 - (xy.2 - intToEuclid v)‖ := by simp
      have h2 : ‖xy.2 - (xy.2 - intToEuclid v)‖ ≤ ‖xy.2‖ + ‖xy.2 - intToEuclid v‖ :=
        norm_sub_le _ _
      have hsqrt_nn : 0 ≤ Real.sqrt (2 * (ℓ : ℝ)) := Real.sqrt_nonneg _
      linarith
    have huvB : u + v ∈ intBall (2 * ℓ) R := by
      apply hmem_of_norm
      have hadd : intToEuclid (u + v) = intToEuclid u + intToEuclid v := by
        ext i
        simp [intToEuclid]
      rw [hadd]
      have h1 : ‖intToEuclid u + intToEuclid v‖ =
          ‖(xy.1 + xy.2) - ((xy.1 - intToEuclid u) + (xy.2 - intToEuclid v))‖ := by
        congr 1; abel
      have h2 : ‖(xy.1 + xy.2) - ((xy.1 - intToEuclid u) + (xy.2 - intToEuclid v))‖ ≤
          ‖xy.1 + xy.2‖ + ‖(xy.1 - intToEuclid u) + (xy.2 - intToEuclid v)‖ :=
        norm_sub_le _ _
      have h3 : ‖(xy.1 - intToEuclid u) + (xy.2 - intToEuclid v)‖ ≤
          ‖xy.1 - intToEuclid u‖ + ‖xy.2 - intToEuclid v‖ :=
        norm_add_le _ _
      linarith
    rw [Set.mem_iUnion₂]
    refine ⟨(u, v), ?_, ⟨hxu, hyv⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huB, hvB⟩, huvB⟩
  calc
    volume (ballPairsSet (2 * ℓ) r')
        ≤ volume (⋃ uv ∈ intBallPairs (2 * ℓ) R, (unitCube uv.1 ×ˢ unitCube uv.2)) :=
          measure_mono hsub
    _ ≤ ∑ uv ∈ intBallPairs (2 * ℓ) R, volume (unitCube uv.1 ×ˢ unitCube uv.2) :=
          measure_biUnion_finset_le _ _
    _ = ∑ _uv ∈ intBallPairs (2 * ℓ) R, (1 : ENNReal) := by
          apply Finset.sum_congr rfl
          intro uv _
          rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitCube, volume_unitCube, mul_one]
    _ = ((intBallPairs (2 * ℓ) R).card : ENNReal) := by simp

/-- Explicit linear isometry splitting `ℝ^{2ℓ}` into `ℝ^2 × ℝ^{2(ℓ-1)}`. -/
private noncomputable def split2Equiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 * (ℓ - 1)))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * ℓ)) := by
  have hcard : 2 + 2 * (ℓ - 1) = 2 * ℓ := by omega
  let e : Fin 2 ⊕ Fin (2 * (ℓ - 1)) ≃ Fin (2 * ℓ) :=
    finSumFinEquiv.trans (finCongr hcard)
  refine
    { toFun := fun w => WithLp.toLp 2 (fun i : Fin (2 * ℓ) =>
        match e.symm i with
        | Sum.inl j => (WithLp.ofLp w).1 j
        | Sum.inr k => (WithLp.ofLp w).2 k)
      invFun := fun z => WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin 2 => z (e (Sum.inl j))),
         WithLp.toLp 2 (fun k : Fin (2 * (ℓ - 1)) => z (e (Sum.inr k))))
      left_inv := fun w => by
        apply WithLp.ofLp_injective 2
        ext i
        · simp [e]
        · simp [e]
      right_inv := fun z => by
        ext i
        rcases h : e.symm i with j | k
        · have hi : e (Sum.inl j) = i := ((Equiv.symm_apply_eq e).mp h).symm
          simp [h, hi]
        · have hi : e (Sum.inr k) = i := ((Equiv.symm_apply_eq e).mp h).symm
          simp [h, hi]
      map_add' := fun w₁ w₂ => by
        ext i
        rcases h : e.symm i with j | k <;> simp [h]
      map_smul' := fun c w => by
        ext i
        rcases h : e.symm i with j | k <;> simp [h]
      norm_map' := fun w => by
        change ‖WithLp.toLp 2 (fun i : Fin (2 * ℓ) =>
            match e.symm i with
            | Sum.inl j => (WithLp.ofLp w).1 j
            | Sum.inr k => (WithLp.ofLp w).2 k)‖ = ‖w‖
        have hsq :
            ‖WithLp.toLp 2 (fun i : Fin (2 * ℓ) =>
              match e.symm i with
              | Sum.inl j => (WithLp.ofLp w).1 j
              | Sum.inr k => (WithLp.ofLp w).2 k)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          rw [WithLp.prod_norm_sq_eq_of_L2]
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          have hsum := Fintype.sum_equiv e.symm
            (fun i : Fin (2 * ℓ) =>
              ‖match e.symm i with
                | Sum.inl j => (WithLp.ofLp w).1 j
                | Sum.inr k => (WithLp.ofLp w).2 k‖ ^ 2)
            (fun s : Fin 2 ⊕ Fin (2 * (ℓ - 1)) =>
              match s with
              | Sum.inl j => ‖(WithLp.ofLp w).1 j‖ ^ 2
              | Sum.inr k => ‖(WithLp.ofLp w).2 k‖ ^ 2)
            (fun i => by cases e.symm i <;> rfl)
          rw [hsum, Fintype.sum_sum_type]
          rfl
        nlinarith [norm_nonneg w,
          norm_nonneg (WithLp.toLp 2 (fun i : Fin (2 * ℓ) =>
            match e.symm i with
            | Sum.inl j => (WithLp.ofLp w).1 j
            | Sum.inr k => (WithLp.ofLp w).2 k))] }

private lemma split2Equiv_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin (2 * (ℓ - 1)))) :
    split2Equiv hℓ (WithLp.toLp 2 (p, q)) ⟨0, by omega⟩ = p 0 := by
  have hcard : 2 + 2 * (ℓ - 1) = 2 * ℓ := by omega
  let e : Fin 2 ⊕ Fin (2 * (ℓ - 1)) ≃ Fin (2 * ℓ) :=
    finSumFinEquiv.trans (finCongr hcard)
  have he0 : e (Sum.inl 0) = ⟨0, by omega⟩ := by
    ext
    simp [e, finSumFinEquiv]
  have hsymm : e.symm ⟨0, by omega⟩ = Sum.inl 0 := by
    rw [← he0, Equiv.symm_apply_apply]
  change (match e.symm ⟨0, by omega⟩ with
    | Sum.inl j => p j
    | Sum.inr k => q k) = p 0
  rw [hsymm]

/-- Elementary Bernoulli inequality `(1 - x)^n ≥ 1 - n * x` for `x ≤ 1`. -/
theorem bernoulli_sub {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- Volume lower bound on the half-cap `{z ∈ B_{2ℓ}(r') : z_0 ≥ r'/2}` via a 2D-slice cylinder
and Bernoulli's inequality (zero Gamma functions, zero Wendel/Gautschi). -/
private lemma vol_halfCap_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {r' : ℝ} (hr' : 0 < r') :
    ENNReal.ofReal ((1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
      ((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)))) ≤
      volume { z : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖z‖ ≤ r' ∧ r' / 2 ≤ z ⟨0, by omega⟩ } := by
  set h : ℝ := r' / (4 * (ℓ : ℝ))
  have hh_pos : 0 < h := by positivity
  set radSq : ℝ := (3 / 4 : ℝ) - 1 / (2 * (ℓ : ℝ))
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hradSq_pos : 0 < radSq := by
    have : 1 / (2 * (ℓ : ℝ)) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    simp only [radSq]
    linarith
  set ρ : ℝ := r' * Real.sqrt radSq
  have hρ_nn : 0 ≤ ρ := by positivity
  set S₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun j : Fin 2 =>
      if j = 0 then Set.Icc (r' / 2) (r' / 2 + h) else Set.Icc (-h) h)
  set S' : Set (EuclideanSpace ℝ (Fin (2 * (ℓ - 1)))) :=
    Metric.closedBall 0 ρ
  have hS₂_meas : MeasurableSet S₂ := by
    have hpi : MeasurableSet (Set.univ.pi (fun j : Fin 2 =>
        if j = 0 then Set.Icc (r' / 2) (r' / 2 + h) else Set.Icc (-h) h)) :=
      MeasurableSet.univ_pi (fun j => by split_ifs <;> exact measurableSet_Icc)
    exact hpi.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have hS'_meas : MeasurableSet S' := measurableSet_closedBall
  have hvol_S₂ : volume S₂ = ENNReal.ofReal (2 * h ^ 2) := by
    have hpi : MeasurableSet (Set.univ.pi (fun j : Fin 2 =>
        if j = 0 then Set.Icc (r' / 2) (r' / 2 + h) else Set.Icc (-h) h)) :=
      MeasurableSet.univ_pi (fun j => by split_ifs <;> exact measurableSet_Icc)
    dsimp only [S₂]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hpi.nullMeasurableSet]
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, Real.volume_Icc]
    have h1 : r' / 2 + h - r' / 2 = h := by ring
    have h2 : h - -h = 2 * h := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (le_of_lt hh_pos)]
    congr 1
    ring
  have hℓ1 : 1 ≤ ℓ - 1 := by omega
  have hvol_S' : volume S' =
      ENNReal.ofReal (ρ ^ (2 * (ℓ - 1)) * (Real.pi ^ (ℓ - 1) / ((ℓ - 1).factorial : ℝ))) :=
    volume_closedBall_even hℓ1 0 ρ hρ_nn
  let Φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 * (ℓ - 1))) →
      EuclideanSpace ℝ (Fin (2 * ℓ)) :=
    fun pq => split2Equiv hℓ (WithLp.toLp 2 pq)
  let Φ_inv : EuclideanSpace ℝ (Fin (2 * ℓ)) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 * (ℓ - 1))) :=
    fun z => WithLp.ofLp ((split2Equiv hℓ).symm z)
  have hΦ_inv_mp : MeasurePreserving Φ_inv :=
    (WithLp.volume_preserving_ofLp _ _).comp (split2Equiv hℓ).symm.measurePreserving
  have hpre_sub : Φ_inv ⁻¹' (S₂ ×ˢ S') ⊆
      { z : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖z‖ ≤ r' ∧ r' / 2 ≤ z ⟨0, by omega⟩ } := by
    intro z hz
    set pq := Φ_inv z
    have hp : pq.1 ∈ S₂ := hz.1
    have hq : pq.2 ∈ S' := hz.2
    have hz_eq : z = Φ pq := by
      simp [Φ, pq, Φ_inv]
    have hp0 : r' / 2 ≤ pq.1 0 ∧ pq.1 0 ≤ r' / 2 + h := by
      simpa using hp 0 (Set.mem_univ 0)
    have hp1 : -h ≤ pq.1 1 ∧ pq.1 1 ≤ h := by
      have h1 := hp 1 (Set.mem_univ 1)
      simpa using h1
    have hq_norm : ‖pq.2‖ ≤ ρ := by
      simpa [S', Metric.mem_closedBall, dist_zero_right] using hq
    constructor
    · have hnorm_z : ‖z‖ ^ 2 = ‖pq.1‖ ^ 2 + ‖pq.2‖ ^ 2 := by
        rw [hz_eq]
        change ‖split2Equiv hℓ (WithLp.toLp 2 pq)‖ ^ 2 = _
        rw [(split2Equiv hℓ).norm_map, WithLp.prod_norm_sq_eq_of_L2]
        rfl
      have hp_norm_sq : ‖pq.1‖ ^ 2 = (pq.1 0) ^ 2 + (pq.1 1) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
          Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have h0sq : (pq.1 0) ^ 2 ≤ (r' / 2 + h) ^ 2 := by nlinarith
      have h1sq : (pq.1 1) ^ 2 ≤ h ^ 2 := by nlinarith
      have hqsq : ‖pq.2‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg pq.2]
      have hρsq : ρ ^ 2 = (r') ^ 2 * radSq := by
        simp only [ρ, mul_pow, Real.sq_sqrt (le_of_lt hradSq_pos)]
      have hkey : (r' / 2 + h) ^ 2 + h ^ 2 + (r') ^ 2 * radSq ≤ (r') ^ 2 := by
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
        have hdiff : (r') ^ 2 - ((r' / 2 + h) ^ 2 + h ^ 2 + (r') ^ 2 * radSq) =
            (r') ^ 2 * (2 * (ℓ : ℝ) - 1) / (8 * (ℓ : ℝ) ^ 2) := by
          simp only [h, radSq]
          field_simp
          ring
        have hnn : 0 ≤ (r') ^ 2 * (2 * (ℓ : ℝ) - 1) / (8 * (ℓ : ℝ) ^ 2) := by
          have : 0 ≤ 2 * (ℓ : ℝ) - 1 := by linarith
          positivity
        linarith
      have hsq_le : ‖z‖ ^ 2 ≤ (r') ^ 2 := by linarith
      nlinarith [norm_nonneg z]
    · rw [hz_eq]
      change r' / 2 ≤ split2Equiv hℓ (WithLp.toLp 2 (pq.1, pq.2)) ⟨0, by omega⟩
      rw [split2Equiv_zero hℓ pq.1 pq.2]
      exact hp0.1
  have hvol_cyl : volume (Φ_inv ⁻¹' (S₂ ×ˢ S')) =
      ENNReal.ofReal (2 * h ^ 2 * (ρ ^ (2 * (ℓ - 1)) * (Real.pi ^ (ℓ - 1) / ((ℓ - 1).factorial : ℝ)))) := by
    rw [hΦ_inv_mp.measure_preimage (hS₂_meas.prod hS'_meas).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_S₂, hvol_S']
    rw [← ENNReal.ofReal_mul (by positivity)]
  have halg :
      (1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
        ((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) ≤
      2 * h ^ 2 * (ρ ^ (2 * (ℓ - 1)) * (Real.pi ^ (ℓ - 1) / ((ℓ - 1).factorial : ℝ))) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hfac : (ℓ.factorial : ℝ) = (ℓ : ℝ) * ((ℓ - 1).factorial : ℝ) := by
      have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
      have hnat : ℓ.factorial = ℓ * (ℓ - 1).factorial := by
        conv_lhs => rw [hℓ_eq, Nat.factorial_succ]
        rw [← hℓ_eq]
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < ((ℓ - 1).factorial : ℝ) := by positivity
    have hρ_pow : ρ ^ (2 * (ℓ - 1)) = (r') ^ (2 * (ℓ - 1)) * radSq ^ (ℓ - 1) := by
      rw [mul_pow, pow_mul (Real.sqrt radSq), Real.sq_sqrt (le_of_lt hradSq_pos)]
    have hrad_factor : radSq = (3 / 4 : ℝ) * (1 - 2 / (3 * (ℓ : ℝ))) := by
      simp only [radSq]
      field_simp
      ring
    have hbern : (1 / 3 : ℝ) ≤ (1 - 2 / (3 * (ℓ : ℝ))) ^ (ℓ - 1) := by
      have hx1 : 2 / (3 * (ℓ : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h1 := bernoulli_sub hx1 (ℓ - 1)
      have h2 : 1 - ((ℓ - 1 : ℕ) : ℝ) * (2 / (3 * (ℓ : ℝ))) =
          1 / 3 + 2 / (3 * (ℓ : ℝ)) := by
        have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
        rw [hcast]
        field_simp
        ring
      rw [h2] at h1
      have hpos_rem : 0 ≤ 2 / (3 * (ℓ : ℝ)) := by positivity
      linarith
    have hrad_pow : (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (ℓ - 1) ≤ radSq ^ (ℓ - 1) := by
      rw [hrad_factor, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left hbern (by positivity)
    have hr_pow : (r') ^ 2 * (r') ^ (2 * (ℓ - 1)) = (r') ^ (2 * ℓ) := by
      rw [← pow_add]
      congr 1
      omega
    have hpi_pow : Real.pi ^ ℓ = Real.pi * Real.pi ^ (ℓ - 1) := by
      have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [hℓ_eq, pow_succ']
    have h34_pow : (3 / 4 : ℝ) ^ ℓ = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (ℓ - 1) := by
      have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [hℓ_eq, pow_succ']
    rw [hρ_pow]
    calc
      (1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
          ((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)))
          = (1 / (18 * Real.pi * (ℓ : ℝ))) * ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (ℓ - 1)) *
              (((r') ^ 2 * (r') ^ (2 * (ℓ - 1))) *
                ((Real.pi * Real.pi ^ (ℓ - 1)) / ((ℓ : ℝ) * ((ℓ - 1).factorial : ℝ)))) := by
            rw [h34_pow, hr_pow, hpi_pow, hfac]
      _ = (2 * h ^ 2) * (((r') ^ (2 * (ℓ - 1)) * ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (ℓ - 1))) *
            (Real.pi ^ (ℓ - 1) / ((ℓ - 1).factorial : ℝ))) := by
            simp only [h]
            field_simp
            ring
      _ ≤ (2 * h ^ 2) * (((r') ^ (2 * (ℓ - 1)) * radSq ^ (ℓ - 1)) *
            (Real.pi ^ (ℓ - 1) / ((ℓ - 1).factorial : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hrad_pow (by positivity)
  calc
    ENNReal.ofReal ((1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
        ((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))))
        ≤ ENNReal.ofReal (2 * h ^ 2 * (ρ ^ (2 * (ℓ - 1)) *
            (Real.pi ^ (ℓ - 1) / ((ℓ - 1).factorial : ℝ)))) :=
          ENNReal.ofReal_le_ofReal halg
    _ = volume (Φ_inv ⁻¹' (S₂ ×ˢ S')) := hvol_cyl.symm
    _ ≤ volume { z : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖z‖ ≤ r' ∧ r' / 2 ≤ z ⟨0, by omega⟩ } :=
          measure_mono hpre_sub

/-- Rotation-invariant fiber lower bound: for every `x` with `‖x‖ ≤ r'`, the set
`{y : ‖y‖ ≤ r' ∧ ‖x + y‖ ≤ r'}` contains an isometric copy of the half-cap. -/
private lemma vol_fiber_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {r' : ℝ} (hr' : 0 < r')
    {x : EuclideanSpace ℝ (Fin (2 * ℓ))} (hx : ‖x‖ ≤ r') :
    ENNReal.ofReal ((1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
      ((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)))) ≤
      volume { y : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖y‖ ≤ r' ∧ ‖x + y‖ ≤ r' } := by
  refine le_trans (vol_halfCap_ge hℓ hr') ?_
  by_cases hx0 : x = 0
  · subst hx0
    apply measure_mono
    intro z hz
    simpa using hz.1
  · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set e₀ : EuclideanSpace ℝ (Fin (2 * ℓ)) := (-(‖x‖⁻¹)) • x
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hxn_pos)]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * ℓ))) = Fintype.card (Fin (2 * ℓ)) := by
      simp [finrank_euclideanSpace]
    let i₀ : Fin (2 * ℓ) := ⟨0, by omega⟩
    let s : Set (Fin (2 * ℓ)) := {i₀}
    let v : Fin (2 * ℓ) → EuclideanSpace ℝ (Fin (2 * ℓ)) := fun _ => e₀
    have hortho : Orthonormal ℝ (s.domRestrict v) := by
      constructor
      · intro a
        exact he₀_norm
      · intro a b hab
        exfalso
        apply hab
        have ha : a.1 = i₀ := Set.mem_singleton_iff.mp a.2
        have hb : b.1 = i₀ := Set.mem_singleton_iff.mp b.2
        exact Subtype.ext (ha.trans hb.symm)
    obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b i₀ = e₀ := hb i₀ (Set.mem_singleton i₀)
    have hsub : b.repr ⁻¹' { z : EuclideanSpace ℝ (Fin (2 * ℓ)) |
        ‖z‖ ≤ r' ∧ r' / 2 ≤ z i₀ } ⊆
        { y : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖y‖ ≤ r' ∧ ‖x + y‖ ≤ r' } := by
      intro y hy
      rcases hy with ⟨hy_norm, hy0⟩
      have hyn : ‖y‖ ≤ r' := by simpa using hy_norm
      refine ⟨hyn, ?_⟩
      have hx_eq : x = (-‖x‖) • b i₀ := by
        rw [hb0]
        simp only [e₀, smul_smul]
        have : (-‖x‖) * (-(‖x‖⁻¹)) = 1 := by
          rw [neg_mul_neg, mul_inv_cancel₀ (ne_of_gt hxn_pos)]
        rw [this, one_smul]
      have hinner : inner ℝ x y = (-‖x‖) * (b.repr y i₀) := by
        conv_lhs => rw [hx_eq]
        rw [real_inner_smul_left]
        congr 1
        exact (b.repr_apply_apply y i₀).symm
      have hsq : ‖x + y‖ ^ 2 ≤ (r') ^ 2 := by
        rw [norm_add_sq_real, hinner]
        have h1 : ‖y‖ ^ 2 ≤ (r') ^ 2 := by nlinarith [norm_nonneg y]
        have h2 : ‖x‖ ^ 2 + 2 * ((-‖x‖) * b.repr y i₀) ≤ 0 := by
          nlinarith [norm_nonneg x]
        linarith
      nlinarith [norm_nonneg (x + y)]
    have hmeas : MeasurableSet { z : EuclideanSpace ℝ (Fin (2 * ℓ)) |
        ‖z‖ ≤ r' ∧ r' / 2 ≤ z i₀ } := by
      have h1 : MeasurableSet { z : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖z‖ ≤ r' } :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      have h2 : MeasurableSet { z : EuclideanSpace ℝ (Fin (2 * ℓ)) | r' / 2 ≤ z i₀ } :=
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
      exact h1.inter h2
    calc
      volume { z : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖z‖ ≤ r' ∧ r' / 2 ≤ z i₀ }
          = volume (b.repr ⁻¹' { z : EuclideanSpace ℝ (Fin (2 * ℓ)) |
              ‖z‖ ≤ r' ∧ r' / 2 ≤ z i₀ }) :=
            (b.repr.measurePreserving.measure_preimage hmeas.nullMeasurableSet).symm
      _ ≤ volume { y : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖y‖ ≤ r' ∧ ‖x + y‖ ≤ r' } :=
            measure_mono hsub

/-- Lower bound on the integer ball sum-pair count `intBallPairs (2 * ℓ) R`. -/
theorem card_intBallPairs_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (R : ℕ) {r' : ℝ}
    (hr'_pos : 0 < r') (hr'_le : r' + 2 * Real.sqrt (2 * (ℓ : ℝ)) ≤ (R : ℝ)) :
    (1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
      (((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) ^ 2) ≤
      ((intBallPairs (2 * ℓ) R).card : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  set V : ℝ := (r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))
  have hV_nn : 0 ≤ V := by positivity
  set c₀ : ℝ := (1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ * V
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hprod : ENNReal.ofReal (c₀ * V) ≤ volume (ballPairsSet (2 * ℓ) r') := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_ballPairsSet (2 * ℓ) r')]
    have hle_lintegral :
        ∫⁻ _x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * ℓ))) r', ENNReal.ofReal c₀ ≤
          ∫⁻ x, volume (Prod.mk x ⁻¹' ballPairsSet (2 * ℓ) r') := by
      calc
        ∫⁻ _x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * ℓ))) r', ENNReal.ofReal c₀
            ≤ ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * ℓ))) r',
                volume (Prod.mk x ⁻¹' ballPairsSet (2 * ℓ) r') := by
              apply setLIntegral_mono' measurableSet_closedBall
              intro x hx
              have hxn : ‖x‖ ≤ r' := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
              have hset : Prod.mk x ⁻¹' ballPairsSet (2 * ℓ) r' =
                  { y : EuclideanSpace ℝ (Fin (2 * ℓ)) | ‖y‖ ≤ r' ∧ ‖x + y‖ ≤ r' } := by
                ext y
                simp [ballPairsSet, hxn]
              rw [hset]
              exact vol_fiber_ge hℓ hr'_pos hxn
        _ ≤ ∫⁻ x, volume (Prod.mk x ⁻¹' ballPairsSet (2 * ℓ) r') :=
              setLIntegral_le_lintegral _ _
    rw [setLIntegral_const, volume_closedBall_even hℓ1 0 r' (le_of_lt hr'_pos),
      ← ENNReal.ofReal_mul hc₀_nn] at hle_lintegral
    exact hle_lintegral
  have hcard_enn : ENNReal.ofReal (c₀ * V) ≤ ((intBallPairs (2 * ℓ) R).card : ENNReal) :=
    le_trans hprod (vol_ballPairs_le_card_intBallPairs R hr'_le)
  have hcard_real : c₀ * V ≤ ((intBallPairs (2 * ℓ) R).card : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hcard_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc₀_nn hV_nn), ENNReal.toReal_natCast] at h
  have hpi_lt : 18 * Real.pi < 60 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hconst : (1 / (60 * (ℓ : ℝ))) ≤ 1 / (18 * Real.pi * (ℓ : ℝ)) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    nlinarith
  calc
    (1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ * V ^ 2
        ≤ (1 / (18 * Real.pi * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ * V ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = c₀ * V := by simp only [c₀]; ring
    _ ≤ ((intBallPairs (2 * ℓ) R).card : ℝ) := hcard_real

end FiniteCorners
