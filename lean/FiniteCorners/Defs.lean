import Mathlib

namespace FiniteCorners

/-- A finite subset `A ⊆ G × G` of an additive abelian group is `CornerFreeGroup` if it contains
no non-trivial corner `((a, b), (a + d, b), (a, b + d))` with `d ≠ 0`. -/
def CornerFreeGroup {G : Type*} [AddCommGroup G] (A : Finset (G × G)) : Prop :=
  ∀ a b d : G, d ≠ 0 → ¬ ((a, b) ∈ A ∧ (a + d, b) ∈ A ∧ (a, b + d) ∈ A)

/-- Exact integer squared Euclidean norm on `Fin D → ℤ`. -/
def sqNorm {D : ℕ} (u : Fin D → ℤ) : ℤ :=
  ∑ i : Fin D, (u i) ^ 2

/-- Finite set of lattice points in `ℤ^D` of Euclidean norm at most `R`. -/
noncomputable def intBall (D R : ℕ) : Finset (Fin D → ℤ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun u => sqNorm u ≤ (R : ℤ) ^ 2)

/-- Finite set of lattice points in `intBall D R` congruent to `u` modulo `m` in every coordinate. -/
noncomputable def cosetBall (D m R : ℕ) (u : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  (intBall D R).filter (fun w => ∀ i : Fin D, (m : ℤ) ∣ (w i - u i))

/-- Finite set of pairs `(u, v)` in `intBall D R` whose sum `u + v` also lies in `intBall D R`. -/
noncomputable def intBallPairs (D R : ℕ) : Finset ((Fin D → ℤ) × (Fin D → ℤ)) :=
  (intBall D R ×ˢ intBall D R).filter (fun uv => uv.1 + uv.2 ∈ intBall D R)

/-- Integer linear form `u₀ + ∑_{i ≠ 0} (b i).val * uᵢ` with leading coefficient `1`, enabling
zero-coprimality projection onto `ZMod p × (Fin D → ZMod m)`. -/
def linForm {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u : Fin D → ℤ) : ℤ :=
  u ⟨0, hD⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hD⟩, ((b i).val : ℤ) * u i

/-- Remainder of `linForm hD b u` modulo `p` in `ZMod p`. -/
def remForm {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u : Fin D → ℤ) : ZMod p :=
  (linForm hD b u : ZMod p)

/-- Quotient-coordinate projection `ℤ^D → (Fin D → ZMod m)` replacing coordinate `0` by
`⌊linForm hD b u / p⌋ mod m`. Works uniformly for all `m` and `p` even when `p ∣ m`. -/
def projGroup {D p : ℕ} (m : ℕ) (hD : 1 ≤ D) (b : Fin D → ZMod p) (u : Fin D → ℤ) :
    Fin D → ZMod m :=
  fun i => if i = ⟨0, hD⟩ then ((linForm hD b u / (p : ℤ)) : ZMod m) else (u i : ZMod m)

theorem sqNorm_nonneg {D : ℕ} (u : Fin D → ℤ) : 0 ≤ sqNorm u := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (u i))

theorem sqNorm_eq_zero_iff {D : ℕ} (u : Fin D → ℤ) : sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin D)), (u j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h
    exact sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))
  · rintro rfl
    simp [sqNorm]

theorem sqNorm_pos_of_ne_zero {D : ℕ} {u : Fin D → ℤ} (hu : u ≠ 0) : 1 ≤ sqNorm u := by
  have hge : 0 ≤ sqNorm u := sqNorm_nonneg u
  have hne : sqNorm u ≠ 0 := mt (sqNorm_eq_zero_iff u).mp hu
  omega

theorem mem_intBall_iff {D R : ℕ} (u : Fin D → ℤ) :
    u ∈ intBall D R ↔ sqNorm u ≤ (R : ℤ) ^ 2 := by
  simp only [intBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hle i
  have hi : (u i) ^ 2 ≤ sqNorm u :=
    Finset.single_le_sum (f := fun j => (u j) ^ 2) (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  have hsq : (u i) ^ 2 ≤ (R : ℤ) ^ 2 := le_trans hi hle
  have habs : |u i| ≤ (R : ℤ) := by
    have h1 : |u i| ^ 2 ≤ ((R : ℤ)) ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (u i)]
  exact abs_le.mp habs

theorem sqNorm_sub_le_four_mul {D R : ℕ} {u v : Fin D → ℤ}
    (hu : u ∈ intBall D R) (hv : v ∈ intBall D R) :
    sqNorm (u - v) ≤ 4 * (R : ℤ) ^ 2 := by
  have hu' : sqNorm u ≤ (R : ℤ) ^ 2 := (mem_intBall_iff u).mp hu
  have hv' : sqNorm v ≤ (R : ℤ) ^ 2 := (mem_intBall_iff v).mp hv
  have hpara : sqNorm (u - v) + sqNorm (u + v) = 2 * sqNorm u + 2 * sqNorm v := by
    simp only [sqNorm, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnn : 0 ≤ sqNorm (u + v) := sqNorm_nonneg (u + v)
  linarith

theorem sqNorm_parallelogram {D : ℕ} (w Δ : Fin D → ℤ) :
    sqNorm (w + Δ) + sqNorm (w - Δ) = 2 * sqNorm w + 2 * sqNorm Δ := by
  simp only [sqNorm, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem linForm_add {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u v : Fin D → ℤ) :
    linForm hD b (u + v) = linForm hD b u + linForm hD b v := by
  unfold linForm
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem linForm_sub {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u v : Fin D → ℤ) :
    linForm hD b (u - v) = linForm hD b u - linForm hD b v := by
  unfold linForm
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem linForm_const_mul {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (c : ℤ) (u : Fin D → ℤ) :
    linForm hD b (fun i => c * u i) = c * linForm hD b u := by
  unfold linForm
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem remForm_add {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u v : Fin D → ℤ) :
    remForm hD b (u + v) = remForm hD b u + remForm hD b v := by
  simp only [remForm, linForm_add, Int.cast_add]

theorem int_emod_eq_of_zmod_eq {p : ℕ} {x y : ℤ}
    (h : (x : ZMod p) = (y : ZMod p)) : x % (p : ℤ) = y % (p : ℤ) := by
  have h0 : ((y - x : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr h.symm
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (y - x) p).mp h0 with ⟨k, hk⟩
  have hy : y = x + (p : ℤ) * k := by linarith
  rw [hy, Int.add_mul_emod_self_left]

/-- Zero-coprimality collision characterization: if `remForm` and `projGroup` coincide on `u` and
`w`, then `w - u` is divisible by `m` in every coordinate and `z = (w - u) / m` lies in the
modulo-`p` kernel of `linForm hD b`. Holds even when `p ∣ m`. -/
theorem collision_gives_coset_ker {D p m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (b : Fin D → ZMod p) {u w : Fin D → ℤ}
    (hrem : remForm hD b u = remForm hD b w)
    (hproj : projGroup m hD b u = projGroup m hD b w) :
    (∀ i : Fin D, (m : ℤ) ∣ (w i - u i)) ∧
      ((linForm hD b (fun i => (w i - u i) / (m : ℤ)) : ℤ) : ZMod p) = 0 := by
  set i₀ : Fin D := ⟨0, hD⟩
  have hmod_eq : linForm hD b u % (p : ℤ) = linForm hD b w % (p : ℤ) :=
    int_emod_eq_of_zmod_eq hrem
  have hdiv_diff : linForm hD b (w - u) =
      (p : ℤ) * (linForm hD b w / (p : ℤ) - linForm hD b u / (p : ℤ)) := by
    rw [linForm_sub]
    have hu_eq := Int.mul_ediv_add_emod (linForm hD b u) (p : ℤ)
    have hw_eq := Int.mul_ediv_add_emod (linForm hD b w) (p : ℤ)
    linarith
  have hq_zmod : ((linForm hD b u / (p : ℤ)) : ZMod m) = ((linForm hD b w / (p : ℤ)) : ZMod m) := by
    have h0 := congrFun hproj i₀
    simpa [projGroup, i₀] using h0
  have hq_dvd : (m : ℤ) ∣ (linForm hD b w / (p : ℤ) - linForm hD b u / (p : ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    exact sub_eq_zero.mpr hq_zmod.symm
  rcases hq_dvd with ⟨k, hk⟩
  have hL_eq : linForm hD b (w - u) = (m : ℤ) * ((p : ℤ) * k) := by
    rw [hdiv_diff, hk]
    ring
  have hdvd_ne : ∀ i : Fin D, i ≠ i₀ → (m : ℤ) ∣ (w i - u i) := by
    intro i hi
    have hpi := congrFun hproj i
    have hz : (u i : ZMod m) = (w i : ZMod m) := by
      simpa [projGroup, i₀, hi] using hpi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    exact sub_eq_zero.mpr hz.symm
  have hdvd_all : ∀ i : Fin D, (m : ℤ) ∣ (w i - u i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hsum_dvd : (m : ℤ) ∣ ∑ j ∈ Finset.univ.erase i₀, ((b j).val : ℤ) * (w j - u j) := by
        apply Finset.dvd_sum
        intro j hj
        exact dvd_mul_of_dvd_right (hdvd_ne j (Finset.mem_erase.mp hj).1) _
      have hL_dvd : (m : ℤ) ∣ linForm hD b (w - u) := ⟨(p : ℤ) * k, hL_eq⟩
      have hsub_eq : w i₀ - u i₀ =
          linForm hD b (w - u) - ∑ j ∈ Finset.univ.erase i₀, ((b j).val : ℤ) * (w j - u j) := by
        unfold linForm
        simp only [Pi.sub_apply]
        ring
      rw [hsub_eq]
      exact dvd_sub hL_dvd hsum_dvd
    · exact hdvd_ne i hi
  refine ⟨hdvd_all, ?_⟩
  set z : Fin D → ℤ := fun i => (w i - u i) / (m : ℤ)
  have hwu : w - u = fun i => (m : ℤ) * z i := by
    funext i
    simp only [Pi.sub_apply, z]
    exact (Int.mul_ediv_cancel' (hdvd_all i)).symm
  have hmul_eq : (m : ℤ) * linForm hD b z = (m : ℤ) * ((p : ℤ) * k) := by
    rw [← linForm_const_mul hD b (m : ℤ) z, ← hwu]
    exact hL_eq
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  have hLz : linForm hD b z = (p : ℤ) * k := mul_left_cancel₀ hm_ne hmul_eq
  rw [hLz]
  simp

/-- Fiber sum compatibility: on a fixed `(remForm u, remForm v) = (θ₁, θ₂)` fiber, equal sums in
`projGroup` imply equal `remForm` AND equal `projGroup` on the integer vector sums `u₁ + v₀` and
`u₀ + v₂` (because the carry `⌊(r₁ + r₂) / p⌋` depends only on the fixed remainders `r₁, r₂`). -/
theorem fiber_sum_compat {D p m : ℕ} (hD : 1 ≤ D) (hp : 0 < p)
    (b : Fin D → ZMod p) {u₀ v₀ u₁ v₂ : Fin D → ℤ}
    (hru : remForm hD b u₁ = remForm hD b u₀)
    (hrv : remForm hD b v₂ = remForm hD b v₀)
    (hsum : projGroup m hD b u₁ + projGroup m hD b v₀ = projGroup m hD b u₀ + projGroup m hD b v₂) :
    remForm hD b (u₁ + v₀) = remForm hD b (u₀ + v₂) ∧
      projGroup m hD b (u₁ + v₀) = projGroup m hD b (u₀ + v₂) := by
  set i₀ : Fin D := ⟨0, hD⟩
  constructor
  · rw [remForm_add, remForm_add, hru, hrv]
  · funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [projGroup, i₀, ite_true]
      have hru_mod : linForm hD b u₁ % (p : ℤ) = linForm hD b u₀ % (p : ℤ) :=
        int_emod_eq_of_zmod_eq hru
      have hrv_mod : linForm hD b v₂ % (p : ℤ) = linForm hD b v₀ % (p : ℤ) :=
        int_emod_eq_of_zmod_eq hrv
      have hp_ne : (p : ℤ) ≠ 0 := by omega
      have hsplit : ∀ x y : ℤ,
          (x + y) / (p : ℤ) = x / (p : ℤ) + y / (p : ℤ) + (x % (p : ℤ) + y % (p : ℤ)) / (p : ℤ) := by
        intro x y
        have hx := Int.mul_ediv_add_emod x (p : ℤ)
        have hy := Int.mul_ediv_add_emod y (p : ℤ)
        have hxy : x + y = (p : ℤ) * (x / (p : ℤ) + y / (p : ℤ)) + (x % (p : ℤ) + y % (p : ℤ)) := by
          linarith
        rw [hxy, Int.mul_add_ediv_left _ _ hp_ne]
      rw [linForm_add, linForm_add, hsplit (linForm hD b u₁) (linForm hD b v₀), hsplit (linForm hD b u₀) (linForm hD b v₂), hru_mod, ← hrv_mod]
      push_cast
      have h0 := congrFun hsum i₀
      simp only [Pi.add_apply, projGroup, i₀, ite_true] at h0
      rw [h0]
    · simp only [projGroup, i₀, hi, ite_false, Pi.add_apply, Int.cast_add]
      have hi_eq := congrFun hsum i
      simpa [Pi.add_apply, projGroup, i₀, hi] using hi_eq

end FiniteCorners
