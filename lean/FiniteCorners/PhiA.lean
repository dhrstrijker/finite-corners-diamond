import Mathlib
import FiniteCorners.Defs

namespace FiniteCorners

private lemma zmod_cast_ne_zero_of_abs_lt {p : ℕ} {z : ℤ}
    (hz : z ≠ 0) (hlt : |z| < (p : ℤ)) : (z : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := by
    intro h
    exact hz (by simp [h])
  have hkabs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  have habs : |(p : ℤ) * k| = (p : ℤ) * |k| := by
    rw [abs_mul, abs_of_nonneg hp0]
  rw [habs] at hlt
  nlinarith

private lemma linForm_zmod_cast {D p : ℕ} [NeZero p] (hD : 1 ≤ D)
    (b : Fin D → ZMod p) (z : Fin D → ℤ) :
    ((linForm hD b z : ℤ) : ZMod p) =
      (z ⟨0, hD⟩ : ZMod p) + ∑ i ∈ Finset.univ.erase ⟨0, hD⟩, b i * (z i : ZMod p) := by
  unfold linForm
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ZMod.natCast_zmod_val]

private lemma card_ker_linForm_le {D p : ℕ} [Fact p.Prime] (hD : 1 ≤ D) (z : Fin D → ℤ)
    (i₁ : Fin D) (hi₁ : (z i₁ : ZMod p) ≠ 0) :
    ((Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun b => ((linForm hD b z : ℤ) : ZMod p) = 0)).card ≤ p ^ (D - 1) := by
  classical
  set i₀ : Fin D := ⟨0, hD⟩
  by_cases hex : ∃ j : Fin D, j ≠ i₀ ∧ (z j : ZMod p) ≠ 0
  · rcases hex with ⟨j, hjne, hjz⟩
    set c : ZMod p := (z j : ZMod p)
    let rest := { k : Fin D // k ≠ j }
    let build' : (rest → ZMod p) → (Fin D → ZMod p) := fun f k =>
      if hk : k = j then
        -(c⁻¹ * ((z i₀ : ZMod p) +
          ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ j }, f ⟨r.1, r.2.2⟩ * (z r.1 : ZMod p)))
      else
        f ⟨k, hk⟩
    have hbij : ((Finset.univ : Finset (rest → ZMod p))).card =
        ((Finset.univ : Finset (Fin D → ZMod p)).filter
          (fun b => ((linForm hD b z : ℤ) : ZMod p) = 0)).card := by
      refine Finset.card_bij (fun f _ => build' f) ?_ ?_ ?_
      · intro f _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [linForm_zmod_cast]
        have hj_mem : j ∈ (Finset.univ : Finset (Fin D)).erase i₀ :=
          Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hterm : build' f j * (z j : ZMod p) =
            -((z i₀ : ZMod p) +
              ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ j }, f ⟨r.1, r.2.2⟩ * (z r.1 : ZMod p)) := by
          simp only [build', dite_true]
          change -(c⁻¹ * _) * c = _
          rw [neg_mul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hjz, mul_one]
        have hsum :
            ∑ i ∈ (Finset.univ.erase i₀).erase j, build' f i * (z i : ZMod p) =
              ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ j }, f ⟨r.1, r.2.2⟩ * (z r.1 : ZMod p) := by
          refine Finset.sum_bij
            (fun i hi => ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
              (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
          · intro r _
            exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2.2, Finset.mem_erase.mpr ⟨r.2.1, Finset.mem_univ _⟩⟩,
              by ext; rfl⟩
          · intro i hi
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [build', hne]
        rw [hterm, hsum]
        ring
      · intro f₁ _ f₂ _ heq
        funext k
        have h1 := congrFun heq k.1
        simpa [build', k.2] using h1
      · intro b hb
        rw [Finset.mem_filter] at hb
        refine ⟨fun k => b k.1, Finset.mem_univ _, ?_⟩
        funext k
        by_cases hk : k = j
        · subst hk
          simp only [build', dite_true]
          have h0 := hb.2
          rw [linForm_zmod_cast] at h0
          have hj_mem : k ∈ (Finset.univ : Finset (Fin D)).erase i₀ :=
            Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase _ _ hj_mem] at h0
          have hsum :
              ∑ i ∈ (Finset.univ.erase i₀).erase k, b i * (z i : ZMod p) =
                ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ k }, b r.1 * (z r.1 : ZMod p) := by
            refine Finset.sum_bij
              (fun i hi => ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
                (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · intro r _
              exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2.2, Finset.mem_erase.mpr ⟨r.2.1, Finset.mem_univ _⟩⟩,
                by ext; rfl⟩
            · intro _ _; rfl
          rw [hsum] at h0
          have h1 : b k * c = -((z i₀ : ZMod p) +
              ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ k }, b r.1 * (z r.1 : ZMod p)) := by
            change b k * (z k : ZMod p) = _
            have : (z i₀ : ZMod p) + ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ k }, b r.1 * (z r.1 : ZMod p) +
                b k * (z k : ZMod p) = 0 := by linear_combination h0
            exact eq_neg_of_add_eq_zero_right this
          calc
            -(c⁻¹ * ((z i₀ : ZMod p) +
                ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ k }, b r.1 * (z r.1 : ZMod p)))
                = c⁻¹ * (-((z i₀ : ZMod p) +
                    ∑ r : { r : Fin D // r ≠ i₀ ∧ r ≠ k }, b r.1 * (z r.1 : ZMod p))) := by ring
            _ = c⁻¹ * (b k * c) := by rw [← h1]
            _ = b k * (c⁻¹ * c) := by ring
            _ = b k := by rw [inv_mul_cancel₀ hjz, mul_one]
        · simp [build', hk]
    rw [← hbij]
    have hrest : Fintype.card rest = D - 1 := by
      simp [rest, Fintype.card_subtype_compl, Fintype.card_fin]
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, hrest, le_rfl]
  · push Not at hex
    have hi1_eq : i₁ = i₀ := by
      by_contra hne
      exact hi₁ (hex i₁ hne)
    subst hi1_eq
    have hempty : (Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun b => ((linForm hD b z : ℤ) : ZMod p) = 0) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [linForm_zmod_cast]
      have hzero : ∑ i ∈ Finset.univ.erase i₀, b i * (z i : ZMod p) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hex i (Finset.mem_erase.mp hi).1, mul_zero]
      rw [hzero, add_zero]
      exact hi₁
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Isolated points of `intBall D R` under `(remForm hD b, projGroup m hD b)`: points with no
distinct colliding point in `intBall D R`. -/
noncomputable def isoPointsMod {D p : ℕ} (m R : ℕ) (hD : 1 ≤ D) (b : Fin D → ZMod p) :
    Finset (Fin D → ℤ) :=
  (intBall D R).filter (fun u =>
    ∀ w ∈ intBall D R,
      remForm hD b w = remForm hD b u → projGroup m hD b w = projGroup m hD b u → w = u)

/-- Pairs `(u, v) ∈ intBallPairs D R` such that `u`, `v`, and `u + v` are all isolated. -/
noncomputable def goodPairsMod {D p : ℕ} (m R : ℕ) (hD : 1 ≤ D) (b : Fin D → ZMod p) :
    Finset ((Fin D → ℤ) × (Fin D → ℤ)) :=
  (intBallPairs D R).filter (fun uv =>
    uv.1 ∈ isoPointsMod m R hD b ∧
    uv.2 ∈ isoPointsMod m R hD b ∧
    uv.1 + uv.2 ∈ isoPointsMod m R hD b)

private lemma phi_inj_on_isoPointsMod {D p m R : ℕ} {hD : 1 ≤ D} (b : Fin D → ZMod p)
    {u v : Fin D → ℤ} (hu : u ∈ isoPointsMod m R hD b) (hv : v ∈ isoPointsMod m R hD b)
    (hrem : remForm hD b u = remForm hD b v)
    (hproj : projGroup m hD b u = projGroup m hD b v) : u = v := by
  have hu' := (Finset.mem_filter.mp hu).2
  have hvB := (Finset.mem_filter.mp hv).1
  exact (hu' v hvB hrem.symm hproj.symm).symm

private lemma card_bad_b_for_point {D m p r₀ : ℕ} [Fact p.Prime]
    (hD : 1 ≤ D) (hm : 1 ≤ m) (h2r : 2 * r₀ < p)
    {u : Fin D → ℤ} (hu : u ∈ intBall D (m * r₀)) :
    ((Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun b => u ∉ isoPointsMod m (m * r₀) hD b)).card ≤
        (cosetBall D m (m * r₀) u).card * p ^ (D - 1) := by
  classical
  set U : Finset (Fin D → ZMod p) := Finset.univ
  have hsub : U.filter (fun b => u ∉ isoPointsMod m (m * r₀) hD b) ⊆
      ((cosetBall D m (m * r₀) u).erase u).biUnion (fun w =>
        U.filter (fun b => ((linForm hD b (fun i => (w i - u i) / (m : ℤ)) : ℤ) : ZMod p) = 0)) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    have hnot : ¬ ∀ w ∈ intBall D (m * r₀),
        remForm hD b w = remForm hD b u → projGroup m hD b w = projGroup m hD b u → w = u := by
      intro hall
      exact hb.2 (Finset.mem_filter.mpr ⟨hu, hall⟩)
    push Not at hnot
    rcases hnot with ⟨w, hwB, hrem, hproj, hne⟩
    have hcol := collision_gives_coset_ker hD hm b hrem.symm hproj.symm
    rw [Finset.mem_biUnion]
    refine ⟨w, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hwB, hcol.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcol.2⟩⟩
  calc
    (U.filter (fun b => u ∉ isoPointsMod m (m * r₀) hD b)).card
        ≤ (((cosetBall D m (m * r₀) u).erase u).biUnion (fun w =>
            U.filter (fun b =>
              ((linForm hD b (fun i => (w i - u i) / (m : ℤ)) : ℤ) : ZMod p) = 0))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ w ∈ (cosetBall D m (m * r₀) u).erase u,
          (U.filter (fun b =>
            ((linForm hD b (fun i => (w i - u i) / (m : ℤ)) : ℤ) : ZMod p) = 0)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ (cosetBall D m (m * r₀) u).erase u, p ^ (D - 1) := by
          apply Finset.sum_le_sum
          intro w hw
          have hne : w ≠ u := (Finset.mem_erase.mp hw).1
          have hwC := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
          have hwB : w ∈ intBall D (m * r₀) := hwC.1
          have hdvd : ∀ i : Fin D, (m : ℤ) ∣ (w i - u i) := hwC.2
          have hex : ∃ i : Fin D, w i ≠ u i := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          rcases hex with ⟨i₁, hi₁⟩
          set z : Fin D → ℤ := fun i => (w i - u i) / (m : ℤ)
          have hmul_eq : (m : ℤ) * z i₁ = w i₁ - u i₁ := Int.mul_ediv_cancel' (hdvd i₁)
          have hz_ne : z i₁ ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hmul_eq
            exact hi₁ (by omega)
          have hu_bd : -((m * r₀ : ℕ) : ℤ) ≤ u i₁ ∧ u i₁ ≤ ((m * r₀ : ℕ) : ℤ) :=
            Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i₁)
          have hw_bd : -((m * r₀ : ℕ) : ℤ) ≤ w i₁ ∧ w i₁ ≤ ((m * r₀ : ℕ) : ℤ) :=
            Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwB).1 i₁)
          have habs_diff : |w i₁ - u i₁| ≤ 2 * (m : ℤ) * (r₀ : ℤ) := by
            have hcast : ((m * r₀ : ℕ) : ℤ) = (m : ℤ) * (r₀ : ℤ) := by push_cast; ring
            rw [hcast] at hu_bd hw_bd
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have habs_z : |z i₁| < (p : ℤ) := by
            have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
            have h1 : (m : ℤ) * |z i₁| = |w i₁ - u i₁| := by
              rw [← hmul_eq, abs_mul, abs_of_pos hm_pos]
            have h2 : |z i₁| ≤ 2 * (r₀ : ℤ) := by nlinarith
            have h3 : 2 * (r₀ : ℤ) < (p : ℤ) := by exact_mod_cast h2r
            omega
          have hzmod : (z i₁ : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_abs_lt hz_ne habs_z
          exact card_ker_linForm_le hD z i₁ hzmod
    _ = ((cosetBall D m (m * r₀) u).erase u).card * p ^ (D - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (cosetBall D m (m * r₀) u).card * p ^ (D - 1) :=
          Nat.mul_le_mul_right _ Finset.card_erase_le

private lemma exists_good_b {D m p r₀ : ℕ} [Fact p.Prime]
    (hD : 1 ≤ D) (hm : 1 ≤ m) (h2r : 2 * r₀ < p)
    (hM : ∀ u ∈ intBall D (m * r₀), 9 * (cosetBall D m (m * r₀) u).card ≤ 2 * p) :
    ∃ b : Fin D → ZMod p,
      (intBallPairs D (m * r₀)).card ≤ 3 * (goodPairsMod m (m * r₀) hD b).card := by
  classical
  have hp : p.Prime := Fact.out
  set R : ℕ := m * r₀
  set U : Finset (Fin D → ZMod p) := Finset.univ
  have hUcard : U.card = p ^ D := by
    simp [U, ZMod.card]
  have hUpos : 0 < U.card := by
    rw [hUcard]
    exact pow_pos hp.pos D
  have hpow : p * p ^ (D - 1) = p ^ D := by
    conv_rhs => rw [← Nat.sub_add_cancel hD, pow_succ']
  have hpointwise : ∀ uv ∈ intBallPairs D R,
      U.card ≤ 3 * (U.filter (fun b => uv ∈ goodPairsMod m R hD b)).card := by
    intro uv huv
    have huv' := Finset.mem_filter.mp huv
    have huB : uv.1 ∈ intBall D R := (Finset.mem_product.mp huv'.1).1
    have hvB : uv.2 ∈ intBall D R := (Finset.mem_product.mp huv'.1).2
    have hsB : uv.1 + uv.2 ∈ intBall D R := huv'.2
    have hbad_sub : U.filter (fun b => uv ∉ goodPairsMod m R hD b) ⊆
        (U.filter (fun b => uv.1 ∉ isoPointsMod m R hD b)) ∪
        ((U.filter (fun b => uv.2 ∉ isoPointsMod m R hD b)) ∪
         (U.filter (fun b => uv.1 + uv.2 ∉ isoPointsMod m R hD b))) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      have hnot : ¬ (uv.1 ∈ isoPointsMod m R hD b ∧
          uv.2 ∈ isoPointsMod m R hD b ∧ uv.1 + uv.2 ∈ isoPointsMod m R hD b) := by
        intro h
        exact hb.2 (Finset.mem_filter.mpr ⟨huv, h⟩)
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hbad_card : (U.filter (fun b => uv ∉ goodPairsMod m R hD b)).card ≤
        ((cosetBall D m R uv.1).card + (cosetBall D m R uv.2).card +
          (cosetBall D m R (uv.1 + uv.2)).card) * p ^ (D - 1) := by
      have h1 := card_bad_b_for_point (p := p) hD hm h2r huB
      have h2 := card_bad_b_for_point (p := p) hD hm h2r hvB
      have h3 := card_bad_b_for_point (p := p) hD hm h2r hsB
      have hu1 := Finset.card_le_card hbad_sub
      have hu2 := Finset.card_union_le
        (U.filter (fun b => uv.1 ∉ isoPointsMod m R hD b))
        ((U.filter (fun b => uv.2 ∉ isoPointsMod m R hD b)) ∪
         (U.filter (fun b => uv.1 + uv.2 ∉ isoPointsMod m R hD b)))
      have hu3 := Finset.card_union_le
        (U.filter (fun b => uv.2 ∉ isoPointsMod m R hD b))
        (U.filter (fun b => uv.1 + uv.2 ∉ isoPointsMod m R hD b))
      calc
        (U.filter (fun b => uv ∉ goodPairsMod m R hD b)).card
            ≤ (U.filter (fun b => uv.1 ∉ isoPointsMod m R hD b)).card +
              (U.filter (fun b => uv.2 ∉ isoPointsMod m R hD b)).card +
              (U.filter (fun b => uv.1 + uv.2 ∉ isoPointsMod m R hD b)).card := by omega
        _ ≤ (cosetBall D m R uv.1).card * p ^ (D - 1) +
            (cosetBall D m R uv.2).card * p ^ (D - 1) +
            (cosetBall D m R (uv.1 + uv.2)).card * p ^ (D - 1) :=
              Nat.add_le_add (Nat.add_le_add h1 h2) h3
        _ = _ := by ring
    have hsplit : (U.filter (fun b => uv ∈ goodPairsMod m R hD b)).card +
        (U.filter (fun b => uv ∉ goodPairsMod m R hD b)).card = U.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have h9bad : 9 * (U.filter (fun b => uv ∉ goodPairsMod m R hD b)).card ≤ 6 * U.card := by
      have hm1 := hM uv.1 huB
      have hm2 := hM uv.2 hvB
      have hm3 := hM (uv.1 + uv.2) hsB
      calc
        9 * (U.filter (fun b => uv ∉ goodPairsMod m R hD b)).card
            ≤ 9 * (((cosetBall D m R uv.1).card + (cosetBall D m R uv.2).card +
                (cosetBall D m R (uv.1 + uv.2)).card) * p ^ (D - 1)) :=
              Nat.mul_le_mul_left 9 hbad_card
        _ = (9 * (cosetBall D m R uv.1).card + 9 * (cosetBall D m R uv.2).card +
              9 * (cosetBall D m R (uv.1 + uv.2)).card) * p ^ (D - 1) := by ring
        _ ≤ (2 * p + 2 * p + 2 * p) * p ^ (D - 1) :=
              Nat.mul_le_mul_right _ (by omega)
        _ = 6 * (p * p ^ (D - 1)) := by ring
        _ = 6 * U.card := by rw [hpow, hUcard]
    omega
  have hsum : (intBallPairs D R).card * U.card ≤
      3 * ∑ b ∈ U, (goodPairsMod m R hD b).card := by
    calc
      (intBallPairs D R).card * U.card
          = ∑ _uv ∈ intBallPairs D R, U.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ uv ∈ intBallPairs D R, 3 * (U.filter (fun b => uv ∈ goodPairsMod m R hD b)).card :=
            Finset.sum_le_sum hpointwise
      _ = 3 * ∑ uv ∈ intBallPairs D R, (U.filter (fun b => uv ∈ goodPairsMod m R hD b)).card := by
            rw [← Finset.mul_sum]
      _ = 3 * ∑ b ∈ U, ((intBallPairs D R).filter (fun uv => uv ∈ goodPairsMod m R hD b)).card := by
            congr 1
            simp only [Finset.card_filter]
            exact Finset.sum_comm
      _ = 3 * ∑ b ∈ U, (goodPairsMod m R hD b).card := by
            congr 1
            apply Finset.sum_congr rfl
            intro b _
            congr 1
            ext uv
            simp only [Finset.mem_filter, goodPairsMod, and_iff_right_iff_imp]
            intro h
            exact h.1
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image U
    (fun b => (goodPairsMod m R hD b).card) (Finset.card_pos.mp hUpos)
  have hle : ∑ b' ∈ U, (goodPairsMod m R hD b').card ≤ U.card * (goodPairsMod m R hD b).card := by
    calc
      ∑ b' ∈ U, (goodPairsMod m R hD b').card
          ≤ ∑ _b' ∈ U, (goodPairsMod m R hD b).card := Finset.sum_le_sum (fun b' hb' => hmax b' hb')
      _ = U.card * (goodPairsMod m R hD b).card := by rw [Finset.sum_const, smul_eq_mul]
  have htot : (intBallPairs D R).card * U.card ≤ (3 * (goodPairsMod m R hD b).card) * U.card := by
    calc
      (intBallPairs D R).card * U.card
          ≤ 3 * ∑ b' ∈ U, (goodPairsMod m R hD b').card := hsum
      _ ≤ 3 * (U.card * (goodPairsMod m R hD b).card) := Nat.mul_le_mul_left 3 hle
      _ = (3 * (goodPairsMod m R hD b).card) * U.card := by ring
  exact ⟨b, Nat.le_of_mul_le_mul_right htot hUpos⟩

private lemma slice_cornerFreeGroup {D m p R : ℕ} (hD : 1 ≤ D) (hp : 0 < p)
    (b : Fin D → ZMod p) (θ : ZMod p × ZMod p) (c : ℤ) :
    CornerFreeGroup
      (((goodPairsMod m R hD b).filter (fun uv =>
          remForm hD b uv.1 = θ.1 ∧ remForm hD b uv.2 = θ.2 ∧ sqNorm (uv.1 - uv.2) = c)).image
        (fun uv => (projGroup m hD b uv.1, projGroup m hD b uv.2))) := by
  intro g h d hd
  rintro ⟨h0, h1, h2⟩
  rw [Finset.mem_image] at h0 h1 h2
  rcases h0 with ⟨⟨u₀, v₀⟩, hm₀, heq₀⟩
  rcases h1 with ⟨⟨u₁, v₁⟩, hm₁, heq₁⟩
  rcases h2 with ⟨⟨u₂, v₂⟩, hm₂, heq₂⟩
  have hgp₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
  have hf₀ := (Finset.mem_filter.mp hm₀).2
  have hgp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).2
  have hf₁ := (Finset.mem_filter.mp hm₁).2
  have hgp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).2
  have hf₂ := (Finset.mem_filter.mp hm₂).2
  have hpu₀ : projGroup m hD b u₀ = g := congrArg Prod.fst heq₀
  have hpv₀ : projGroup m hD b v₀ = h := congrArg Prod.snd heq₀
  have hpu₁ : projGroup m hD b u₁ = g + d := congrArg Prod.fst heq₁
  have hpv₁ : projGroup m hD b v₁ = h := congrArg Prod.snd heq₁
  have hpu₂ : projGroup m hD b u₂ = g := congrArg Prod.fst heq₂
  have hpv₂ : projGroup m hD b v₂ = h + d := congrArg Prod.snd heq₂
  have hv₁_eq : v₁ = v₀ :=
    phi_inj_on_isoPointsMod b hgp₁.2.1 hgp₀.2.1 (hf₁.2.1.trans hf₀.2.1.symm) (hpv₁.trans hpv₀.symm)
  have hu₂_eq : u₂ = u₀ :=
    phi_inj_on_isoPointsMod b hgp₂.1 hgp₀.1 (hf₂.1.trans hf₀.1.symm) (hpu₂.trans hpu₀.symm)
  have hsum_proj : projGroup m hD b u₁ + projGroup m hD b v₀ =
      projGroup m hD b u₀ + projGroup m hD b v₂ := by
    rw [hpu₁, hpv₀, hpu₀, hpv₂]
    abel
  have hcompat := fiber_sum_compat hD hp b (hf₁.1.trans hf₀.1.symm) (hf₂.2.1.trans hf₀.2.1.symm)
    hsum_proj
  have hus₁ : u₁ + v₀ ∈ isoPointsMod m R hD b := by
    rw [← hv₁_eq]
    exact hgp₁.2.2
  have hus₂ : u₀ + v₂ ∈ isoPointsMod m R hD b := by
    rw [← hu₂_eq]
    exact hgp₂.2.2
  have hsum_eq : u₁ + v₀ = u₀ + v₂ :=
    phi_inj_on_isoPointsMod b hus₁ hus₂ hcompat.1 hcompat.2
  set Δ : Fin D → ℤ := u₁ - u₀
  have hΔne : Δ ≠ 0 := by
    intro h0Δ
    have hu10 : u₁ = u₀ := sub_eq_zero.mp h0Δ
    have hgd : g + d = g := by rw [← hpu₁, hu10, hpu₀]
    exact hd (add_left_cancel (hgd.trans (add_zero g).symm))
  have hΔpos : 1 ≤ sqNorm Δ := sqNorm_pos_of_ne_zero hΔne
  have h1' : u₁ - v₀ = (u₀ - v₀) + Δ := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply, Δ]; ring
  have h2' : u₀ - v₂ = (u₀ - v₀) - Δ := by
    funext i
    have hi := congrFun hsum_eq i
    simp only [Pi.sub_apply, Pi.add_apply, Δ] at hi ⊢
    omega
  have hc₁ : sqNorm (u₁ - v₀) = c := by rw [← hv₁_eq]; exact hf₁.2.2
  have hc₂ : sqNorm (u₀ - v₂) = c := by rw [← hu₂_eq]; exact hf₂.2.2
  have hpara := sqNorm_parallelogram (u₀ - v₀) Δ
  rw [← h1', ← h2', hc₁, hc₂, hf₀.2.2] at hpara
  linarith

/-- Purely finite, zero-measure-theory, zero-coprimality isolated-point theorem: builds a
corner-free subset `A ⊆ (ZMod m)^D × (ZMod m)^D` directly from `intBallPairs D (m * r₀)`.
Works for ALL `m ≥ 1` and ALL primes `p` (even when `p ∣ m`). -/
theorem exists_cornerFreeGroup_of_intBall {D m p r₀ : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hD : 1 ≤ D)
    (h2r : 2 * r₀ < p)
    (hM : ∀ u ∈ intBall D (m * r₀), 9 * (cosetBall D m (m * r₀) u).card ≤ 2 * p) :
    ∃ A : Finset ((Fin D → ZMod m) × (Fin D → ZMod m)),
      CornerFreeGroup A ∧
      (intBallPairs D (m * r₀)).card ≤ 3 * p ^ 2 * (4 * (m * r₀) ^ 2 + 1) * A.card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set R : ℕ := m * r₀
  obtain ⟨b, hb⟩ := exists_good_b (p := p) hD hm h2r hM
  -- Pigeonhole over θ = (θ₁, θ₂) ∈ ZMod p × ZMod p (card = p^2)
  set Θ : Finset (ZMod p × ZMod p) := Finset.univ
  have hΘcard : Θ.card = p ^ 2 := by simp [Θ, ZMod.card, sq]
  have hΘne : Θ.Nonempty := Finset.card_pos.mp (by rw [hΘcard]; exact pow_pos hp.pos 2)
  let fiber : ZMod p × ZMod p → Finset ((Fin D → ℤ) × (Fin D → ℤ)) := fun θ =>
    (goodPairsMod m R hD b).filter (fun uv => remForm hD b uv.1 = θ.1 ∧ remForm hD b uv.2 = θ.2)
  have hcoverΘ : goodPairsMod m R hD b ⊆ Θ.biUnion fiber := by
    intro uv huv
    rw [Finset.mem_biUnion]
    exact ⟨(remForm hD b uv.1, remForm hD b uv.2), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨huv, rfl, rfl⟩⟩
  obtain ⟨θ, _, hθmax⟩ := Finset.exists_max_image Θ (fun θ => (fiber θ).card) hΘne
  have hgp_le : (goodPairsMod m R hD b).card ≤ p ^ 2 * (fiber θ).card := by
    calc
      (goodPairsMod m R hD b).card
          ≤ (Θ.biUnion fiber).card := Finset.card_le_card hcoverΘ
      _ ≤ ∑ η ∈ Θ, (fiber η).card := Finset.card_biUnion_le
      _ ≤ ∑ _η ∈ Θ, (fiber θ).card := Finset.sum_le_sum (fun η hη => hθmax η hη)
      _ = p ^ 2 * (fiber θ).card := by rw [Finset.sum_const, smul_eq_mul, hΘcard]
  -- Pigeonhole over integer potential c = sqNorm (u - v) ∈ [0, 4 R^2]
  set Cset : Finset ℤ := Finset.Icc (0 : ℤ) (4 * (R : ℤ) ^ 2)
  have hCcard : Cset.card = 4 * R ^ 2 + 1 := by
    rw [Int.card_Icc]
    have hcast : (4 * (R : ℤ) ^ 2 + 1 - 0) = ((4 * R ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, Int.toNat_natCast]
  have hCne : Cset.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by positivity⟩⟩
  let slice : ℤ → Finset ((Fin D → ℤ) × (Fin D → ℤ)) := fun c =>
    (goodPairsMod m R hD b).filter (fun uv =>
      remForm hD b uv.1 = θ.1 ∧ remForm hD b uv.2 = θ.2 ∧ sqNorm (uv.1 - uv.2) = c)
  have hcoverC : fiber θ ⊆ Cset.biUnion slice := by
    intro uv huv
    have huv' := Finset.mem_filter.mp huv
    have huvP := (Finset.mem_filter.mp huv'.1).1
    have huB : uv.1 ∈ intBall D R := (Finset.mem_product.mp (Finset.mem_filter.mp huvP).1).1
    have hvB : uv.2 ∈ intBall D R := (Finset.mem_product.mp (Finset.mem_filter.mp huvP).1).2
    rw [Finset.mem_biUnion]
    refine ⟨sqNorm (uv.1 - uv.2),
      Finset.mem_Icc.mpr ⟨sqNorm_nonneg (uv.1 - uv.2), sqNorm_sub_le_four_mul huB hvB⟩,
      Finset.mem_filter.mpr ⟨huv'.1, huv'.2.1, huv'.2.2, rfl⟩⟩
  obtain ⟨c, _, hcmax⟩ := Finset.exists_max_image Cset (fun c => (slice c).card) hCne
  have hfib_le : (fiber θ).card ≤ (4 * R ^ 2 + 1) * (slice c).card := by
    calc
      (fiber θ).card
          ≤ (Cset.biUnion slice).card := Finset.card_le_card hcoverC
      _ ≤ ∑ c' ∈ Cset, (slice c').card := Finset.card_biUnion_le
      _ ≤ ∑ _c' ∈ Cset, (slice c).card := Finset.sum_le_sum (fun c' hc' => hcmax c' hc')
      _ = (4 * R ^ 2 + 1) * (slice c).card := by rw [Finset.sum_const, smul_eq_mul, hCcard]
  -- Project slice c injectively into (Fin D → ZMod m) × (Fin D → ZMod m)
  let Ψ : ((Fin D → ℤ) × (Fin D → ℤ)) → (Fin D → ZMod m) × (Fin D → ZMod m) :=
    fun uv => (projGroup m hD b uv.1, projGroup m hD b uv.2)
  have hΨ_inj : Set.InjOn Ψ (slice c : Set ((Fin D → ℤ) × (Fin D → ℤ))) := by
    intro uv₁ h₁ uv₂ h₂ heq
    have h1f := Finset.mem_filter.mp h₁
    have h2f := Finset.mem_filter.mp h₂
    have h1g := (Finset.mem_filter.mp h1f.1).2
    have h2g := (Finset.mem_filter.mp h2f.1).2
    exact Prod.ext
      (phi_inj_on_isoPointsMod b h1g.1 h2g.1 (h1f.2.1.trans h2f.2.1.symm) (congrArg Prod.fst heq))
      (phi_inj_on_isoPointsMod b h1g.2.1 h2g.2.1 (h1f.2.2.1.trans h2f.2.2.1.symm)
        (congrArg Prod.snd heq))
  set A := (slice c).image Ψ
  have hAcard : A.card = (slice c).card := Finset.card_image_of_injOn hΨ_inj
  refine ⟨A, slice_cornerFreeGroup hD hp.pos b θ c, ?_⟩
  calc
    (intBallPairs D R).card
        ≤ 3 * (goodPairsMod m R hD b).card := hb
    _ ≤ 3 * (p ^ 2 * (fiber θ).card) := Nat.mul_le_mul_left 3 hgp_le
    _ ≤ 3 * (p ^ 2 * ((4 * R ^ 2 + 1) * (slice c).card)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (p ^ 2) hfib_le)
    _ = 3 * p ^ 2 * (4 * R ^ 2 + 1) * A.card := by rw [hAcard]; ring

end FiniteCorners
