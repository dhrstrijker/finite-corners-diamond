import FiniteCorners

/-!
# Statement pins for FiniteCorners

Every headline definition and theorem of `FiniteCorners` is restated here by hand with explicit
root-qualified Mathlib names and no open namespaces. Compiling `lake env lean Statements.lean`
with zero output confirms that the kernel-checked types in `FiniteCorners` are definitionally
equal to the exact mathematical statements below.
-/

/-! ## Part 1: definitions -/

example {G : Type*} [AddCommGroup G] (A : Finset (G × G)) :
    FiniteCorners.CornerFreeGroup A ↔
      ∀ a b d : G, d ≠ 0 → ¬ ((a, b) ∈ A ∧ (a + d, b) ∈ A ∧ (a, b + d) ∈ A) :=
  Iff.rfl

example {D : ℕ} (u : Fin D → ℤ) :
    FiniteCorners.sqNorm u = ∑ i : Fin D, (u i) ^ 2 :=
  rfl

example (D R : ℕ) :
    FiniteCorners.intBall D R =
      (Fintype.piFinset fun _ : Fin D => Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun u => FiniteCorners.sqNorm u ≤ (R : ℤ) ^ 2) :=
  rfl

example (D m R : ℕ) (u : Fin D → ℤ) :
    FiniteCorners.cosetBall D m R u =
      (FiniteCorners.intBall D R).filter (fun w => ∀ i : Fin D, (m : ℤ) ∣ (w i - u i)) :=
  rfl

example (D R : ℕ) :
    FiniteCorners.intBallPairs D R =
      (FiniteCorners.intBall D R ×ˢ FiniteCorners.intBall D R).filter
        (fun uv => uv.1 + uv.2 ∈ FiniteCorners.intBall D R) :=
  rfl

example {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u : Fin D → ℤ) :
    FiniteCorners.linForm hD b u =
      u ⟨0, hD⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hD⟩, ((b i).val : ℤ) * u i :=
  rfl

example {D p : ℕ} (hD : 1 ≤ D) (b : Fin D → ZMod p) (u : Fin D → ℤ) :
    FiniteCorners.remForm hD b u = (FiniteCorners.linForm hD b u : ZMod p) :=
  rfl

example {D p : ℕ} (m : ℕ) (hD : 1 ≤ D) (b : Fin D → ZMod p) (u : Fin D → ℤ) :
    FiniteCorners.projGroup m hD b u =
      (fun i => if i = ⟨0, hD⟩ then ((FiniteCorners.linForm hD b u / (p : ℤ)) : ZMod m)
        else (u i : ZMod m)) :=
  rfl

/-! ## Part 2: headline theorems -/

/-- Purely finite, zero-coprimality isolated-point corner-free construction in `(ZMod m)^D`. -/
example :
    ∀ {D m p r₀ : ℕ},
      Nat.Prime p → 1 ≤ m → 1 ≤ D → 2 * r₀ < p →
      (∀ u ∈ FiniteCorners.intBall D (m * r₀),
        9 * (FiniteCorners.cosetBall D m (m * r₀) u).card ≤ 2 * p) →
      ∃ A : Finset ((Fin D → ZMod m) × (Fin D → ZMod m)),
        FiniteCorners.CornerFreeGroup A ∧
        (FiniteCorners.intBallPairs D (m * r₀)).card ≤
          3 * p ^ 2 * (4 * (m * r₀) ^ 2 + 1) * A.card :=
  @FiniteCorners.exists_cornerFreeGroup_of_intBall

/-- Upper bound on the coset lattice ball cardinality in even dimension `2 * ℓ`. -/
example :
    ∀ {ℓ m : ℕ}, 1 ≤ ℓ → 1 ≤ m → ∀ r₀ : ℕ, ∀ u : Fin (2 * ℓ) → ℤ,
      ((FiniteCorners.cosetBall (2 * ℓ) m (m * r₀) u).card : ℝ) ≤
        ((r₀ : ℝ) + Real.sqrt (2 * (ℓ : ℝ))) ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ)) :=
  @FiniteCorners.card_cosetBall_le_vol

/-- Lower bound on the integer ball sum-pair count in even dimension `2 * ℓ`. -/
example :
    ∀ {ℓ : ℕ}, 2 ≤ ℓ → ∀ R : ℕ, ∀ {r' : ℝ},
      0 < r' → r' + 2 * Real.sqrt (2 * (ℓ : ℝ)) ≤ (R : ℝ) →
      (1 / (60 * (ℓ : ℝ))) * (3 / 4 : ℝ) ^ ℓ *
        (((r') ^ (2 * ℓ) * (Real.pi ^ ℓ / (ℓ.factorial : ℝ))) ^ 2) ≤
        ((FiniteCorners.intBallPairs (2 * ℓ) R).card : ℝ) :=
  @FiniteCorners.card_intBallPairs_ge

/-- Main explicit finite-group theorem: rate `(√3 / 2) m^2` for all `m ≥ 2`, `ℓ ≥ 2`. -/
example :
    ∀ {m ℓ : ℕ}, 2 ≤ m → 2 ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod m) × (Fin (2 * ℓ) → ZMod m)),
        FiniteCorners.CornerFreeGroup A ∧
        ((Real.sqrt 3 / 2) ^ (2 * ℓ) * (m : ℝ) ^ (4 * ℓ - 2)) /
          (2120000 * (2 * (ℓ : ℝ)) ^ 4) ≤ (A.card : ℝ) :=
  @FiniteCorners.finite_corners_main

/-- Explicit rate `2 * √3` over `𝔽_2^{2ℓ}` for all `ℓ ≥ 2`. -/
example :
    ∀ {ℓ : ℕ}, 2 ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod 2) × (Fin (2 * ℓ) → ZMod 2)),
        FiniteCorners.CornerFreeGroup A ∧
        (2 * Real.sqrt 3) ^ (2 * ℓ) / (4 * 2120000 * (2 * (ℓ : ℝ)) ^ 4) ≤ (A.card : ℝ) :=
  @FiniteCorners.f2_corners_rate_main

/-- Explicit rate `9 * √3 / 2` over `𝔽_3^{2ℓ}` for all `ℓ ≥ 2`. -/
example :
    ∀ {ℓ : ℕ}, 2 ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod 3) × (Fin (2 * ℓ) → ZMod 3)),
        FiniteCorners.CornerFreeGroup A ∧
        (9 * Real.sqrt 3 / 2) ^ (2 * ℓ) / (9 * 2120000 * (2 * (ℓ : ℝ)) ^ 4) ≤ (A.card : ℝ) :=
  @FiniteCorners.f3_corners_rate_main

/-- World-record corollary over `𝔽_2`: strictly beats DeepMind FunSearch's `137^{ℓ/2}`. -/
example :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod 2) × (Fin (2 * ℓ) → ZMod 2)),
        FiniteCorners.CornerFreeGroup A ∧ (137 : ℝ) ^ ((ℓ : ℝ) / 2) < (A.card : ℝ) :=
  @FiniteCorners.beats_funsearch_f2

/-- World-record corollary over `𝔽_3`: strictly beats DeepMind FunSearch's `53^ℓ`. -/
example :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ A : Finset ((Fin (2 * ℓ) → ZMod 3) × (Fin (2 * ℓ) → ZMod 3)),
        FiniteCorners.CornerFreeGroup A ∧ (53 : ℝ) ^ ℓ < (A.card : ℝ) :=
  @FiniteCorners.beats_funsearch_f3
