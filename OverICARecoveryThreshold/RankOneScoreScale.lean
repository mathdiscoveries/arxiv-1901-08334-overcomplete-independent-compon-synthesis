/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GaussianScoreScale
public import OverICARecoveryThreshold.FailureBridge

/-!
# Rank-One Objective Reduction, Chi-Square Norm Concentration, and Step 5.1 Scale Bounds

Proves the self-contained probabilistic ingredients of Section 5 (Step 5.1) and the
sharp upper bound on `p * sMax D (u uᵀ)` needed for Lemma 5.1 and **C14**:
1. Rotational invariance reduction (`jointRankOneMeasure_rot_invariant`): for any
   orthogonally invariant measurable event `E(D, u)`, `jointRankOneMeasure p k E` equals
   `atomsMeasure p k {D | (D, e₀) ∈ E}`.
2. Two-sided chi-square norm concentration (`stdGauss_euclidNormSq_twoSided_tail`):
   for `0 < δ ≤ 1/2`, `Pr(‖g‖₂² ∉ ((1 - δ)p, (1 + δ)p)) ≤ 2 exp(-δ² p / 16)`.
3. Uniform Step 5.1 score bounds (`atomsMeasure_step51_uniform`): over
   `p < k ≤ c₂ p (log p)²`, `z_{i*} = p * sMax D (e₀ e₀ᵀ) ∈ [1.5 log p, 5 log p]` and
   scores are pairwise distinct with uniform probability `1 - o(1)`.
4. Sharp upper bound (`jointRankOneMeasure_sMax_upper_sharp`): for any `η > 0` and
   `kseq p ∈ recoveryRange .rankOne p`, `p * sMax D (u uᵀ) ≤ (2 + η) log k` with
   probability tending to `1`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Rotational invariance reduction to `u = e₀` -/

/-- Orthogonal rotation `D ↦ (i ↦ O D_i)` preserves `atomsMeasure p k`. -/
lemma atomsMeasure_measurePreserving_orth {p k : ℕ} (hp : 0 < p)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    MeasurePreserving (fun D : Fin k → Fin p → ℝ => fun i => O.mulVec (D i))
      (atomsMeasure p k) (atomsMeasure p k) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let e1 : (Fin p → ℝ) ≃ᵐ (Fin p → ℝ) :=
    (LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let eK : (Fin k → Fin p → ℝ) ≃ᵐ (Fin k → Fin p → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin k => e1
  have h1 := sphereMeasure_measurePreserving_orth hp hO
  have hmeas : Measurable (fun D : Fin k → Fin p → ℝ => fun i => O.mulVec (D i)) := eK.measurable
  refine ⟨hmeas, ?_⟩
  unfold atomsMeasure
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun D : Fin k → Fin p → ℝ => fun i => O.mulVec (D i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i => (fun d : Fin p → ℝ => O.mulVec d) ⁻¹' (s i) := by
    ext D; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply h1.measurable (hs i), h1.map_eq]

/-- For any orthogonally invariant measurable event `E` on `(D, u)`, the probability under
    `jointRankOneMeasure p k` equals the probability under `atomsMeasure p k` with `u = e₀`. -/
theorem jointRankOneMeasure_rot_invariant {p k : ℕ} (hp : 0 < p)
    {E : Set ((Fin k → Fin p → ℝ) × (Fin p → ℝ))} (hE : MeasurableSet E)
    (hrot : ∀ (O : Matrix (Fin p) (Fin p) ℝ), Oᵀ * O = 1 →
      ∀ (D : Fin k → Fin p → ℝ) (u : Fin p → ℝ),
        ((fun i => O.mulVec (D i)), O.mulVec u) ∈ E ↔ (D, u) ∈ E) :
    jointRankOneMeasure p k E =
      atomsMeasure p k {D : Fin k → Fin p → ℝ | (D, Pi.single ⟨0, hp⟩ 1) ∈ E} := by
  unfold jointRankOneMeasure
  rw [Measure.prod_apply_symm hE]
  have hconst : ∀ᵐ u ∂(sphereMeasure p),
      atomsMeasure p k {D : Fin k → Fin p → ℝ | (D, u) ∈ E} =
        atomsMeasure p k {D : Fin k → Fin p → ℝ | (D, Pi.single ⟨0, hp⟩ 1) ∈ E} := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with u hu
    obtain ⟨O, hO, hOu⟩ := exists_orth_mulVec_piSingle hp hu
    have hmp := atomsMeasure_measurePreserving_orth (k := k) hp hO
    have hslice_meas : MeasurableSet {D : Fin k → Fin p → ℝ | (D, u) ∈ E} :=
      hE.preimage (measurable_id.prodMk measurable_const)
    have hpre : (fun D : Fin k → Fin p → ℝ => fun i => O.mulVec (D i)) ⁻¹'
        {D | (D, u) ∈ E} = {D | (D, Pi.single ⟨0, hp⟩ 1) ∈ E} := by
      ext D
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hOu]
      exact hrot O hO D (Pi.single ⟨0, hp⟩ 1)
    rw [← hpre, ← Measure.map_apply hmp.measurable hslice_meas, hmp.map_eq]
  calc ∫⁻ u, atomsMeasure p k {D | (D, u) ∈ E} ∂(sphereMeasure p)
      = ∫⁻ _u, atomsMeasure p k {D | (D, Pi.single ⟨0, hp⟩ 1) ∈ E} ∂(sphereMeasure p) :=
        lintegral_congr_ae hconst
    _ = atomsMeasure p k {D | (D, Pi.single ⟨0, hp⟩ 1) ∈ E} := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ## 2. Two-sided chi-square norm concentration -/

/-- Lower chi-square tail for any `0 < δ ≤ 1`:
    `Pr(‖g‖₂² ≤ (1 - δ) p) ≤ exp(-δ² p / 8)`. -/
lemma stdGauss_euclidNormSq_lower_tail (p : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (1 - δ) * (p : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 8)) := by
  have hmgf := stdGauss_exp_diag_sq_lintegral (p := p) (a := fun _ => -(δ / 4))
    (fun _ => by linarith)
  have h1 : ∀ g : Fin p → ℝ, (∑ r : Fin p, -(δ / 4) * (g r) ^ 2) = -(δ / 4) * euclidNormSq g := by
    intro g; rw [euclidNormSq, Finset.mul_sum]
  simp_rw [h1] at hmgf
  have h2 : (∏ _r : Fin p, (Real.sqrt (1 - 2 * -(δ / 4)))⁻¹) =
      ((Real.sqrt (1 + δ / 2))⁻¹) ^ p := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2; ring
  rw [h2] at hmgf
  have hf_meas : Measurable (fun g : Fin p → ℝ =>
      ENNReal.ofReal (Real.exp (-(δ / 4) * euclidNormSq g))) :=
    ((Real.continuous_exp.comp (continuous_const.mul (euclidNormSq_continuous p))).measurable).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss p) hf_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 - δ) * (p : ℝ)))))
  have hsub : {g : Fin p → ℝ | euclidNormSq g ≤ (1 - δ) * (p : ℝ)} ⊆
      {g : Fin p → ℝ | ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 - δ) * (p : ℝ)))) ≤
        ENNReal.ofReal (Real.exp (-(δ / 4) * euclidNormSq g))} := by
    intro g hg
    have hg' : euclidNormSq g ≤ (1 - δ) * (p : ℝ) := hg
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hmul : ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 - δ) * (p : ℝ)))) *
      stdGauss p {g | euclidNormSq g ≤ (1 - δ) * (p : ℝ)} ≤
      ENNReal.ofReal (((Real.sqrt (1 + δ / 2))⁻¹) ^ p) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (hmgf ▸ hmarkov)
  have hbase : Real.exp ((δ / 4) * (1 - δ)) * (Real.sqrt (1 + δ / 2))⁻¹ ≤
      Real.exp (-(δ ^ 2 / 8)) := by
    have hpos : 0 < Real.sqrt (1 + δ / 2) := Real.sqrt_pos.mpr (by linarith)
    rw [mul_inv_le_iff₀ hpos, ← div_le_iff₀' (Real.exp_pos (-(δ ^ 2 / 8))), ← Real.exp_sub]
    have hexp_eq : (δ / 4) * (1 - δ) - -(δ ^ 2 / 8) = (δ / 2 - δ ^ 2 / 4) / 2 := by ring
    rw [hexp_eq]
    have hsq : (Real.exp ((δ / 2 - δ ^ 2 / 4) / 2)) ^ 2 ≤ (Real.sqrt (1 + δ / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, Real.sq_sqrt (by linarith),
        show (2 : ℕ) * ((δ / 2 - δ ^ 2 / 4) / 2) = δ / 2 - δ ^ 2 / 4 by push_cast; ring]
      have h1_neg : 1 - (δ / 2 - δ ^ 2 / 4) ≤ Real.exp (-(δ / 2 - δ ^ 2 / 4)) := by
        have h := Real.add_one_le_exp (-(δ / 2 - δ ^ 2 / 4)); linarith
      have hprod_ge1 : (1 : ℝ) ≤ (1 + δ / 2) * (1 - (δ / 2 - δ ^ 2 / 4)) := by
        have hrew : (1 + δ / 2) * (1 - (δ / 2 - δ ^ 2 / 4)) = 1 + δ ^ 3 / 8 := by ring
        have hpos3 : 0 ≤ δ ^ 3 / 8 := by positivity
        linarith
      have hpos_l : 0 < 1 - (δ / 2 - δ ^ 2 / 4) := by nlinarith
      have hinv : (1 + δ / 2)⁻¹ ≤ Real.exp (-(δ / 2 - δ ^ 2 / 4)) := by
        have h1' : (1 + δ / 2)⁻¹ ≤ 1 - (δ / 2 - δ ^ 2 / 4) := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        linarith
      rw [← inv_inv (Real.exp (δ / 2 - δ ^ 2 / 4)), ← Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      exact hinv
    exact le_of_pow_le_pow_left₀ two_ne_zero (le_of_lt hpos) hsq
  have hpow : Real.exp ((δ / 4) * ((1 - δ) * (p : ℝ))) * ((Real.sqrt (1 + δ / 2))⁻¹) ^ p ≤
      Real.exp (-δ ^ 2 * (p : ℝ) / 8) := by
    rw [show Real.exp ((δ / 4) * ((1 - δ) * (p : ℝ))) = (Real.exp ((δ / 4) * (1 - δ))) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [show Real.exp (-δ ^ 2 * (p : ℝ) / 8) = (Real.exp (-(δ ^ 2 / 8))) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase p
  calc stdGauss p {g | euclidNormSq g ≤ (1 - δ) * (p : ℝ)}
      = ENNReal.ofReal (Real.exp ((δ / 4) * ((1 - δ) * (p : ℝ)))) *
          (ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 - δ) * (p : ℝ)))) *
            stdGauss p {g | euclidNormSq g ≤ (1 - δ) * (p : ℝ)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          have h0 : (δ / 4) * ((1 - δ) * (p : ℝ)) + -(δ / 4) * ((1 - δ) * (p : ℝ)) = 0 := by ring
          rw [h0, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp ((δ / 4) * ((1 - δ) * (p : ℝ)))) *
          ENNReal.ofReal (((Real.sqrt (1 + δ / 2))⁻¹) ^ p) := mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp ((δ / 4) * ((1 - δ) * (p : ℝ))) * ((Real.sqrt (1 + δ / 2))⁻¹) ^ p) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 8)) := ENNReal.ofReal_le_ofReal hpow

/-- Upper chi-square tail for any `0 < δ ≤ 1/2`:
    `Pr(‖g‖₂² ≥ (1 + δ) p) ≤ exp(-δ² p / 16)`. -/
lemma stdGauss_euclidNormSq_upper_tail (p : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    stdGauss p {g : Fin p → ℝ | (1 + δ) * (p : ℝ) ≤ euclidNormSq g} ≤
      ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
  have hmgf := stdGauss_exp_diag_sq_lintegral (p := p) (a := fun _ => δ / 4)
    (fun _ => by linarith)
  have h1 : ∀ g : Fin p → ℝ, (∑ r : Fin p, (δ / 4) * (g r) ^ 2) = (δ / 4) * euclidNormSq g := by
    intro g; rw [euclidNormSq, Finset.mul_sum]
  simp_rw [h1] at hmgf
  have h2 : (∏ _r : Fin p, (Real.sqrt (1 - 2 * (δ / 4)))⁻¹) =
      ((Real.sqrt (1 - δ / 2))⁻¹) ^ p := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2; ring
  rw [h2] at hmgf
  have hf_meas : Measurable (fun g : Fin p → ℝ =>
      ENNReal.ofReal (Real.exp ((δ / 4) * euclidNormSq g))) :=
    ((Real.continuous_exp.comp (continuous_const.mul (euclidNormSq_continuous p))).measurable).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss p) hf_meas.aemeasurable
    (ENNReal.ofReal (Real.exp ((δ / 4) * ((1 + δ) * (p : ℝ)))))
  have hsub : {g : Fin p → ℝ | (1 + δ) * (p : ℝ) ≤ euclidNormSq g} ⊆
      {g : Fin p → ℝ | ENNReal.ofReal (Real.exp ((δ / 4) * ((1 + δ) * (p : ℝ)))) ≤
        ENNReal.ofReal (Real.exp ((δ / 4) * euclidNormSq g))} := by
    intro g hg
    have hg' : (1 + δ) * (p : ℝ) ≤ euclidNormSq g := hg
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hmul : ENNReal.ofReal (Real.exp ((δ / 4) * ((1 + δ) * (p : ℝ)))) *
      stdGauss p {g | (1 + δ) * (p : ℝ) ≤ euclidNormSq g} ≤
      ENNReal.ofReal (((Real.sqrt (1 - δ / 2))⁻¹) ^ p) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (hmgf ▸ hmarkov)
  have hbase : Real.exp (-(δ / 4) * (1 + δ)) * (Real.sqrt (1 - δ / 2))⁻¹ ≤
      Real.exp (-(δ ^ 2 / 16)) := by
    have hpos : 0 < Real.sqrt (1 - δ / 2) := Real.sqrt_pos.mpr (by linarith)
    rw [mul_inv_le_iff₀ hpos, ← div_le_iff₀' (Real.exp_pos (-(δ ^ 2 / 16))), ← Real.exp_sub]
    have hsq : (Real.exp (-(δ / 4) * (1 + δ) - -(δ ^ 2 / 16))) ^ 2 ≤
        (Real.sqrt (1 - δ / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, Real.sq_sqrt (by linarith)]
      have harg : (2 : ℕ) * (-(δ / 4) * (1 + δ) - -(δ ^ 2 / 16)) = -(δ / 2 + 3 / 8 * δ ^ 2) := by
        push_cast; ring
      rw [harg, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hx : 0 ≤ δ / 2 + 3 / 8 * δ ^ 2 := by positivity
      have hexp2 : 1 + (δ / 2 + 3 / 8 * δ ^ 2) + (δ / 2 + 3 / 8 * δ ^ 2) ^ 2 / 2 ≤
          Real.exp (δ / 2 + 3 / 8 * δ ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg hx 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
          zero_add] at hsum
        linarith
      have hprod : 1 ≤ (1 - δ / 2) * (1 + (δ / 2 + 3 / 8 * δ ^ 2) + (δ / 2 + 3 / 8 * δ ^ 2) ^ 2 / 2) := by
        nlinarith [sq_nonneg δ]
      exact hprod.trans (mul_le_mul_of_nonneg_left hexp2 (by linarith))
    exact le_of_pow_le_pow_left₀ two_ne_zero (le_of_lt hpos) hsq
  have hpow : Real.exp (-(δ / 4) * ((1 + δ) * (p : ℝ))) * ((Real.sqrt (1 - δ / 2))⁻¹) ^ p ≤
      Real.exp (-δ ^ 2 * (p : ℝ) / 16) := by
    rw [show Real.exp (-(δ / 4) * ((1 + δ) * (p : ℝ))) = (Real.exp (-(δ / 4) * (1 + δ))) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [show Real.exp (-δ ^ 2 * (p : ℝ) / 16) = (Real.exp (-(δ ^ 2 / 16))) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase p
  calc stdGauss p {g | (1 + δ) * (p : ℝ) ≤ euclidNormSq g}
      = ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 + δ) * (p : ℝ)))) *
          (ENNReal.ofReal (Real.exp ((δ / 4) * ((1 + δ) * (p : ℝ)))) *
            stdGauss p {g | (1 + δ) * (p : ℝ) ≤ euclidNormSq g}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          have h0 : -(δ / 4) * ((1 + δ) * (p : ℝ)) + (δ / 4) * ((1 + δ) * (p : ℝ)) = 0 := by ring
          rw [h0, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 + δ) * (p : ℝ)))) *
          ENNReal.ofReal (((Real.sqrt (1 - δ / 2))⁻¹) ^ p) := mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp (-(δ / 4) * ((1 + δ) * (p : ℝ))) *
          ((Real.sqrt (1 - δ / 2))⁻¹) ^ p) := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := ENNReal.ofReal_le_ofReal hpow

/-- Two-sided chi-square norm bound for `0 < δ ≤ 1/2`. -/
lemma stdGauss_euclidNormSq_twoSided_tail (p : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (1 - δ) * (p : ℝ) ∨
        (1 + δ) * (p : ℝ) ≤ euclidNormSq g} ≤
      ENNReal.ofReal (2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
  have h1 := stdGauss_euclidNormSq_lower_tail p hδ0 (by linarith)
  have h2 := stdGauss_euclidNormSq_upper_tail p hδ0 hδ1
  have h1' : ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 8)) ≤
      ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 16)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) p, sq_nonneg δ]))
  calc stdGauss p {g | euclidNormSq g ≤ (1 - δ) * (p : ℝ) ∨ (1 + δ) * (p : ℝ) ≤ euclidNormSq g}
      ≤ stdGauss p {g | euclidNormSq g ≤ (1 - δ) * (p : ℝ)} +
          stdGauss p {g | (1 + δ) * (p : ℝ) ≤ euclidNormSq g} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 16)) +
          ENNReal.ofReal (Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := add_le_add (h1.trans h1') h2
    _ = ENNReal.ofReal (2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-! ## 3. Raw Gaussian coordinate maximum bounds and Step 5.1 uniform bounds -/

/-- Under `rawAtomsMeasure p k`, the probability that all `k` first coordinates satisfy
    `|X_i 0| < s` is at most `exp(-2 k Φ^c(s))` (for `s > 0`, `p ≥ 1`). -/
lemma rawAtomsMeasure_max_coord_lower_tail {p k : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ | ∀ i : Fin k, |X i ⟨0, hp⟩| < s} ≤
      ENNReal.ofReal (Real.exp (-2 * (k : ℝ) * stdGaussTail s)) := by
  have hset : {X : Fin k → Fin p → ℝ | ∀ i : Fin k, |X i ⟨0, hp⟩| < s} =
      Set.univ.pi fun _ : Fin k => {g : Fin p → ℝ | |g ⟨0, hp⟩| < s} := by
    ext X; simp
  rw [hset, rawAtomsMeasure, Measure.pi_pi]
  have h1d : stdGauss p {g : Fin p → ℝ | |g ⟨0, hp⟩| < s} =
      gaussianReal 0 1 {x : ℝ | |x| < s} := by
    have hlaw := stdGauss_coord_law (p := p) ⟨0, hp⟩
    have hmeas : MeasurableSet {x : ℝ | |x| < s} := continuous_abs.measurable measurableSet_Iio
    have hpre : (fun g : Fin p → ℝ => g ⟨0, hp⟩) ⁻¹' {x | |x| < s} =
        {g | |g ⟨0, hp⟩| < s} := rfl
    rw [← hpre, ← Measure.map_apply hlaw.measurable hmeas, hlaw.map_eq]
  have hneg : gaussianReal 0 1 {x : ℝ | s ≤ -x} = gaussianReal 0 1 {x : ℝ | s ≤ x} := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
      refine ⟨measurable_neg, Measure.ext fun t ht => ?_⟩
      rw [Measure.map_apply measurable_neg ht, gaussianReal_zero_one_eq_withDensity,
        withDensity_apply _ (measurable_neg ht), withDensity_apply _ ht]
      have hvol : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_neg volume
      have hsym : (fun x => ENNReal.ofReal (stdGaussPDF1 x)) =
          fun x => ENNReal.ofReal (stdGaussPDF1 (-x)) := by
        funext x; simp [stdGaussPDF1]
      conv_lhs => rw [hsym]
      exact hvol.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y => ENNReal.ofReal (stdGaussPDF1 y)) t
    have hpre : (fun x : ℝ => -x) ⁻¹' {x : ℝ | s ≤ x} = {x : ℝ | s ≤ -x} := rfl
    rw [← hpre]
    exact hmp.measure_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding {x : ℝ | s ≤ x}
  have hcompl_eq : gaussianReal 0 1 {x : ℝ | |x| < s} =
      ENNReal.ofReal (1 - 2 * stdGaussTail s) := by
    have hmeas_lt : MeasurableSet {x : ℝ | |x| < s} := continuous_abs.measurable measurableSet_Iio
    have hdisj : Disjoint {x : ℝ | s ≤ x} {x : ℝ | s ≤ -x} := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      have h1 : s ≤ x := hx1; have h2 : s ≤ -x := hx2; linarith
    have hc : {x : ℝ | |x| < s}ᶜ = {x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ -x} := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_union, le_abs]
    have hmeas_ge : gaussianReal 0 1 {x : ℝ | |x| < s}ᶜ =
        ENNReal.ofReal (2 * stdGaussTail s) := by
      rw [hc, measure_union hdisj (continuous_neg.measurable measurableSet_Ici), hneg]
      unfold stdGaussTail
      rw [two_mul, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have htail_nn : 0 ≤ stdGaussTail s := ENNReal.toReal_nonneg
    have hle1 : 2 * stdGaussTail s ≤ 1 := by
      have h1 := measure_mono (μ := gaussianReal 0 1) (Set.subset_univ ({x : ℝ | |x| < s}ᶜ))
      rw [hmeas_ge, measure_univ] at h1
      have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
      rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at h2
    have hsum := measure_add_measure_compl hmeas_lt (μ := gaussianReal 0 1)
    rw [measure_univ, hmeas_ge] at hsum
    have htoReal : (gaussianReal 0 1 {x : ℝ | |x| < s}).toReal = 1 - 2 * stdGaussTail s := by
      have h := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at h
      linarith
    rw [← htoReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h1d, hcompl_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle_exp : 1 - 2 * stdGaussTail s ≤ Real.exp (-2 * stdGaussTail s) := by
    have h := Real.add_one_le_exp (-2 * stdGaussTail s); linarith
  have h1_nn : 0 ≤ 1 - 2 * stdGaussTail s := by
    have h := congrArg ENNReal.toReal hcompl_eq
    by_contra hlt
    push Not at hlt
    rw [ENNReal.ofReal_of_nonpos hlt.le] at hcompl_eq
    have hge1 : 1 < 2 * stdGaussTail s := by linarith
    have h1 := measure_mono (μ := gaussianReal 0 1)
      (Set.subset_univ ({x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ -x}))
    have hdisj : Disjoint {x : ℝ | s ≤ x} {x : ℝ | s ≤ -x} := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      have h1' : s ≤ x := hx1; have h2' : s ≤ -x := hx2; linarith
    rw [measure_union hdisj (continuous_neg.measurable measurableSet_Ici), hneg, measure_univ] at h1
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    unfold stdGaussTail at hge1; linarith
  rw [← ENNReal.ofReal_pow h1_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 - 2 * stdGaussTail s) ^ k ≤ (Real.exp (-2 * stdGaussTail s)) ^ k :=
        pow_le_pow_left₀ h1_nn hle_exp k
    _ = Real.exp (-2 * (k : ℝ) * stdGaussTail s) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- For `p ≥ 1` and `s ≥ 0` under `rawAtomsMeasure p k`, `Pr(∃ i, s ≤ |X_i 0|) ≤ 2 k exp(-s²/2)`. -/
lemma rawAtomsMeasure_max_coord_upper_tail {p k : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s) :
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ | ∃ i : Fin k, s ≤ |X i ⟨0, hp⟩|} ≤
      ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-s ^ 2 / 2)) := by
  have hunion : {X : Fin k → Fin p → ℝ | ∃ i : Fin k, s ≤ |X i ⟨0, hp⟩|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin k)), {X | s ≤ |X i ⟨0, hp⟩|} := by ext X; simp
  rw [hunion]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ i : Fin k,
      rawAtomsMeasure p k {X | s ≤ |X i ⟨0, hp⟩|} ≤ ENNReal.ofReal (2 * Real.exp (-s ^ 2 / 2)) := by
    intro i
    have hev : MeasurePreserving (Function.eval i) (rawAtomsMeasure p k) (stdGauss p) :=
      MeasureTheory.measurePreserving_eval (μ := fun _ : Fin k => stdGauss p) i
    have hcoord := (stdGauss_coord_law (p := p) ⟨0, hp⟩).comp hev
    have hmeas : MeasurableSet {x : ℝ | s ≤ |x|} := continuous_abs.measurable measurableSet_Ici
    have hpre : ((fun g : Fin p → ℝ => g ⟨0, hp⟩) ∘ Function.eval i) ⁻¹' {x | s ≤ |x|} =
        {X : Fin k → Fin p → ℝ | s ≤ |X i ⟨0, hp⟩|} := rfl
    rw [← hpre, ← Measure.map_apply hcoord.measurable hmeas, hcoord.map_eq]
    exact gaussianReal_abs_tail_le hs
  calc ∑ i : Fin k, rawAtomsMeasure p k {X | s ≤ |X i ⟨0, hp⟩|}
      ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * Real.exp (-s ^ 2 / 2)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (k : ENNReal) * ENNReal.ofReal (2 * Real.exp (-s ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-s ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        congr 1; ring

/-- Union bound on two-sided norm deviation across all `k` atoms under `rawAtomsMeasure p k`. -/
lemma rawAtomsMeasure_all_norms_tail {p k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ |
        ∃ i : Fin k, euclidNormSq (X i) ≤ (1 - δ) * (p : ℝ) ∨
          (1 + δ) * (p : ℝ) ≤ euclidNormSq (X i)} ≤
      ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
  have hunion : {X : Fin k → Fin p → ℝ |
        ∃ i : Fin k, euclidNormSq (X i) ≤ (1 - δ) * (p : ℝ) ∨
          (1 + δ) * (p : ℝ) ≤ euclidNormSq (X i)} =
      ⋃ i ∈ (Finset.univ : Finset (Fin k)),
        {X | euclidNormSq (X i) ≤ (1 - δ) * (p : ℝ) ∨ (1 + δ) * (p : ℝ) ≤ euclidNormSq (X i)} := by
    ext X; simp
  rw [hunion]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ i : Fin k,
      rawAtomsMeasure p k {X | euclidNormSq (X i) ≤ (1 - δ) * (p : ℝ) ∨
        (1 + δ) * (p : ℝ) ≤ euclidNormSq (X i)} ≤
      ENNReal.ofReal (2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
    intro i
    have hev : MeasurePreserving (Function.eval i) (rawAtomsMeasure p k) (stdGauss p) :=
      MeasureTheory.measurePreserving_eval (μ := fun _ : Fin k => stdGauss p) i
    have hmeas : MeasurableSet {g : Fin p → ℝ | euclidNormSq g ≤ (1 - δ) * (p : ℝ) ∨
        (1 + δ) * (p : ℝ) ≤ euclidNormSq g} :=
      ((euclidNormSq_continuous p).measurable measurableSet_Iic).union
        ((euclidNormSq_continuous p).measurable measurableSet_Ici)
    have hpre : Function.eval i ⁻¹' {g | euclidNormSq g ≤ (1 - δ) * (p : ℝ) ∨
        (1 + δ) * (p : ℝ) ≤ euclidNormSq g} =
        {X : Fin k → Fin p → ℝ | euclidNormSq (X i) ≤ (1 - δ) * (p : ℝ) ∨
          (1 + δ) * (p : ℝ) ≤ euclidNormSq (X i)} := rfl
    rw [← hpre, ← Measure.map_apply hev.measurable hmeas, hev.map_eq]
    exact stdGauss_euclidNormSq_twoSided_tail p hδ0 hδ1
  calc ∑ i : Fin k, rawAtomsMeasure p k _
      ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (k : ENNReal) * ENNReal.ofReal (2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-δ ^ 2 * (p : ℝ) / 16)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        congr 1; ring

/-- **Step 5.1 uniform score-scale bounds** for `u = e₀`. For each `ε > 0`,
    for all sufficiently large `p` and uniformly over
    `p < k ≤ c₂ p (log p)²`, `p * sMax D (e₀ e₀ᵀ) ∈ [1.5 log p, 5 log p]` and all scores
    are pairwise distinct with probability `≥ 1 - ε`. -/
theorem atomsMeasure_step51_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ (hp : 0 < p),
      ∀ k ∈ recoveryRange .rankOne p,
        atomsMeasure p k {D : Fin k → Fin p → ℝ | ¬ (
          1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp⟩ 1)) ∧
          (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp⟩ 1)) ≤ 5 * Real.log (p : ℝ) ∧
          ∀ i j : Fin k, i ≠ j →
            atomScore D (rankOneMat (Pi.single ⟨0, hp⟩ 1)) i ≠
              atomScore D (rankOneMat (Pi.single ⟨0, hp⟩ 1)) j)} ≤
          ENNReal.ofReal ε := by
  intro ε hε
  -- Asymptotic helpers for `p` large
  have hlog_rpow : ∀ (C a : ℝ), 0 ≤ C → 0 < a → ∀ᶠ p : ℕ in atTop,
      C * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ a := by
    intro C a hC ha
    have ht := isLittleO_log_rpow_atTop (show 0 < a / 2 by positivity)
    rw [Asymptotics.isLittleO_iff] at ht
    have h1 := tendsto_natCast_atTop_atTop.eventually
      (ht (show 0 < (max 1 C)⁻¹ by positivity))
    filter_upwards [h1, Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hrp_nn : 0 ≤ (p : ℝ) ^ (a / 2) := Real.rpow_nonneg (by linarith) (a / 2)
    have hle : Real.log (p : ℝ) ≤ (max 1 C)⁻¹ * (p : ℝ) ^ (a / 2) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrp_nn] at hp
      exact hp
    have hsq := pow_le_pow_left₀ hlog_nn hle 2
    have hrpow : ((p : ℝ) ^ (a / 2)) ^ 2 = (p : ℝ) ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [mul_pow, hrpow] at hsq
    have hmax1 : 1 ≤ max 1 C := le_max_left _ _
    have hinv2 : ((max 1 C)⁻¹) ^ 2 ≤ (max 1 C)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hmax1)
    have hmul : C * Real.log (p : ℝ) ^ 2 ≤ C * ((max 1 C)⁻¹ * (p : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right hinv2 (by positivity))) hC
    calc C * Real.log (p : ℝ) ^ 2 ≤ (C * (max 1 C)⁻¹) * (p : ℝ) ^ a := by linarith
      _ ≤ 1 * (p : ℝ) ^ a := mul_le_mul_of_nonneg_right
          (by rw [mul_inv_le_iff₀ (show (0 : ℝ) < max 1 C by linarith)]; simpa only [one_mul] using le_max_right (1 : ℝ) C)
          (Real.rpow_nonneg (by linarith) _)
      _ = (p : ℝ) ^ a := one_mul _
  have hev_norm : ∀ᶠ p : ℕ in atTop,
      2 * (p : ℝ) ^ 2 * Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16) ≤ ε / 3 := by
    let B2 : ℝ := 36 * (1600 : ℝ) ^ 3 / ε
    let P2 : ℕ := Nat.ceil B2 + 100
    filter_upwards [Filter.eventually_ge_atTop P2] with p hp
    have hpR : 36 * (1600 : ℝ) ^ 3 / ε ≤ (p : ℝ) := by
      have h1 : B2 ≤ (Nat.ceil B2 : ℝ) := Nat.le_ceil B2
      have h2 : (Nat.ceil B2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil B2 ≤ p)
      exact h1.trans h2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hx : 0 ≤ (p : ℝ) / 1600 := by positivity
    have hexp := pow_div_factorial_le_exp hx 3
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac3] at hexp
    have hinv : Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16) ≤ 6 * (1600 : ℝ) ^ 3 / (p : ℝ) ^ 3 := by
      rw [show -(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16 = -((p : ℝ) / 1600) by ring, Real.exp_neg]
      have hpos_l : 0 < ((p : ℝ) / 1600) ^ 3 / 6 := by positivity
      calc (Real.exp ((p : ℝ) / 1600))⁻¹ ≤ (((p : ℝ) / 1600) ^ 3 / 6)⁻¹ := inv_anti₀ hpos_l hexp
        _ = 6 * (1600 : ℝ) ^ 3 / (p : ℝ) ^ 3 := by field_simp [ne_of_gt hp_pos]
    have h1 : 2 * (p : ℝ) ^ 2 * Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16) ≤
        12 * (1600 : ℝ) ^ 3 / (p : ℝ) := by
      calc 2 * (p : ℝ) ^ 2 * Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16)
          ≤ 2 * (p : ℝ) ^ 2 * (6 * (1600 : ℝ) ^ 3 / (p : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 12 * (1600 : ℝ) ^ 3 / (p : ℝ) := by field_simp [ne_of_gt hp_pos]; ring
    have h2 : 12 * (1600 : ℝ) ^ 3 / (p : ℝ) ≤ ε / 3 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have h3 : 36 * (1600 : ℝ) ^ 3 ≤ ε * (p : ℝ) := by
        rw [div_le_iff₀ hε] at hpR; linarith
      linarith
    linarith
  have hev_up := hlog_rpow (6 / ε) (5 / 4) (by positivity) (by norm_num)
  have hev_lo := hlog_rpow (30 * (max 1 (Real.log (3 / ε) + 1))) (1 / 10)
    (by have : (0 : ℝ) ≤ max 1 (Real.log (3 / ε) + 1) := le_trans zero_le_one (le_max_left _ _); positivity)
    (by norm_num)
  have hev_all : ∀ᶠ p : ℕ in atTop,
      20 ≤ p ∧
      2 * (p : ℝ) ^ 2 * Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16) ≤ ε / 3 ∧
      (6 / ε) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 4 : ℝ) ∧
      30 * (max 1 (Real.log (3 / ε) + 1)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (1 / 10 : ℝ) ∧
      Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 20, hev_norm, hev_up, hev_lo,
      hlog_rpow 1 1 zero_le_one one_pos] with p h20 hn hu hl hlp
    refine ⟨h20, hn, hu, hl, ?_⟩
    simpa using hlp
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨p₀, hp₀⟩ := hev_all
  refine ⟨p₀, fun p hp hp0 k ⟨hpk, hk_hi⟩ => ?_⟩
  obtain ⟨hp20, hnorm_b, hup_b, hlo_b, hlog2_p⟩ := hp₀ p hp
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp20
  have hpkR : (p : ℝ) < (k : ℝ) := by exact_mod_cast hpk
  have hk1 : 1 ≤ k := by omega
  have hlogp_gt2 : (2 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [Real.exp_pos 1]
  have hk_hi' : (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    have h1 : (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
      simpa [ObjectiveLaw.a] using hk_hi
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (sq_nonneg (Real.log (p : ℝ)))]
  have hk_le_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hlogk_ge : Real.log (p : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log (by linarith) hpkR.le
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have h1 : Real.log (k : ℝ) ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log (by linarith) hk_le_p2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  -- Under `atomsMeasure p k` with `u = e₀`, a tie between distinct indices has measure zero.
  have hdist_null : atomsMeasure p k {D : Fin k → Fin p → ℝ | ¬ ∀ i j : Fin k, i ≠ j →
      atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i ≠
        atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) j} = 0 := by
    let E : Set ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) :=
      {x | ¬ ∀ i j : Fin k, i ≠ j → atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j}
    have hE_meas : MeasurableSet E := by
      have heq : E = ⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j),
          {x | atomScore x.1 (rankOneMat x.2) i = atomScore x.1 (rankOneMat x.2) j} := by
        ext x; simp [E]
      rw [heq]
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
      have hsc : ∀ r : Fin k, Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → ℝ) =>
          atomScore x.1 (rankOneMat x.2) r) := fun r => by
        have hrew : (fun x : (Fin k → Fin p → ℝ) × (Fin p → ℝ) =>
            atomScore x.1 (rankOneMat x.2) r) = fun x => (x.1 r ⬝ᵥ x.2) ^ 2 := by
          funext x; unfold atomScore
          simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]
        exact (((continuous_apply r).comp continuous_fst).dotProduct continuous_snd).pow 2
      exact isClosed_eq (hsc i) (hsc j) |>.measurableSet
    have hrot : ∀ (O : Matrix (Fin p) (Fin p) ℝ), Oᵀ * O = 1 →
        ∀ (D : Fin k → Fin p → ℝ) (u : Fin p → ℝ),
          ((fun i => O.mulVec (D i)), O.mulVec u) ∈ E ↔ (D, u) ∈ E := by
      intro O hO D u
      have hsc : ∀ i : Fin k,
          atomScore (fun j => O.mulVec (D j)) (rankOneMat (O.mulVec u)) i =
            atomScore D (rankOneMat u) i := by
        intro i
        have h1 : ∀ (a b : Fin p → ℝ), a ⬝ᵥ (rankOneMat b).mulVec a = (a ⬝ᵥ b) ^ 2 := fun a b => by
          simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        unfold atomScore
        rw [h1, h1]
        have hdot : O.mulVec (D i) ⬝ᵥ O.mulVec u = D i ⬝ᵥ u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
            Matrix.one_mulVec]
        rw [hdot]
      simp only [E, Set.mem_ofPred_eq, hsc]
    have hinv := jointRankOneMeasure_rot_invariant (k := k) hp0 hE_meas hrot
    have h0 : jointRankOneMeasure p k E = 0 :=
      ae_iff.mp (distinct_scores_ae_rankOne (p := p) (k := k) (by omega))
    exact hinv.symm.trans h0
  -- Pull the score bounds back to `rawAtomsMeasure p k` via `atomsMeasure_eq_map_raw`
  let BadScore : Set (Fin k → Fin p → ℝ) := {D | ¬ (
    1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ∧
    (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ≤ 5 * Real.log (p : ℝ))}
  have hBadScore_meas : MeasurableSet BadScore := by
    have hsc : ∀ i : Fin k, Continuous (fun D : Fin k → Fin p → ℝ =>
        atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i) := fun i => by
      unfold atomScore
      exact (continuous_apply i).dotProduct (continuous_const.matrix_mulVec (continuous_apply i))
    have hsmax_meas : Measurable (fun D : Fin k → Fin p → ℝ =>
        sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1))) :=
      Measurable.iSup fun i => (hsc i).measurable
    have h1 : MeasurableSet {D : Fin k → Fin p → ℝ |
        1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1))} :=
      (measurable_const.mul hsmax_meas) measurableSet_Ici
    have h2 : MeasurableSet {D : Fin k → Fin p → ℝ |
        (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ≤ 5 * Real.log (p : ℝ)} :=
      (measurable_const.mul hsmax_meas) measurableSet_Iic
    exact (h1.inter h2).compl
  have hsplit : {D : Fin k → Fin p → ℝ | ¬ (
      1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ∧
      (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ≤ 5 * Real.log (p : ℝ) ∧
      ∀ i j : Fin k, i ≠ j →
        atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i ≠
          atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) j)} ⊆
      BadScore ∪ {D | ¬ ∀ i j : Fin k, i ≠ j →
        atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i ≠
          atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) j} := by
    intro D hD; by_contra hnot
    simp only [Set.mem_union, BadScore, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hD ⟨hnot.1.1, hnot.1.2, hnot.2⟩
  have hBadScore_le : atomsMeasure p k BadScore ≤ ENNReal.ofReal ε := by
    rw [atomsMeasure_eq_map_raw, Measure.map_apply (measurable_normRows k p) hBadScore_meas]
    let Bnorm : Set (Fin k → Fin p → ℝ) :=
      {X | ∃ i : Fin k, euclidNormSq (X i) ≤ (1 - 1 / 10 : ℝ) * (p : ℝ) ∨
        (1 + 1 / 10 : ℝ) * (p : ℝ) ≤ euclidNormSq (X i)}
    let Bup : Set (Fin k → Fin p → ℝ) :=
      {X | ∃ i : Fin k, Real.sqrt (4.5 * Real.log (p : ℝ)) ≤ |X i ⟨0, hp0⟩|}
    let Blo : Set (Fin k → Fin p → ℝ) :=
      {X | ∀ i : Fin k, |X i ⟨0, hp0⟩| < Real.sqrt (1.8 * Real.log (k : ℝ))}
    have hpre_sub : normRows ⁻¹' BadScore ⊆ Bnorm ∪ Bup ∪ Blo := by
      intro X hX
      by_contra hnot
      simp only [Set.mem_union, Bnorm, Bup, Blo, Set.mem_ofPred_eq, not_or, not_exists, not_le,
        not_forall, not_lt] at hnot
      obtain ⟨⟨hnorm, hup⟩, ⟨i₀, hi₀⟩⟩ := hnot
      have hscore_eq : ∀ i : Fin k,
          atomScore (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i =
            (X i ⟨0, hp0⟩) ^ 2 / euclidNormSq (X i) := by
        intro i
        have hpos_i : 0 < euclidNormSq (X i) := by linarith [(hnorm i).1]
        have hne_i : X i ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt hpos_i)
        have h1 : ∀ d : Fin p → ℝ,
            d ⬝ᵥ (rankOneMat (Pi.single ⟨0, hp0⟩ 1)).mulVec d = (d ⟨0, hp0⟩) ^ 2 := fun d => by
          have hq : d ⬝ᵥ (rankOneMat (Pi.single ⟨0, hp0⟩ 1)).mulVec d =
              (d ⬝ᵥ Pi.single ⟨0, hp0⟩ 1) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hq, dotProduct_single, mul_one]
        unfold atomScore normRows
        rw [h1, unitNormalize_of_ne_zero hne_i, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
          euclidNorm_sq, div_eq_inv_mul]
      apply hX
      refine ⟨?_, ?_⟩
      · have hlo_i₀ : 1.5 * Real.log (p : ℝ) ≤
            (p : ℝ) * atomScore (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i₀ := by
          rw [hscore_eq i₀]
          have hnum : 1.8 * Real.log (k : ℝ) ≤ (X i₀ ⟨0, hp0⟩) ^ 2 := by
            rw [← sq_abs]
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi₀ 2
            rwa [Real.sq_sqrt (by positivity)] at hsq
          have hden_pos : 0 < euclidNormSq (X i₀) := by linarith [(hnorm i₀).1]
          have hden_hi : euclidNormSq (X i₀) ≤ 1.1 * (p : ℝ) := by linarith [(hnorm i₀).2]
          rw [mul_div_assoc', le_div_iff₀ hden_pos]
          nlinarith
        exact hlo_i₀.trans (mul_le_mul_of_nonneg_left
          (atomScore_le_sMax (normRows X) _ i₀) (by linarith))
      · obtain ⟨j₀, hj₀⟩ := sMax_exists_attained hk1 (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1))
        rw [← hj₀, hscore_eq j₀]
        have hnum : (X j₀ ⟨0, hp0⟩) ^ 2 ≤ 4.5 * Real.log (p : ℝ) := by
          rw [← sq_abs]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hup j₀).le 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have hden_lo : 0.9 * (p : ℝ) ≤ euclidNormSq (X j₀) := by linarith [(hnorm j₀).1]
        have hden_pos : 0 < euclidNormSq (X j₀) := by linarith
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        nlinarith
    have hBnorm : rawAtomsMeasure p k Bnorm ≤ ENNReal.ofReal (ε / 3) := by
      refine (rawAtomsMeasure_all_norms_tail (p := p) (k := k) (δ := 1 / 10)
        (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 2 * (k : ℝ) * Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16) ≤
          2 * (p : ℝ) ^ 2 * Real.exp (-(1 / 10 : ℝ) ^ 2 * (p : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_p2 (by norm_num))
          (Real.exp_nonneg _)
      exact h1.trans hnorm_b
    have hBup : rawAtomsMeasure p k Bup ≤ ENNReal.ofReal (ε / 3) := by
      refine (rawAtomsMeasure_max_coord_upper_tail hp0 (Real.sqrt_nonneg _)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hexp : Real.exp (-(Real.sqrt (4.5 * Real.log (p : ℝ))) ^ 2 / 2) =
          (p : ℝ) ^ (-(9 / 4 : ℝ)) := by
        rw [Real.sq_sqrt (by positivity),
          show -(4.5 * Real.log (p : ℝ)) / 2 = Real.log (p : ℝ) * (-(9 / 4 : ℝ)) by ring,
          Real.rpow_def_of_pos (by linarith)]
      rw [hexp]
      have h1 : 2 * (k : ℝ) * (p : ℝ) ^ (-(9 / 4 : ℝ)) ≤
          2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ (5 / 4 : ℝ) := by
        have hprod : (p : ℝ) * (p : ℝ) ^ (-(9 / 4 : ℝ)) = ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          calc (p : ℝ) * (p : ℝ) ^ (-(9 / 4 : ℝ))
              = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(9 / 4 : ℝ)) := by rw [Real.rpow_one]
            _ = (p : ℝ) ^ ((1 : ℝ) + -(9 / 4 : ℝ)) := (Real.rpow_add (by linarith only [hpR]) _ _).symm
            _ = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by norm_num
            _ = ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := Real.rpow_neg (by linarith only [hpR]) _
        calc 2 * (k : ℝ) * (p : ℝ) ^ (-(9 / 4 : ℝ))
            ≤ 2 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) * (p : ℝ) ^ (-(9 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_hi' (by norm_num))
                (Real.rpow_nonneg (by linarith only [hpR]) _)
          _ = 2 * Real.log (p : ℝ) ^ 2 * ((p : ℝ) * (p : ℝ) ^ (-(9 / 4 : ℝ))) := by ring
          _ = 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ (5 / 4 : ℝ) := by rw [hprod, ← div_eq_mul_inv]
      have h2 : 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ (5 / 4 : ℝ) ≤ ε / 3 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hpR]) _) (by norm_num)]
        have hup' : 6 * Real.log (p : ℝ) ^ 2 ≤ ε * (p : ℝ) ^ (5 / 4 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hup_b hε.le
          have hsimp : ε * (6 / ε * Real.log (p : ℝ) ^ 2) = 6 * Real.log (p : ℝ) ^ 2 := by
            field_simp [ne_of_gt hε]
          linarith only [hmul, hsimp]
        linarith only [hup']
      exact h1.trans h2
    have hBlo : rawAtomsMeasure p k Blo ≤ ENNReal.ofReal (ε / 3) := by
      let s : ℝ := Real.sqrt (1.8 * Real.log (k : ℝ))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith only [hlogp_gt2, hlogk_ge])
      refine (rawAtomsMeasure_max_coord_lower_tail hp0 hs_pos).trans (ENNReal.ofReal_le_ofReal ?_)
      have hm := gaussianReal_tail_ge_mills hs_pos
      have hexp_s : Real.exp (-s ^ 2 / 2) = (k : ℝ) ^ (-(9 / 10 : ℝ)) := by
        have hs2 : -s ^ 2 / 2 = Real.log (k : ℝ) * (-(9 / 10 : ℝ)) := by
          dsimp only [s]; rw [Real.sq_sqrt (by linarith only [hlogp_gt2, hlogk_ge])]; ring
        rw [hs2, Real.rpow_def_of_pos (by linarith only [hpR, hpkR])]
      have h2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
        have hsq : (Real.sqrt (2 * Real.pi)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith only [Real.pi_le_four]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have hs_ge1 : (1 : ℝ) ≤ s := by
        have hsq : (1 : ℝ) ^ 2 ≤ s ^ 2 := by
          dsimp only [s]; rw [Real.sq_sqrt (by linarith only [hlogp_gt2, hlogk_ge])]
          linarith only [hlogp_gt2, hlogk_ge]
        exact le_of_pow_le_pow_left₀ two_ne_zero hs_pos.le hsq
      have hs2_le : s ^ 2 + 1 ≤ 5 * Real.log (p : ℝ) := by
        dsimp only [s]; rw [Real.sq_sqrt (by linarith only [hlogp_gt2, hlogk_ge])]
        linarith only [hlogp_gt2, hlogk_le]
      have htail_lo : (k : ℝ) ^ (-(9 / 10 : ℝ)) / (15 * Real.log (p : ℝ)) ≤ stdGaussTail s := by
        have hrat : 1 / (5 * Real.log (p : ℝ)) ≤ s / (s ^ 2 + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 1 * (s ^ 2 + 1) = s ^ 2 + 1 := one_mul _
            _ ≤ 5 * Real.log (p : ℝ) := hs2_le
            _ = 1 * (5 * Real.log (p : ℝ)) := (one_mul _).symm
            _ ≤ s * (5 * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_right hs_ge1 (by positivity)
        have hpi : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) h2pi
        have hpdf : s / (s ^ 2 + 1) * stdGaussPDF1 s =
            (s / (s ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) * (k : ℝ) ^ (-(9 / 10 : ℝ)) := by
          unfold stdGaussPDF1; rw [hexp_s]; ring
        rw [hpdf] at hm
        have h1 : 1 / (15 * Real.log (p : ℝ)) ≤ s / (s ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹ := by
          have hmul := mul_le_mul hrat hpi (by norm_num) (by positivity)
          linarith only [hmul,
            show 1 / (5 * Real.log (p : ℝ)) * (1 / 3) = 1 / (15 * Real.log (p : ℝ)) by ring]
        calc (k : ℝ) ^ (-(9 / 10 : ℝ)) / (15 * Real.log (p : ℝ))
            = (1 / (15 * Real.log (p : ℝ))) * (k : ℝ) ^ (-(9 / 10 : ℝ)) := by ring
          _ ≤ (s / (s ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) * (k : ℝ) ^ (-(9 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith only [hpR, hpkR]) _)
          _ ≤ stdGaussTail s := hm
      have hprod_ge : Real.log (3 / ε) + 1 ≤ 2 * (k : ℝ) * stdGaussTail s := by
        have hk10 : (p : ℝ) ^ (1 / 10 : ℝ) ≤ (k : ℝ) * (k : ℝ) ^ (-(9 / 10 : ℝ)) := by
          have hkpow : (k : ℝ) * (k : ℝ) ^ (-(9 / 10 : ℝ)) = (k : ℝ) ^ (1 / 10 : ℝ) := by
            calc (k : ℝ) * (k : ℝ) ^ (-(9 / 10 : ℝ))
                = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(9 / 10 : ℝ)) := by rw [Real.rpow_one]
              _ = (k : ℝ) ^ ((1 : ℝ) + -(9 / 10 : ℝ)) :=
                  (Real.rpow_add (by linarith only [hpR, hpkR]) _ _).symm
              _ = (k : ℝ) ^ (1 / 10 : ℝ) := by norm_num
          rw [hkpow]
          exact Real.rpow_le_rpow (by linarith only [hpR]) hpkR.le (by norm_num)
        have hstep : 2 * (p : ℝ) ^ (1 / 10 : ℝ) / (15 * Real.log (p : ℝ)) ≤
            2 * (k : ℝ) * stdGaussTail s := by
          calc 2 * (p : ℝ) ^ (1 / 10 : ℝ) / (15 * Real.log (p : ℝ))
              ≤ 2 * ((k : ℝ) * (k : ℝ) ^ (-(9 / 10 : ℝ))) / (15 * Real.log (p : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk10 (by norm_num))
                  (by positivity)
            _ = 2 * (k : ℝ) * ((k : ℝ) ^ (-(9 / 10 : ℝ)) / (15 * Real.log (p : ℝ))) := by ring
            _ ≤ 2 * (k : ℝ) * stdGaussTail s := mul_le_mul_of_nonneg_left htail_lo (by positivity)
        have hlog1 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith only [hlogp_gt2]
        have hM_ge : Real.log (3 / ε) + 1 ≤ max 1 (Real.log (3 / ε) + 1) := le_max_right _ _
        have hM_pos : 0 < max 1 (Real.log (3 / ε) + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hlo' : 15 * Real.log (p : ℝ) * max 1 (Real.log (3 / ε) + 1) ≤
            2 * (p : ℝ) ^ (1 / 10 : ℝ) := by
          have h1 : 30 * max 1 (Real.log (3 / ε) + 1) * Real.log (p : ℝ) ≤
              30 * max 1 (Real.log (3 / ε) + 1) * Real.log (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog1 (by positivity)
          have hp10_nn : 0 ≤ (p : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith only [hpR]) _
          linarith only [h1, hlo_b, hp10_nn,
            show 15 * Real.log (p : ℝ) * max 1 (Real.log (3 / ε) + 1) =
              (1 / 2 : ℝ) * (30 * max 1 (Real.log (3 / ε) + 1) * Real.log (p : ℝ)) by ring]
        have hdiv : max 1 (Real.log (3 / ε) + 1) ≤
            2 * (p : ℝ) ^ (1 / 10 : ℝ) / (15 * Real.log (p : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hlo',
            show max 1 (Real.log (3 / ε) + 1) * (15 * Real.log (p : ℝ)) =
              15 * Real.log (p : ℝ) * max 1 (Real.log (3 / ε) + 1) by ring]
        linarith only [hM_ge, hdiv, hstep]
      calc Real.exp (-2 * (k : ℝ) * stdGaussTail s)
          ≤ Real.exp (-(Real.log (3 / ε) + 1)) := Real.exp_le_exp.mpr (by linarith only [hprod_ge])
        _ ≤ Real.exp (-Real.log (3 / ε)) := Real.exp_le_exp.mpr (by norm_num)
        _ = ε / 3 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc rawAtomsMeasure p k (normRows ⁻¹' BadScore)
        ≤ rawAtomsMeasure p k (Bnorm ∪ Bup ∪ Blo) := measure_mono hpre_sub
      _ ≤ rawAtomsMeasure p k Bnorm + rawAtomsMeasure p k Bup + rawAtomsMeasure p k Blo :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add hBnorm hBup) hBlo
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc atomsMeasure p k _
      ≤ atomsMeasure p k (BadScore ∪ _) := measure_mono hsplit
    _ ≤ atomsMeasure p k BadScore + atomsMeasure p k _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε + 0 := add_le_add hBadScore_le (le_of_eq hdist_null)
    _ = ENNReal.ofReal ε := add_zero _

/-- Sharp upper bound on `p * sMax D (u uᵀ)` for **C14**: for any fixed `η > 0` and
    `kseq p ∈ recoveryRange .rankOne p` eventually, `p * sMax D (u uᵀ) ≤ (2 + η) log (kseq p)`
    with probability tending to `1`. -/
theorem jointRankOneMeasure_sMax_upper_sharp {η : ℝ} (hη : 0 < η) (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .rankOne p) :
    Tendsto (fun p => (jointRankOneMeasure p (kseq p)
        {x | (2 + η) * Real.log (kseq p : ℝ) <
          (p : ℝ) * sMax x.1 (rankOneMat x.2)}).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro γ₀ hγ₀
  let γ : ℝ := γ₀ / 2
  have hγ : 0 < γ := half_pos hγ₀
  let δ : ℝ := min (1 / 4) (η / (4 * (2 + η)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hδ_le : δ ≤ η / (4 * (2 + η)) := min_le_right _ _
  have hcoef : (2 + η / 2) ≤ (1 - δ) * (2 + η) := by
    have h1 : δ * (2 + η) ≤ η / 4 := by
      have h2ηne : 2 + η ≠ 0 := by positivity
      have := mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ 2 + η)
      rwa [show η / (4 * (2 + η)) * (2 + η) = η / 4 by field_simp [h2ηne]] at this
    linarith
  have hup_tend : ∀ᶠ p : ℕ in atTop, 2 * (p : ℝ) ^ (-(η / 4)) ≤ γ / 2 := by
    have ht := ((tendsto_rpow_neg_atTop (show 0 < η / 4 by positivity)).const_mul (2 : ℝ)).comp
      tendsto_natCast_atTop_atTop
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < γ / 2 by positivity))] with p hp
    exact le_of_lt hp
  have hnorm_tend : ∀ᶠ p : ℕ in atTop,
      2 * (p : ℝ) ^ 2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16) ≤ γ / 2 := by
    let C : ℝ := 16 / δ ^ 2
    have hC_pos : 0 < C := by positivity
    let B1 : ℝ := 24 * C ^ 3 / γ
    let P1 : ℕ := Nat.ceil B1 + 20
    filter_upwards [Filter.eventually_ge_atTop P1] with p hp
    have hpR : 24 * C ^ 3 / γ ≤ (p : ℝ) := by
      have h1 : B1 ≤ (Nat.ceil B1 : ℝ) := Nat.le_ceil B1
      have h2 : (Nat.ceil B1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil B1 ≤ p)
      linarith
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hexp := pow_div_factorial_le_exp (show 0 ≤ (p : ℝ) / C by positivity) 3
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac3] at hexp
    have hinv : Real.exp (-δ ^ 2 * (p : ℝ) / 16) ≤ 6 * C ^ 3 / (p : ℝ) ^ 3 := by
      have hrew : -δ ^ 2 * (p : ℝ) / 16 = -((p : ℝ) / C) := by
        dsimp only [C]; field_simp [ne_of_gt hδ0]
      rw [hrew, Real.exp_neg]
      calc (Real.exp ((p : ℝ) / C))⁻¹ ≤ (((p : ℝ) / C) ^ 3 / 6)⁻¹ :=
            inv_anti₀ (by positivity) hexp
        _ = 6 * C ^ 3 / (p : ℝ) ^ 3 := by field_simp [ne_of_gt hp_pos]
    calc 2 * (p : ℝ) ^ 2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16)
        ≤ 2 * (p : ℝ) ^ 2 * (6 * C ^ 3 / (p : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 12 * C ^ 3 / (p : ℝ) := by field_simp [ne_of_gt hp_pos]; ring
      _ ≤ γ / 2 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]
          have : 24 * C ^ 3 ≤ γ * (p : ℝ) := by rw [div_le_iff₀ hγ] at hpR; linarith
          linarith
  have hlog2_p : ∀ᶠ p : ℕ in atTop, Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by
    have ht := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Asymptotics.isLittleO_iff] at ht
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (ht one_pos),
      Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hle : Real.log (p : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hp
      exact hp
    have hsq := pow_le_pow_left₀ hlog_nn hle 2
    rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)] at hsq
  have hev : ∀ᶠ p : ℕ in atTop,
      20 ≤ p ∧ kseq p ∈ recoveryRange .rankOne p ∧
      2 * (p : ℝ) ^ (-(η / 4)) ≤ γ / 2 ∧
      2 * (p : ℝ) ^ 2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16) ≤ γ / 2 ∧
      Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 20, hk, hup_tend, hnorm_tend, hlog2_p] with
      p h20 hk_mem hup hnm hlp
    exact ⟨h20, hk_mem, hup, hnm, hlp⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P0, hP0⟩ := hev
  refine ⟨P0, fun p hp => ?_⟩
  obtain ⟨h20, ⟨hpk, hk_hi⟩, hup_b, hnm_b, hlp⟩ := hP0 p hp
  have hp0 : 0 < p := by omega
  have hk1 : 1 ≤ kseq p := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
  have hpkR : (p : ℝ) < (kseq p : ℝ) := by exact_mod_cast hpk
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlogk_pos : 0 < Real.log (kseq p : ℝ) := Real.log_pos (by linarith)
  have hk_le_p2 : (kseq p : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    have h1 : (kseq p : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
      simpa [ObjectiveLaw.a] using hk_hi
    have h2 : recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
      have hpl : 0 ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by positivity
      calc recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2
          = recConst * ((p : ℝ) * Real.log (p : ℝ) ^ 2) := by ring
        _ ≤ 1 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hrc hpl
        _ = (p : ℝ) * Real.log (p : ℝ) ^ 2 := one_mul _
    calc (kseq p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := h1.trans h2
      _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hlp (by linarith only [hpR])
      _ = (p : ℝ) ^ 2 := (sq _).symm
  let E : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | (2 + η) * Real.log (kseq p : ℝ) < (p : ℝ) * sMax x.1 (rankOneMat x.2)}
  have hE_meas : MeasurableSet E := by
    haveI : Nonempty (Fin (kseq p)) := ⟨⟨0, hk1⟩⟩
    have hsc : ∀ i : Fin (kseq p), Continuous (fun x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) =>
        atomScore x.1 (rankOneMat x.2) i) := fun i => by
      have hrew : (fun x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) =>
          atomScore x.1 (rankOneMat x.2) i) = fun x => (x.1 i ⬝ᵥ x.2) ^ 2 := by
        funext x; unfold atomScore
        simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hrew]; exact (((continuous_apply i).comp continuous_fst).dotProduct continuous_snd).pow 2
    have hsmax_meas : Measurable (fun x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) =>
        sMax x.1 (rankOneMat x.2)) :=
      Measurable.iSup fun i => (hsc i).measurable
    exact (measurable_const.mul hsmax_meas) measurableSet_Ioi
  have hrot : ∀ (O : Matrix (Fin p) (Fin p) ℝ), Oᵀ * O = 1 →
      ∀ (D : Fin (kseq p) → Fin p → ℝ) (u : Fin p → ℝ),
        ((fun i => O.mulVec (D i)), O.mulVec u) ∈ E ↔ (D, u) ∈ E := by
    intro O hO D u
    have hsc : ∀ i : Fin (kseq p),
        atomScore (fun j => O.mulVec (D j)) (rankOneMat (O.mulVec u)) i =
          atomScore D (rankOneMat u) i := by
      intro i
      have h1 : ∀ (a b : Fin p → ℝ), a ⬝ᵥ (rankOneMat b).mulVec a = (a ⬝ᵥ b) ^ 2 := fun a b => by
        simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      unfold atomScore
      rw [h1, h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
        Matrix.one_mulVec]
    have hsmax_eq : sMax (fun j => O.mulVec (D j)) (rankOneMat (O.mulVec u)) =
        sMax D (rankOneMat u) := by
      unfold sMax; simp_rw [hsc]
    simp only [E, Set.mem_ofPred_eq, hsmax_eq]
  have hmeas_le : jointRankOneMeasure p (kseq p) E ≤ ENNReal.ofReal γ := by
    rw [jointRankOneMeasure_rot_invariant hp0 hE_meas hrot]
    have hslice_meas : MeasurableSet {D : Fin (kseq p) → Fin p → ℝ | (D, Pi.single ⟨0, hp0⟩ 1) ∈ E} :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    rw [atomsMeasure_eq_map_raw, Measure.map_apply (measurable_normRows (kseq p) p) hslice_meas]
    let Bnorm : Set (Fin (kseq p) → Fin p → ℝ) :=
      {X | ∃ i : Fin (kseq p), euclidNormSq (X i) ≤ (1 - δ) * (p : ℝ) ∨
        (1 + δ) * (p : ℝ) ≤ euclidNormSq (X i)}
    let Bup : Set (Fin (kseq p) → Fin p → ℝ) :=
      {X | ∃ i : Fin (kseq p), Real.sqrt ((2 + η / 2) * Real.log (kseq p : ℝ)) ≤ |X i ⟨0, hp0⟩|}
    have hpre_sub : normRows ⁻¹' {D | (D, Pi.single ⟨0, hp0⟩ 1) ∈ E} ⊆ Bnorm ∪ Bup := by
      intro X hX
      by_contra hnot
      simp only [Set.mem_union, Bnorm, Bup, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
      obtain ⟨hnorm, hup⟩ := hnot
      obtain ⟨j₀, hj₀⟩ := sMax_exists_attained hk1 (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1))
      have hpos : 0 < euclidNormSq (X j₀) := by
        have h1δ : 0 < 1 - δ := by linarith only [hδ1]
        nlinarith only [h1δ, hpR, (hnorm j₀).1]
      have hne : X j₀ ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt hpos)
      have hsc : atomScore (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) j₀ =
          (X j₀ ⟨0, hp0⟩) ^ 2 / euclidNormSq (X j₀) := by
        have h1 : ∀ d : Fin p → ℝ,
            d ⬝ᵥ (rankOneMat (Pi.single ⟨0, hp0⟩ 1)).mulVec d = (d ⟨0, hp0⟩) ^ 2 := fun d => by
          have hq : d ⬝ᵥ (rankOneMat (Pi.single ⟨0, hp0⟩ 1)).mulVec d =
              (d ⬝ᵥ Pi.single ⟨0, hp0⟩ 1) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hq, dotProduct_single, mul_one]
        unfold atomScore normRows
        rw [h1, unitNormalize_of_ne_zero hne, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
          euclidNorm_sq, div_eq_inv_mul]
      have hnum : (X j₀ ⟨0, hp0⟩) ^ 2 ≤ (2 + η / 2) * Real.log (kseq p : ℝ) := by
        rw [← sq_abs]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hup j₀).le 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hle : (p : ℝ) * sMax (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ≤
          (2 + η) * Real.log (kseq p : ℝ) := by
        rw [← hj₀, hsc, mul_div_assoc', div_le_iff₀ hpos]
        have hden : (1 - δ) * (p : ℝ) ≤ euclidNormSq (X j₀) := (hnorm j₀).1.le
        nlinarith [mul_le_mul_of_nonneg_right hcoef hlogk_pos.le]
      have hgt : (2 + η) * Real.log (kseq p : ℝ) <
          (p : ℝ) * sMax (normRows X) (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) := hX
      linarith
    have hBnorm : rawAtomsMeasure p (kseq p) Bnorm ≤ ENNReal.ofReal (γ / 2) := by
      refine (rawAtomsMeasure_all_norms_tail hδ0 hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 2 * (kseq p : ℝ) * Real.exp (-δ ^ 2 * (p : ℝ) / 16) ≤
          2 * (p : ℝ) ^ 2 * Real.exp (-δ ^ 2 * (p : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_p2 (by norm_num))
          (Real.exp_nonneg _)
      exact h1.trans hnm_b
    have hBup : rawAtomsMeasure p (kseq p) Bup ≤ ENNReal.ofReal (γ / 2) := by
      refine (rawAtomsMeasure_max_coord_upper_tail hp0 (Real.sqrt_nonneg _)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hexp : Real.exp (-(Real.sqrt ((2 + η / 2) * Real.log (kseq p : ℝ))) ^ 2 / 2) =
          (kseq p : ℝ) ^ (-(1 + η / 4)) := by
        rw [Real.sq_sqrt (by positivity),
          show -((2 + η / 2) * Real.log (kseq p : ℝ)) / 2 = Real.log (kseq p : ℝ) * (-(1 + η / 4)) by ring,
          Real.rpow_def_of_pos (by linarith)]
      rw [hexp]
      have hprod : (kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + η / 4)) = (kseq p : ℝ) ^ (-(η / 4)) := by
        calc (kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + η / 4))
            = (kseq p : ℝ) ^ (1 : ℝ) * (kseq p : ℝ) ^ (-(1 + η / 4)) := by rw [Real.rpow_one]
          _ = (kseq p : ℝ) ^ ((1 : ℝ) + -(1 + η / 4)) :=
              (Real.rpow_add (by linarith only [hpR, hpkR]) _ _).symm
          _ = (kseq p : ℝ) ^ (-(η / 4)) := by congr 1; ring
      have hle_p : (kseq p : ℝ) ^ (-(η / 4)) ≤ (p : ℝ) ^ (-(η / 4)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hpkR.le (by linarith)
      calc 2 * (kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + η / 4))
          = 2 * ((kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + η / 4))) := by ring
        _ = 2 * (kseq p : ℝ) ^ (-(η / 4)) := by rw [hprod]
        _ ≤ 2 * (p : ℝ) ^ (-(η / 4)) := mul_le_mul_of_nonneg_left hle_p (by norm_num)
        _ ≤ γ / 2 := hup_b
    calc rawAtomsMeasure p (kseq p) (normRows ⁻¹' _)
        ≤ rawAtomsMeasure p (kseq p) (Bnorm ∪ Bup) := measure_mono hpre_sub
      _ ≤ rawAtomsMeasure p (kseq p) Bnorm + rawAtomsMeasure p (kseq p) Bup := measure_union_le _ _
      _ ≤ ENNReal.ofReal (γ / 2) + ENNReal.ofReal (γ / 2) := add_le_add hBnorm hBup
      _ = ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle_γ : (jointRankOneMeasure p (kseq p) E).toReal ≤ γ := by
    calc (jointRankOneMeasure p (kseq p) E).toReal
        ≤ (ENNReal.ofReal γ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      _ = γ := ENNReal.toReal_ofReal hγ.le
  dsimp only [γ] at hle_γ
  linarith

end OverICARecoveryThreshold
