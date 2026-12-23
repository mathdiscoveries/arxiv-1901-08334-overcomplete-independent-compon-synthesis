/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.FailureBridge

/-!
# Part 2, Step 6.1: Clipped signed-weight Gaussian covariance witness

Proves the conditional Step 6.1 guarantee (`step61_witness_bound`) for `1 ≤ p`,
`1 ≤ k`, traceless Hermitian `H` with `‖H‖_F² = 1`, and witness parameters
`1 ≤ t ≤ √p / 16384`, `-1/16 ≤ t · λ_min(H)`, and `2²⁸ p t² ≤ k`:
1. Properties of the clip `phiClip s = max (-8) (min 8 s)` and exact/upper moments
   of `q(x) = xᵀ H x` under `x ~ stdGauss p` (`𝔼[q] = 0`, `𝔼[q²] = 2`, `𝔼[q⁴] ≤ 60`,
   `𝔼[q φ(q)] ≥ 17/16`, `𝔼[(q φ(q))²] ≤ 128`).
2. Eigenbasis analysis of `expWitnessM0 t H = 𝔼[(1 + t(φ(q) - μ)) x xᵀ]` via sign-flip
   orthogonality and a 1D double-copy covariance bound (`λ_min ≥ 1 + 2 t λ_min(H)`
   and `tr ≤ p + 2 t √p`).
3. Unified sub-exponential concentration on `rawAtomsMeasure p k` via MGF series and
   `1/4`-net reduction (`exists_quarter_net`, `opNorm_le_two_mul_net`), plus `L²` Chebyshev
   averaging (`chebyshev_rawAtoms_avg`).
4. Assembly of `step61_witness_bound`: under the spectral and sample-size bounds
   above, failure probability of `GoodWit t H X` is at most
   `6 exp(-25 p) + 40960 / k`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Definitions and elementary properties of `phiClip` -/

/-- Clipping function `φ(s) = max (-8) (min 8 s)`. -/
def phiClip (s : ℝ) : ℝ :=
  max (-8) (min 8 s)

/-- Witness weight `c_i = k⁻¹ (1 + t (φ(q_i) - φ̄))` for `q_i = X_iᵀ H X_i`. -/
noncomputable def witnessCoef {p k : ℕ} (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin k → Fin p → ℝ) (i : Fin k) : ℝ :=
  (k : ℝ)⁻¹ * (1 + t * (phiClip (X i ⬝ᵥ H.mulVec (X i)) -
    (k : ℝ)⁻¹ * ∑ j : Fin k, phiClip (X j ⬝ᵥ H.mulVec (X j))))

/-- Witness matrix `M = ∑_i c_i X_i X_iᵀ`. -/
noncomputable def witnessMat {p k : ℕ} (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin k → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin k, witnessCoef t H X i • rankOneMat (X i)

/-- Step 6.1 good event on the witness matrix `M`. -/
def GoodWit {p k : ℕ} (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin k → Fin p → ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ lambdaMin (witnessMat t H X) ∧
  (witnessMat t H X).trace ≤ 2 * (p : ℝ) ∧
  3 * t / 4 ≤ frobInner H (witnessMat t H X)

lemma phiClip_abs_le (s : ℝ) : |phiClip s| ≤ 8 := by
  unfold phiClip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma phiClip_mono : Monotone phiClip := by
  intro a b hab
  unfold phiClip
  exact max_le_max_left (-8) (min_le_min_left 8 hab)

lemma phiClip_lipschitz (a b : ℝ) : |phiClip a - phiClip b| ≤ |a - b| := by
  unfold phiClip
  have hmin : |min (8 : ℝ) a - min 8 b| ≤ |a - b| := by
    rw [min_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
  have hmax : ∀ x y : ℝ, |max (-8 : ℝ) x - max (-8) y| ≤ |x - y| := fun x y => by
    rw [max_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]
  exact (hmax _ _).trans hmin

lemma phiClip_continuous : Continuous phiClip :=
  continuous_const.max (continuous_const.min continuous_id)

lemma phiClip_mul_ge (s : ℝ) : s ^ 2 - s ^ 4 / 64 ≤ s * phiClip s := by
  unfold phiClip
  by_cases h1 : s ≤ -8
  · rw [min_eq_right (by linarith : s ≤ 8), max_eq_left h1]
    have hs2 : 64 ≤ s ^ 2 := by nlinarith
    have hs4 : 64 * s ^ 2 ≤ s ^ 4 := by nlinarith [sq_nonneg s]
    linarith
  · push Not at h1
    by_cases h2 : 8 ≤ s
    · rw [min_eq_left h2, max_eq_right (by norm_num : (-8 : ℝ) ≤ 8)]
      have hs2 : 64 ≤ s ^ 2 := by nlinarith
      have hs4 : 64 * s ^ 2 ≤ s ^ 4 := by nlinarith [sq_nonneg s]
      linarith
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_right h1.le]
      have h4 : 0 ≤ s ^ 4 / 64 := by positivity
      linarith

/-! ### 2. Moments of `q(x) = xᵀ H x` under `stdGauss p` -/

lemma quadForm_continuous {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun x : Fin p → ℝ => x ⬝ᵥ H.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_finsetSum _ fun a _ =>
    (continuous_apply a).mul (continuous_finsetSum _ fun b _ =>
      continuous_const.mul (continuous_apply b))

lemma stdGauss_integrable_quadForm_pow {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    Integrable (fun x : Fin p → ℝ => (x ⬝ᵥ H.mulVec x) ^ m) (stdGauss p) := by
  refine ((stdGauss_integrable_euclidNormSq_pow (p := p) m).const_mul ((opNorm H) ^ m)).mono'
    ((quadForm_continuous H).pow m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_quadForm_le_opNorm H x) m

lemma stdGauss_quadForm_moments {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH_herm : H.IsHermitian) (hH_tr : H.trace = 0) (hH_frob : frobNormSq H = 1) :
    (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ∂(stdGauss p)) = 0 ∧
    (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ^ 2 ∂(stdGauss p)) = 2 ∧
    (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ^ 4 ∂(stdGauss p)) ≤ 60 := by
  obtain ⟨U, ev, hU1, _hU2, hspec⟩ := isHermitian_spectral_decomp hH_herm
  have htr : ∑ r : Fin p, ev r = 0 := by
    have h2 : (U * Matrix.diagonal ev * Uᵀ).trace = ∑ r : Fin p, ev r := by
      rw [Matrix.trace_mul_comm (U * Matrix.diagonal ev) Uᵀ, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, Matrix.trace_diagonal]
    rw [← h2, ← hspec]; exact hH_tr
  have hfrob : ∑ r : Fin p, (ev r) ^ 2 = 1 := by
    have h2 : frobNormSq (U * Matrix.diagonal ev * Uᵀ) = ∑ r : Fin p, (ev r) ^ 2 := by
      rw [frobNormSq_conj_orth hU1, frobNormSq_eq_sum]
      refine Finset.sum_congr rfl fun r _ => by simp [Matrix.diagonal_apply]
    rw [← h2, ← hspec]; exact hH_frob
  have hrot : ∀ m : ℕ,
      (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ^ m ∂(stdGauss p)) =
        ∫ x : Fin p → ℝ, (∑ r : Fin p, ev r * ((x r) ^ 2 - 1)) ^ m ∂(stdGauss p) := by
    intro m
    rw [← stdGauss_integral_comp_orth hU1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    have hq : U.mulVec x ⬝ᵥ H.mulVec (U.mulVec x) = ∑ r : Fin p, ev r * (x r) ^ 2 := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      calc U.mulVec x ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec x)
          = (x ᵥ* Uᵀ) ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec x) := by rw [Matrix.vecMul_transpose]
        _ = x ⬝ᵥ (Uᵀ * U).mulVec ((Matrix.diagonal ev).mulVec x) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ (Matrix.diagonal ev).mulVec x := by rw [hU1, Matrix.one_mulVec]
        _ = ∑ r : Fin p, ev r * (x r) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun r _ => by ring
    rw [hq]
    have hsub : ∑ r : Fin p, ev r * ((x r) ^ 2 - 1) = ∑ r : Fin p, ev r * (x r) ^ 2 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, htr, sub_zero]
    exact hsub.symm
  obtain ⟨hZ1, hZ2, _⟩ := gaussianReal_chiSq_centered_moments
  have hZ_int1 : Integrable (fun u : ℝ => u ^ 2 - 1) (gaussianReal 0 1) := by
    simpa using integrable_gaussianReal_chiSq_centered_pow 1
  have h1 : (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ∂(stdGauss p)) = 0 := by
    have hr := hrot 1
    simp only [pow_one] at hr
    rw [hr, integral_finsetSum _ fun r _ => (stdGauss_integrable_chiSq_centered_pow r 1).const_mul (ev r) |>.congr (Filter.Eventually.of_forall fun _ => by simp)]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_const_mul]
    have hmp := stdGauss_coord_law (p := p) r
    have hmap := integral_map (μ := stdGauss p) (f := fun u : ℝ => u ^ 2 - 1)
      hmp.measurable.aemeasurable ((continuous_pow 2).sub continuous_const).aestronglyMeasurable
    rw [hmp.map_eq, hZ1] at hmap
    rw [← hmap, mul_zero]
  have hZ_pair_int : ∀ r s : Fin p,
      Integrable (fun x : Fin p → ℝ => (x r ^ 2 - 1) * (x s ^ 2 - 1)) (stdGauss p) := by
    intro r s
    refine ((stdGauss_integrable_chiSq_centered_pow r 2).add
      (stdGauss_integrable_chiSq_centered_pow s 2)).mono'
      ((((continuous_apply r).pow 2).sub continuous_const).mul
        (((continuous_apply s).pow 2).sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |x r ^ 2 - 1| * |x s ^ 2 - 1| ≤ (x r ^ 2 - 1) ^ 2 + (x s ^ 2 - 1) ^ 2
    nlinarith [sq_nonneg (|x r ^ 2 - 1| - |x s ^ 2 - 1|), sq_abs (x r ^ 2 - 1),
      sq_abs (x s ^ 2 - 1)]
  have h2 : (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ^ 2 ∂(stdGauss p)) = 2 := by
    rw [hrot 2]
    have hexp : ∀ x : Fin p → ℝ, (∑ r : Fin p, ev r * (x r ^ 2 - 1)) ^ 2 =
        ∑ r : Fin p, ∑ s : Fin p, (ev r * ev s) * ((x r ^ 2 - 1) * (x s ^ 2 - 1)) := by
      intro x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ => (hZ_pair_int r s).const_mul _]
    have hinner : ∀ r : Fin p,
        (∫ x : Fin p → ℝ, ∑ s : Fin p, (ev r * ev s) * ((x r ^ 2 - 1) * (x s ^ 2 - 1)) ∂(stdGauss p)) =
        2 * (ev r) ^ 2 := by
      intro r
      rw [integral_finsetSum _ fun s _ => (hZ_pair_int r s).const_mul _, Finset.sum_eq_single r]
      · rw [integral_const_mul]
        have hsq : (∫ x : Fin p → ℝ, (x r ^ 2 - 1) * (x r ^ 2 - 1) ∂(stdGauss p)) = 2 := by
          have hmp := stdGauss_coord_law (p := p) r
          have hsq' : ∀ x : Fin p → ℝ, (x r ^ 2 - 1) * (x r ^ 2 - 1) = (x r ^ 2 - 1) ^ 2 :=
            fun x => (sq _).symm
          simp_rw [hsq']
          rw [← hZ2, ← hmp.map_eq]
          symm
          exact integral_map (measurable_pi_apply r).aemeasurable
            (((continuous_pow 2).sub continuous_const).pow 2).aestronglyMeasurable
        rw [hsq]; ring
      · intro s _ hsr
        rw [integral_const_mul, stdGauss_mul_coord_integral (Ne.symm hsr) hZ_int1 hZ_int1,
          hZ1, mul_zero, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hinner, ← Finset.mul_sum, hfrob]; ring
  have h4 : (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) ^ 4 ∂(stdGauss p)) ≤ 60 := by
    rw [hrot 4]
    have hexp : ∀ x : Fin p → ℝ, (∑ r : Fin p, ev r * (x r ^ 2 - 1)) ^ 4 =
        ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          (ev a * ev b * ev c * ev d) *
            ((x a ^ 2 - 1) * (x b ^ 2 - 1) * (x c ^ 2 - 1) * (x d ^ 2 - 1)) := by
      intro x
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
    have hterm : ∀ a b c d : Fin p,
        (ev a * ev b * ev c * ev d) *
          (if a = b ∧ b = c ∧ c = d then (60 : ℝ)
           else if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 4
           else 0) =
        48 * (if a = b ∧ b = c ∧ c = d then (ev a) ^ 4 else 0) +
        4 * (if a = b ∧ c = d then (ev a) ^ 2 * (ev c) ^ 2 else 0) +
        4 * (if a = c ∧ b = d then (ev a) ^ 2 * (ev b) ^ 2 else 0) +
        4 * (if a = d ∧ b = c then (ev a) ^ 2 * (ev b) ^ 2 else 0) := by
      intro a b c d
      by_cases h1' : a = b ∧ b = c ∧ c = d
      · rcases h1' with ⟨rfl, rfl, rfl⟩; simp; ring
      · by_cases h2' : a = b ∧ c = d
        · rcases h2' with ⟨rfl, rfl⟩
          have hac : a ≠ c := fun h => h1' ⟨rfl, h, rfl⟩
          simp [hac]; ring
        · by_cases h3' : a = c ∧ b = d
          · rcases h3' with ⟨rfl, rfl⟩
            have hab : a ≠ b := fun h => h1' ⟨h, h.symm, h⟩
            simp [hab, Ne.symm hab]; ring
          · by_cases h4' : a = d ∧ b = c
            · rcases h4' with ⟨rfl, rfl⟩
              have hab : a ≠ b := fun h => h1' ⟨h, rfl, h.symm⟩
              simp [hab, Ne.symm hab]; ring
            · simp [h1', h2', h3', h4']
    have hpull : ∀ a : Fin p,
        (∫ x : Fin p → ℝ,
          ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (ev a * ev b * ev c * ev d) *
              ((x a ^ 2 - 1) * (x b ^ 2 - 1) * (x c ^ 2 - 1) * (x d ^ 2 - 1)) ∂(stdGauss p)) =
        ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          (48 * (if a = b ∧ b = c ∧ c = d then (ev a) ^ 4 else 0) +
           4 * (if a = b ∧ c = d then (ev a) ^ 2 * (ev c) ^ 2 else 0) +
           4 * (if a = c ∧ b = d then (ev a) ^ 2 * (ev b) ^ 2 else 0) +
           4 * (if a = d ∧ b = c then (ev a) ^ 2 * (ev b) ^ 2 else 0)) := by
      intro a
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun d _ => (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_const_mul, stdGauss_quad_chiSq_centered_integral a b c d, hterm a b c d]
    simp_rw [hpull]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have s1 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        if a = b ∧ b = c ∧ c = d then (ev a) ^ 4 else 0) = ∑ r : Fin p, (ev r) ^ 4 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro d _ hda; simp [Ne.symm hda]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro c _ hca; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro b _ hba
        exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have s2 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        if a = b ∧ c = d then (ev a) ^ 2 * (ev c) ^ 2 else 0) = (∑ r : Fin p, (ev r) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; simp [Ne.symm hdc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro b _ hba
        exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have s3 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        if a = c ∧ b = d then (ev a) ^ 2 * (ev b) ^ 2 else 0) = (∑ r : Fin p, (ev r) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb; simp [Ne.symm hdb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hca; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have s4 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        if a = d ∧ b = c then (ev a) ^ 2 * (ev b) ^ 2 else 0) = (∑ r : Fin p, (ev r) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [Ne.symm hda]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hcb; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [s1, s2, s3, s4]
    have h4le : ∑ r : Fin p, (ev r) ^ 4 ≤ (∑ r : Fin p, (ev r) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]
      calc (ev r) ^ 4 = (ev r) ^ 2 * (ev r) ^ 2 := by ring
        _ ≤ ∑ s : Fin p, (ev r) ^ 2 * (ev s) ^ 2 :=
            Finset.single_le_sum (f := fun s : Fin p => (ev r) ^ 2 * (ev s) ^ 2)
              (fun s _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ r)
    rw [hfrob] at h4le ⊢
    linarith
  exact ⟨h1, h2, h4⟩

lemma stdGauss_quadForm_phiClip_bounds {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH_herm : H.IsHermitian) (hH_tr : H.trace = 0) (hH_frob : frobNormSq H = 1) :
    (17 / 16 : ℝ) ≤
      (∫ x : Fin p → ℝ, (x ⬝ᵥ H.mulVec x) * phiClip (x ⬝ᵥ H.mulVec x) ∂(stdGauss p)) ∧
    (∫ x : Fin p → ℝ, ((x ⬝ᵥ H.mulVec x) * phiClip (x ⬝ᵥ H.mulVec x)) ^ 2 ∂(stdGauss p)) ≤ 128 := by
  obtain ⟨_, hq2, hq4⟩ := stdGauss_quadForm_moments hH_herm hH_tr hH_frob
  have hcont_q : Continuous (fun x : Fin p → ℝ => x ⬝ᵥ H.mulVec x) := quadForm_continuous H
  have hcont_qh : Continuous (fun x : Fin p → ℝ => (x ⬝ᵥ H.mulVec x) * phiClip (x ⬝ᵥ H.mulVec x)) :=
    hcont_q.mul (phiClip_continuous.comp hcont_q)
  have hint_q2 := stdGauss_integrable_quadForm_pow H 2
  have hint_q4 := stdGauss_integrable_quadForm_pow H 4
  have hint_qh : Integrable (fun x : Fin p → ℝ => (x ⬝ᵥ H.mulVec x) * phiClip (x ⬝ᵥ H.mulVec x))
      (stdGauss p) := by
    refine ((hint_q2.add (integrable_const (1 : ℝ))).const_mul 8).mono'
      hcont_qh.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |phiClip (x ⬝ᵥ H.mulVec x)| ≤ 8 := phiClip_abs_le _
    have h2 : |x ⬝ᵥ H.mulVec x| ≤ (x ⬝ᵥ H.mulVec x) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|x ⬝ᵥ H.mulVec x| - 1), sq_abs (x ⬝ᵥ H.mulVec x)]
    change |x ⬝ᵥ H.mulVec x| * |phiClip (x ⬝ᵥ H.mulVec x)| ≤ 8 * ((x ⬝ᵥ H.mulVec x) ^ 2 + 1)
    nlinarith [abs_nonneg (x ⬝ᵥ H.mulVec x)]
  have hint_qh2 : Integrable (fun x : Fin p → ℝ => ((x ⬝ᵥ H.mulVec x) * phiClip (x ⬝ᵥ H.mulVec x)) ^ 2)
      (stdGauss p) := by
    refine (hint_q2.const_mul (64 : ℝ)).mono' (hcont_qh.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have h1 : (phiClip (x ⬝ᵥ H.mulVec x)) ^ 2 ≤ 64 := by
      rw [← sq_abs]
      nlinarith [phiClip_abs_le (x ⬝ᵥ H.mulVec x), abs_nonneg (phiClip (x ⬝ᵥ H.mulVec x))]
    change (x ⬝ᵥ H.mulVec x) ^ 2 * (phiClip (x ⬝ᵥ H.mulVec x)) ^ 2 ≤ 64 * (x ⬝ᵥ H.mulVec x) ^ 2
    nlinarith [sq_nonneg (x ⬝ᵥ H.mulVec x)]
  constructor
  · have hsub_int : Integrable (fun x : Fin p → ℝ => (x ⬝ᵥ H.mulVec x) ^ 2 - (x ⬝ᵥ H.mulVec x) ^ 4 / 64)
        (stdGauss p) := hint_q2.sub (hint_q4.div_const 64)
    have hle := integral_mono hsub_int hint_qh (fun x => phiClip_mul_ge (x ⬝ᵥ H.mulVec x))
    rw [integral_sub hint_q2 (hint_q4.div_const 64), integral_div, hq2] at hle
    linarith
  · have hle := integral_mono hint_qh2 (hint_q2.const_mul (64 : ℝ)) (fun x => by
      rw [mul_pow]
      have h1 : (phiClip (x ⬝ᵥ H.mulVec x)) ^ 2 ≤ 64 := by
        rw [← sq_abs]
        nlinarith [phiClip_abs_le (x ⬝ᵥ H.mulVec x), abs_nonneg (phiClip (x ⬝ᵥ H.mulVec x))]
      nlinarith [sq_nonneg (x ⬝ᵥ H.mulVec x)])
    rw [integral_const_mul, hq2] at hle
    linarith

/-! ### 3. Eigenbasis expectation matrix `EM0` -/

/-- 1D double-copy covariance bound for `phiClip`: monotonicity gives sign and
    1-Lipschitz gives `|𝔼[φ(r + λ Z²) (Z² - 1)]| ≤ 2 |λ|`. -/
lemma gaussianReal_phiClip_cov_bounds (r lam : ℝ) :
    (0 ≤ lam →
      0 ≤ ∫ u : ℝ, phiClip (r + lam * u ^ 2) * (u ^ 2 - 1) ∂(gaussianReal 0 1)) ∧
    |∫ u : ℝ, phiClip (r + lam * u ^ 2) * (u ^ 2 - 1) ∂(gaussianReal 0 1)| ≤ 2 * |lam| := by
  let γ : Measure ℝ := gaussianReal 0 1
  let f : ℝ → ℝ := fun u => phiClip (r + lam * u ^ 2)
  have hf_cont : Continuous f :=
    phiClip_continuous.comp (continuous_const.add (continuous_const.mul (continuous_pow 2)))
  have hf_bd : ∀ u : ℝ, |f u| ≤ 8 := fun u => phiClip_abs_le _
  have hm2 : (∫ u : ℝ, u ^ 2 ∂γ) = 1 := by
    have h := gaussianReal_even_moment 1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero] at h
    norm_num at h; exact h
  have hm4 : (∫ u : ℝ, u ^ 4 ∂γ) = 3 := by
    have h := gaussianReal_even_moment 2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one] at h
    norm_num at h; exact h
  have hint_u2 : Integrable (fun u : ℝ => u ^ 2) γ := integrable_gaussianReal_pow 2
  have hint_u4 : Integrable (fun u : ℝ => u ^ 4) γ := integrable_gaussianReal_pow 4
  have hint_dom : Integrable (fun z : ℝ × ℝ => 8 * (z.1 ^ 2 * 1 + 1 * z.2 ^ 2)) (γ.prod γ) :=
    ((hint_u2.mul_prod (integrable_const (1 : ℝ))).add
      ((integrable_const (1 : ℝ)).mul_prod hint_u2)).const_mul 8
  have hint_1 : Integrable (fun z : ℝ × ℝ => f z.1 * (z.1 ^ 2 - z.2 ^ 2)) (γ.prod γ) := by
    refine hint_dom.mono'
      ((hf_cont.comp continuous_fst).mul
        ((continuous_fst.pow 2).sub (continuous_snd.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |z.1 ^ 2 - z.2 ^ 2| ≤ z.1 ^ 2 + z.2 ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    change |f z.1| * |z.1 ^ 2 - z.2 ^ 2| ≤ 8 * (z.1 ^ 2 * 1 + 1 * z.2 ^ 2)
    nlinarith [hf_bd z.1, abs_nonneg (z.1 ^ 2 - z.2 ^ 2)]
  have hint_2 : Integrable (fun z : ℝ × ℝ => f z.2 * (z.2 ^ 2 - z.1 ^ 2)) (γ.prod γ) := by
    refine hint_dom.mono'
      ((hf_cont.comp continuous_snd).mul
        ((continuous_snd.pow 2).sub (continuous_fst.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |z.2 ^ 2 - z.1 ^ 2| ≤ z.1 ^ 2 + z.2 ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    change |f z.2| * |z.2 ^ 2 - z.1 ^ 2| ≤ 8 * (z.1 ^ 2 * 1 + 1 * z.2 ^ 2)
    nlinarith [hf_bd z.2, abs_nonneg (z.2 ^ 2 - z.1 ^ 2)]
  have hinner : ∀ u : ℝ, (∫ v : ℝ, f u * (u ^ 2 - v ^ 2) ∂γ) = f u * (u ^ 2 - 1) := by
    intro u
    rw [integral_const_mul, integral_sub (integrable_const (u ^ 2)) hint_u2, hm2,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hI1 : (∫ z : ℝ × ℝ, f z.1 * (z.1 ^ 2 - z.2 ^ 2) ∂(γ.prod γ)) =
      ∫ u : ℝ, f u * (u ^ 2 - 1) ∂γ := by
    rw [MeasureTheory.integral_prod _ hint_1]
    simp_rw [hinner]
  have hI2 : (∫ z : ℝ × ℝ, f z.2 * (z.2 ^ 2 - z.1 ^ 2) ∂(γ.prod γ)) =
      ∫ v : ℝ, f v * (v ^ 2 - 1) ∂γ := by
    rw [MeasureTheory.integral_prod_symm _ hint_2]
    simp_rw [hinner]
  have h2I : 2 * (∫ u : ℝ, f u * (u ^ 2 - 1) ∂γ) =
      ∫ z : ℝ × ℝ, (f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2) ∂(γ.prod γ) := by
    have hadd : (fun z : ℝ × ℝ => (f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2)) =
        fun z => f z.1 * (z.1 ^ 2 - z.2 ^ 2) + f z.2 * (z.2 ^ 2 - z.1 ^ 2) := by
      funext z; ring
    rw [hadd, integral_add hint_1 hint_2, hI1, hI2]; ring
  constructor
  · intro hlam
    have hnn : 0 ≤ ∫ z : ℝ × ℝ, (f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2) ∂(γ.prod γ) := by
      refine integral_nonneg fun z => ?_
      dsimp only [f]
      rcases le_total (z.1 ^ 2) (z.2 ^ 2) with h | h
      · have hle : r + lam * z.1 ^ 2 ≤ r + lam * z.2 ^ 2 := by nlinarith
        have hphi : phiClip (r + lam * z.1 ^ 2) ≤ phiClip (r + lam * z.2 ^ 2) := phiClip_mono hle
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hle : r + lam * z.2 ^ 2 ≤ r + lam * z.1 ^ 2 := by nlinarith
        have hphi : phiClip (r + lam * z.2 ^ 2) ≤ phiClip (r + lam * z.1 ^ 2) := phiClip_mono hle
        exact mul_nonneg (by linarith) (by linarith)
    linarith
  · have hint_diff : Integrable (fun z : ℝ × ℝ => (f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2)) (γ.prod γ) := by
      have heq : (fun z : ℝ × ℝ => (f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2)) =
          fun z => f z.1 * (z.1 ^ 2 - z.2 ^ 2) + f z.2 * (z.2 ^ 2 - z.1 ^ 2) := funext fun _ => by ring
      rw [heq]; exact hint_1.add hint_2
    have hint_sq : Integrable (fun z : ℝ × ℝ => (z.1 ^ 2 - z.2 ^ 2) ^ 2) (γ.prod γ) := by
      have heq : (fun z : ℝ × ℝ => (z.1 ^ 2 - z.2 ^ 2) ^ 2) =
          fun z => z.1 ^ 4 * 1 - 2 * (z.1 ^ 2 * z.2 ^ 2) + 1 * z.2 ^ 4 := funext fun _ => by ring
      rw [heq]
      exact ((hint_u4.mul_prod (integrable_const (1 : ℝ))).sub
        ((hint_u2.mul_prod hint_u2).const_mul 2)).add
        ((integrable_const (1 : ℝ)).mul_prod hint_u4)
    have hsq_val : (∫ z : ℝ × ℝ, (z.1 ^ 2 - z.2 ^ 2) ^ 2 ∂(γ.prod γ)) = 4 := by
      have heq : (fun z : ℝ × ℝ => (z.1 ^ 2 - z.2 ^ 2) ^ 2) =
          fun z => z.1 ^ 4 * 1 - 2 * (z.1 ^ 2 * z.2 ^ 2) + 1 * z.2 ^ 4 := funext fun _ => by ring
      have i1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 4 * 1) (γ.prod γ) :=
        hint_u4.mul_prod (integrable_const (1 : ℝ))
      have i2 : Integrable (fun z : ℝ × ℝ => 2 * (z.1 ^ 2 * z.2 ^ 2)) (γ.prod γ) :=
        (hint_u2.mul_prod hint_u2).const_mul 2
      have i3 : Integrable (fun z : ℝ × ℝ => 1 * z.2 ^ 4) (γ.prod γ) :=
        (integrable_const (1 : ℝ)).mul_prod hint_u4
      have i12 : Integrable (fun z : ℝ × ℝ => z.1 ^ 4 * 1 - 2 * (z.1 ^ 2 * z.2 ^ 2)) (γ.prod γ) :=
        i1.sub i2
      rw [heq, integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
        integral_prod_mul (f := fun u : ℝ => u ^ 4) (g := fun _ : ℝ => (1 : ℝ)),
        integral_prod_mul (f := fun u : ℝ => u ^ 2) (g := fun v : ℝ => v ^ 2),
        integral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := fun v : ℝ => v ^ 4),
        hm4, hm2, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        mul_one]
      norm_num
    have hpt : ∀ z : ℝ × ℝ,
        |(f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2)| ≤ |lam| * (z.1 ^ 2 - z.2 ^ 2) ^ 2 := by
      intro z
      rw [abs_mul]
      have hlip : |f z.1 - f z.2| ≤ |lam| * |z.1 ^ 2 - z.2 ^ 2| := by
        dsimp only [f]
        calc |phiClip (r + lam * z.1 ^ 2) - phiClip (r + lam * z.2 ^ 2)|
            ≤ |(r + lam * z.1 ^ 2) - (r + lam * z.2 ^ 2)| := phiClip_lipschitz _ _
          _ = |lam * (z.1 ^ 2 - z.2 ^ 2)| := by ring_nf
          _ = |lam| * |z.1 ^ 2 - z.2 ^ 2| := abs_mul _ _
      calc |f z.1 - f z.2| * |z.1 ^ 2 - z.2 ^ 2|
          ≤ (|lam| * |z.1 ^ 2 - z.2 ^ 2|) * |z.1 ^ 2 - z.2 ^ 2| :=
            mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = |lam| * (|z.1 ^ 2 - z.2 ^ 2| ^ 2) := by ring
        _ = |lam| * (z.1 ^ 2 - z.2 ^ 2) ^ 2 := by rw [sq_abs]
    have habs : |2 * (∫ u : ℝ, f u * (u ^ 2 - 1) ∂γ)| ≤ 4 * |lam| := by
      rw [h2I]
      calc |∫ z : ℝ × ℝ, (f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2) ∂(γ.prod γ)|
          ≤ ∫ z : ℝ × ℝ, |(f z.1 - f z.2) * (z.1 ^ 2 - z.2 ^ 2)| ∂(γ.prod γ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ × ℝ, |lam| * (z.1 ^ 2 - z.2 ^ 2) ^ 2 ∂(γ.prod γ) :=
            integral_mono hint_diff.abs (hint_sq.const_mul _) hpt
        _ = |lam| * ∫ z : ℝ × ℝ, (z.1 ^ 2 - z.2 ^ 2) ^ 2 ∂(γ.prod γ) := integral_const_mul _ _
        _ = 4 * |lam| := by rw [hsq_val]; ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    linarith

lemma stdGauss_diag_phiClip_cov_bounds {p : ℕ} (ev : Fin p → ℝ) (a : Fin p) :
    (0 ≤ ev a →
      0 ≤ ∫ x : Fin p → ℝ, phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * ((x a) ^ 2 - 1) ∂(stdGauss p)) ∧
    |∫ x : Fin p → ℝ, phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * ((x a) ^ 2 - 1) ∂(stdGauss p)| ≤
      2 * |ev a| := by
  cases p with
  | zero => exact Fin.elim0 a
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) a
    have hmp : MeasurePreserving e.symm
        ((gaussianReal 0 1).prod (stdGauss n)) (stdGauss (n + 1)) := by
      unfold stdGauss
      exact (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => gaussianReal 0 1) a).symm
    have hint_g : Integrable (fun x : Fin (n + 1) → ℝ =>
        phiClip (∑ r : Fin (n + 1), ev r * (x r) ^ 2) * ((x a) ^ 2 - 1)) (stdGauss (n + 1)) := by
      have hdom := ((stdGauss_integrable_coord_pow a 2).add (integrable_const (1 : ℝ))).const_mul 8
      have hcont : Continuous (fun x : Fin (n + 1) → ℝ =>
          phiClip (∑ r : Fin (n + 1), ev r * (x r) ^ 2) * ((x a) ^ 2 - 1)) :=
        (phiClip_continuous.comp (continuous_finsetSum _ fun r _ =>
          continuous_const.mul ((continuous_apply r).pow 2))).mul
          (((continuous_apply a).pow 2).sub continuous_const)
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |x a ^ 2 - 1| ≤ (x a) ^ 2 + 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x a)]
      change |phiClip _| * |x a ^ 2 - 1| ≤ 8 * ((x a) ^ 2 + 1)
      nlinarith [phiClip_abs_le (∑ r : Fin (n + 1), ev r * (x r) ^ 2), abs_nonneg (x a ^ 2 - 1)]
    have hint_p : Integrable (fun q : ℝ × (Fin n → ℝ) =>
        phiClip (∑ r : Fin (n + 1), ev r * (e.symm q r) ^ 2) * ((e.symm q a) ^ 2 - 1))
        ((gaussianReal 0 1).prod (stdGauss n)) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_g
    have hsplit_q : ∀ (u : ℝ) (rest : Fin n → ℝ),
        (∑ r : Fin (n + 1), ev r * (e.symm (u, rest) r) ^ 2) =
          (∑ j : Fin n, ev (a.succAbove j) * (rest j) ^ 2) + ev a * u ^ 2 := by
      intro u rest
      rw [Fin.sum_univ_succAbove _ a, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by simp [e]
      · simp [e]
    have hrew : (∫ x : Fin (n + 1) → ℝ,
        phiClip (∑ r : Fin (n + 1), ev r * (x r) ^ 2) * ((x a) ^ 2 - 1) ∂(stdGauss (n + 1))) =
        ∫ rest : Fin n → ℝ,
          (∫ u : ℝ, phiClip ((∑ j : Fin n, ev (a.succAbove j) * (rest j) ^ 2) + ev a * u ^ 2) *
            (u ^ 2 - 1) ∂(gaussianReal 0 1)) ∂(stdGauss n) := by
      rw [← hmp.integral_comp e.symm.measurableEmbedding, MeasureTheory.integral_prod_symm _ hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hsplit_q u rest]
      simp [e]
    rw [hrew]
    constructor
    · intro hev
      refine integral_nonneg fun rest => ?_
      exact (gaussianReal_phiClip_cov_bounds _ (ev a)).1 hev
    · have hint_rest : Integrable (fun rest : Fin n → ℝ =>
          ∫ u : ℝ, phiClip ((∑ j : Fin n, ev (a.succAbove j) * (rest j) ^ 2) + ev a * u ^ 2) *
            (u ^ 2 - 1) ∂(gaussianReal 0 1)) (stdGauss n) := by
        have h1 := hint_p.integral_prod_right
        refine h1.congr (Filter.Eventually.of_forall fun rest => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only; rw [hsplit_q u rest]; simp [e]
      calc |∫ rest : Fin n → ℝ,
              (∫ u : ℝ, phiClip ((∑ j : Fin n, ev (a.succAbove j) * (rest j) ^ 2) + ev a * u ^ 2) *
                (u ^ 2 - 1) ∂(gaussianReal 0 1)) ∂(stdGauss n)|
          ≤ ∫ rest : Fin n → ℝ,
              |∫ u : ℝ, phiClip ((∑ j : Fin n, ev (a.succAbove j) * (rest j) ^ 2) + ev a * u ^ 2) *
                (u ^ 2 - 1) ∂(gaussianReal 0 1)| ∂(stdGauss n) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _rest : Fin n → ℝ, (2 * |ev a|) ∂(stdGauss n) :=
            integral_mono hint_rest.abs (integrable_const _) fun rest =>
              (gaussianReal_phiClip_cov_bounds _ (ev a)).2
        _ = 2 * |ev a| := by
            rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

lemma stdGauss_diag_phiClip_offdiag_zero {p : ℕ} (ev : Fin p → ℝ) (μ : ℝ)
    {a b : Fin p} (hab : a ≠ b) :
    (∫ x : Fin p → ℝ, (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x b) ∂(stdGauss p)) = 0 := by
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun r => if r = a then (-1 : ℝ) else 1
  have hS : Sᵀ * S = 1 := by
    ext i j
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; by_cases hia : i = a <;> simp [hia]
      · simp [hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinv := stdGauss_integral_comp_orth hS
    (fun x : Fin p → ℝ => (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x b))
  have hneg : ∀ x : Fin p → ℝ,
      (phiClip (∑ r : Fin p, ev r * (S.mulVec x r) ^ 2) - μ) * (S.mulVec x a * S.mulVec x b) =
      -((phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x b)) := by
    intro x
    have hsq : ∀ r : Fin p, (S.mulVec x r) ^ 2 = (x r) ^ 2 := by
      intro r
      simp only [S, Matrix.mulVec_diagonal]
      split_ifs <;> ring
    have ha : S.mulVec x a = -x a := by simp [S, Matrix.mulVec_diagonal]
    have hb : S.mulVec x b = x b := by simp [S, Matrix.mulVec_diagonal, Ne.symm hab]
    simp_rw [hsq, ha, hb]
    ring
  simp_rw [hneg, integral_neg] at hinv
  linarith

/-- Expected pre-centering witness matrix `𝔼[(1 + t(φ(q) - μ)) x xᵀ]`. -/
noncomputable def expWitnessM0 {p : ℕ} (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  let μ := ∫ x : Fin p → ℝ, phiClip (x ⬝ᵥ H.mulVec x) ∂(stdGauss p)
  Matrix.of fun r c =>
    ∫ x : Fin p → ℝ, (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (x r * x c) ∂(stdGauss p)

lemma expWitnessM0_isHermitian {p : ℕ} (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    (expWitnessM0 t H).IsHermitian := by
  ext r c
  simp only [expWitnessM0, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

lemma expWitnessM0_quadForm {p : ℕ} (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    let μ := ∫ x : Fin p → ℝ, phiClip (x ⬝ᵥ H.mulVec x) ∂(stdGauss p)
    v ⬝ᵥ (expWitnessM0 t H).mulVec v =
      ∫ x : Fin p → ℝ, (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p) := by
  intro μ
  have hint_rc : ∀ r c : Fin p,
      Integrable (fun x : Fin p → ℝ =>
        (v r * v c) * ((1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (x r * x c))) (stdGauss p) := by
    intro r c
    let B : ℝ := |v r * v c| * (1 + |t| * (8 + |μ|))
    have hdom := ((stdGauss_integrable_coord_pow r 2).add (stdGauss_integrable_coord_pow c 2)).const_mul B
    have hcont : Continuous (fun x : Fin p → ℝ =>
        (v r * v c) * ((1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (x r * x c))) :=
      continuous_const.mul
        ((continuous_const.add (continuous_const.mul
          ((phiClip_continuous.comp (quadForm_continuous H)).sub continuous_const))).mul
          ((continuous_apply r).mul (continuous_apply c)))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ))]
    have h1 : |1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)| ≤ 1 + |t| * (8 + |μ|) := by
      have ha := abs_add_le (1 : ℝ) (t * (phiClip (x ⬝ᵥ H.mulVec x) - μ))
      have hb : |phiClip (x ⬝ᵥ H.mulVec x) - μ| ≤ 8 + |μ| :=
        (abs_sub _ _).trans (add_le_add (phiClip_abs_le _) le_rfl)
      rw [abs_one, abs_mul] at ha
      nlinarith [abs_nonneg t]
    have h2 : |x r * x c| ≤ (x r) ^ 2 + (x c) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x r| - |x c|), sq_abs (x r), sq_abs (x c)]
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    calc |v r * v c| * (|1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)| * |x r * x c|)
        ≤ |v r * v c| * ((1 + |t| * (8 + |μ|)) * ((x r) ^ 2 + (x c) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = B * ((x r) ^ 2 + (x c) ^ 2) := by dsimp only [B]; ring
  have hexp : ∀ x : Fin p → ℝ,
      (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (v ⬝ᵥ x) ^ 2 =
      ∑ r : Fin p, ∑ c : Fin p,
        (v r * v c) * ((1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (x r * x c)) := by
    intro x
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hlhs : v ⬝ᵥ (expWitnessM0 t H).mulVec v =
      ∑ r : Fin p, ∑ c : Fin p, (v r * v c) *
        ∫ x : Fin p → ℝ, (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (x r * x c) ∂(stdGauss p) := by
    conv_lhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    show v r * ((∫ x : Fin p → ℝ, (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (x r * x c) ∂(stdGauss p)) * v c) = _
    ring
  rw [hlhs]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun c _ => hint_rc r c]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun c _ => hint_rc r c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul]

lemma expWitnessM0_spectral_and_trace {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH_herm : H.IsHermitian) (hH_tr : H.trace = 0)
    (hH_frob : frobNormSq H = 1) :
    1 + 2 * t * lambdaMin H ≤ lambdaMin (expWitnessM0 t H) ∧
    (expWitnessM0 t H).trace ≤ (p : ℝ) + 2 * t * Real.sqrt (p : ℝ) := by
  obtain ⟨U, ev, hU1, hU2, hspec⟩ := isHermitian_spectral_decomp hH_herm
  let μ : ℝ := ∫ x : Fin p → ℝ, phiClip (x ⬝ᵥ H.mulVec x) ∂(stdGauss p)
  have hfrob : ∑ r : Fin p, (ev r) ^ 2 = 1 := by
    have h2 : frobNormSq (U * Matrix.diagonal ev * Uᵀ) = ∑ r : Fin p, (ev r) ^ 2 := by
      rw [frobNormSq_conj_orth hU1, frobNormSq_eq_sum]
      refine Finset.sum_congr rfl fun r _ => by simp [Matrix.diagonal_apply]
    rw [← h2, ← hspec]; exact hH_frob
  have hqU : ∀ x : Fin p → ℝ, U.mulVec x ⬝ᵥ H.mulVec (U.mulVec x) = ∑ r : Fin p, ev r * (x r) ^ 2 := by
    intro x
    rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    calc U.mulVec x ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec x)
        = (x ᵥ* Uᵀ) ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec x) := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Uᵀ * U).mulVec ((Matrix.diagonal ev).mulVec x) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (Matrix.diagonal ev).mulVec x := by rw [hU1, Matrix.one_mulVec]
      _ = ∑ r : Fin p, ev r * (x r) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun r _ => by ring
  have hμ_diag : μ = ∫ x : Fin p → ℝ, phiClip (∑ r : Fin p, ev r * (x r) ^ 2) ∂(stdGauss p) := by
    dsimp only [μ]
    rw [← stdGauss_integral_comp_orth hU1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hqU x])
  let Cdiag : Fin p → ℝ := fun a =>
    ∫ x : Fin p → ℝ, phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * ((x a) ^ 2 - 1) ∂(stdGauss p)
  -- Express `vᵀ EM0 v` in the eigenbasis `w = Uᵀ v`
  have hquad_eig : ∀ v : Fin p → ℝ,
      v ⬝ᵥ (expWitnessM0 t H).mulVec v =
        euclidNormSq v + t * ∑ a : Fin p, Cdiag a * (Uᵀ.mulVec v a) ^ 2 := by
    intro v
    set w := Uᵀ.mulVec v
    have hdot : ∀ x : Fin p → ℝ, v ⬝ᵥ U.mulVec x = w ⬝ᵥ x := by
      intro x
      calc v ⬝ᵥ U.mulVec x = (v ᵥ* U) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
        _ = Uᵀ.mulVec v ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
    have hrew : ∀ x : Fin p → ℝ,
        (1 + t * (phiClip (U.mulVec x ⬝ᵥ H.mulVec (U.mulVec x)) - μ)) * (v ⬝ᵥ U.mulVec x) ^ 2 =
        (w ⬝ᵥ x) ^ 2 + t * ((phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (w ⬝ᵥ x) ^ 2) := by
      intro x; rw [hqU x, hdot x]; ring
    have hstep1 :
        (∫ x : Fin p → ℝ, (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)) =
        ∫ x : Fin p → ℝ,
          ((w ⬝ᵥ x) ^ 2 + t * ((phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (w ⬝ᵥ x) ^ 2))
          ∂(stdGauss p) := by
      rw [← stdGauss_integral_comp_orth hU1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => hrew x)
    rw [expWitnessM0_quadForm t H v]
    change (∫ x : Fin p → ℝ,
      (1 + t * (phiClip (x ⬝ᵥ H.mulVec x) - μ)) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)) = _
    rw [hstep1]
    have hint_w2 : Integrable (fun x : Fin p → ℝ => (w ⬝ᵥ x) ^ 2) (stdGauss p) :=
      stdGauss_integrable_dotProduct_pow w 1
    have hint_phi_w2 : Integrable (fun x : Fin p → ℝ =>
        (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (w ⬝ᵥ x) ^ 2) (stdGauss p) := by
      refine (hint_w2.const_mul (8 + |μ|)).mono'
        (((phiClip_continuous.comp (continuous_finsetSum _ fun r _ =>
          continuous_const.mul ((continuous_apply r).pow 2))).sub continuous_const).mul
          ((continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w ⬝ᵥ x))]
      have h1 : |phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ| ≤ 8 + |μ| :=
        (abs_sub _ _).trans (add_le_add (phiClip_abs_le _) le_rfl)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    rw [integral_add hint_w2 (hint_phi_w2.const_mul t), integral_const_mul,
      (stdGauss_dotProduct_moments w).1]
    have hUT : Uᵀᵀ * Uᵀ = 1 := by rwa [Matrix.transpose_transpose]
    have hw_norm : euclidNormSq w = euclidNormSq v := by
      dsimp only [w]
      exact euclidNormSq_mulVec_orth hUT v
    rw [hw_norm]
    congr 1; congr 1
    have hexp : ∀ x : Fin p → ℝ,
        (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (w ⬝ᵥ x) ^ 2 =
        ∑ a : Fin p, ∑ b : Fin p, (w a * w b) *
          ((phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x b)) := by
      intro x
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hint_ab : ∀ a b : Fin p, Integrable (fun x : Fin p → ℝ =>
        (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x b)) (stdGauss p) := by
      intro a b
      refine (((stdGauss_integrable_coord_pow a 2).add (stdGauss_integrable_coord_pow b 2)).const_mul
        (8 + |μ|)).mono'
        (((phiClip_continuous.comp (continuous_finsetSum _ fun r _ =>
          continuous_const.mul ((continuous_apply r).pow 2))).sub continuous_const).mul
          ((continuous_apply a).mul (continuous_apply b))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ| ≤ 8 + |μ| :=
        (abs_sub _ _).trans (add_le_add (phiClip_abs_le _) le_rfl)
      have h2 : |x a| * |x b| ≤ (x a) ^ 2 + (x b) ^ 2 := by
        nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint_ab a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hint_ab a b).const_mul _, Finset.sum_eq_single a]
    · rw [integral_const_mul]
      have hdiag_eq : (∫ x : Fin p → ℝ, (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x a)
          ∂(stdGauss p)) = Cdiag a := by
        have h1 : ∀ x : Fin p → ℝ,
            (phiClip (∑ r : Fin p, ev r * (x r) ^ 2) - μ) * (x a * x a) =
            phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * (x a) ^ 2 - μ * (x a) ^ 2 := fun x => by ring
        have h2 : ∀ x : Fin p → ℝ,
            phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * ((x a) ^ 2 - 1) =
            phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * (x a) ^ 2 -
              phiClip (∑ r : Fin p, ev r * (x r) ^ 2) := fun x => by ring
        have hint_p1 : Integrable (fun x : Fin p → ℝ =>
            phiClip (∑ r : Fin p, ev r * (x r) ^ 2) * (x a) ^ 2) (stdGauss p) := by
          refine ((stdGauss_integrable_coord_pow a 2).const_mul 8).mono'
            ((phiClip_continuous.comp (continuous_finsetSum _ fun r _ =>
              continuous_const.mul ((continuous_apply r).pow 2))).mul
              ((continuous_apply a).pow 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (x a))]
          exact mul_le_mul_of_nonneg_right (phiClip_abs_le _) (sq_nonneg _)
        have hint_p2 : Integrable (fun x : Fin p → ℝ =>
            phiClip (∑ r : Fin p, ev r * (x r) ^ 2)) (stdGauss p) := by
          refine (integrable_const (8 : ℝ)).mono'
            (phiClip_continuous.comp (continuous_finsetSum _ fun r _ =>
              continuous_const.mul ((continuous_apply r).pow 2))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact phiClip_abs_le _)
        have hxa2 : (∫ x : Fin p → ℝ, (x a) ^ 2 ∂(stdGauss p)) = 1 := by
          have h := stdGauss_coord_pow_integral (p := p) a 1
          simp only [mul_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, zero_add] at h
          exact h
        simp_rw [h1, Cdiag, h2]
        rw [integral_sub hint_p1 ((stdGauss_integrable_coord_pow a 2).const_mul μ),
          integral_sub hint_p1 hint_p2, integral_const_mul, hxa2, mul_one, hμ_diag]
      rw [hdiag_eq]; ring
    · intro b _ hba
      rw [integral_const_mul, stdGauss_diag_phiClip_offdiag_zero ev μ (Ne.symm hba), mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hlam_nonpos : lambdaMin H ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := trace_pos_of_lambdaMin_pos hp hpos
    linarith
  have hCdiag_ge : ∀ a : Fin p, 2 * lambdaMin H ≤ Cdiag a := by
    intro a
    have hbd := stdGauss_diag_phiClip_cov_bounds ev a
    have hev_ge : lambdaMin H ≤ ev a := by
      rw [hspec, lambdaMin_conj_orth hU1]
      exact lambdaMin_diagonal_le ev a
    rcases le_or_gt 0 (ev a) with h0 | h0
    · have := hbd.1 h0; linarith
    · have h1 := (abs_le.mp hbd.2).1
      rw [abs_of_neg h0] at h1
      linarith
  have hCdiag_le : ∀ a : Fin p, Cdiag a ≤ 2 * |ev a| := fun a =>
    (le_abs_self _).trans (stdGauss_diag_phiClip_cov_bounds ev a).2
  constructor
  · rw [le_lambdaMin_iff hp]
    intro v hv
    rw [hquad_eig v, mem_unitSphere_iff.mp hv]
    have hUT : Uᵀᵀ * Uᵀ = 1 := by rwa [Matrix.transpose_transpose]
    have hw_sq : ∑ a : Fin p, (Uᵀ.mulVec v a) ^ 2 = 1 := by
      have h1 := euclidNormSq_mulVec_orth hUT v
      rw [mem_unitSphere_iff.mp hv] at h1
      exact h1
    have hsum : 2 * lambdaMin H ≤ ∑ a : Fin p, Cdiag a * (Uᵀ.mulVec v a) ^ 2 := by
      calc 2 * lambdaMin H = ∑ a : Fin p, (2 * lambdaMin H) * (Uᵀ.mulVec v a) ^ 2 := by
            rw [← Finset.mul_sum, hw_sq, mul_one]
        _ ≤ ∑ a : Fin p, Cdiag a * (Uᵀ.mulVec v a) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hCdiag_ge a) (sq_nonneg _)
    nlinarith
  · have htr_eq : (expWitnessM0 t H).trace =
        ∑ a : Fin p, U.mulVec (Pi.single a 1) ⬝ᵥ (expWitnessM0 t H).mulVec (U.mulVec (Pi.single a 1)) := by
      have hconj : (expWitnessM0 t H).trace = (Uᵀ * expWitnessM0 t H * U).trace := by
        rw [Matrix.trace_mul_comm (Uᵀ * expWitnessM0 t H) U, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
      rw [hconj]
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : (Uᵀ * expWitnessM0 t H * U) a a =
          Pi.single a (1 : ℝ) ⬝ᵥ (Uᵀ * expWitnessM0 t H * U).mulVec (Pi.single a 1) := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h1]
      calc Pi.single a (1 : ℝ) ⬝ᵥ (Uᵀ * expWitnessM0 t H * U).mulVec (Pi.single a 1)
          = Pi.single a (1 : ℝ) ⬝ᵥ Uᵀ.mulVec ((expWitnessM0 t H).mulVec (U.mulVec (Pi.single a 1))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Pi.single a (1 : ℝ) ᵥ* Uᵀ) ⬝ᵥ (expWitnessM0 t H).mulVec (U.mulVec (Pi.single a 1)) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = U.mulVec (Pi.single a 1) ⬝ᵥ (expWitnessM0 t H).mulVec (U.mulVec (Pi.single a 1)) := by
              rw [Matrix.vecMul_transpose]
    rw [htr_eq]
    have hterm : ∀ a : Fin p,
        U.mulVec (Pi.single a 1) ⬝ᵥ (expWitnessM0 t H).mulVec (U.mulVec (Pi.single a 1)) =
        1 + t * Cdiag a := by
      intro a
      rw [hquad_eig (U.mulVec (Pi.single a 1)), euclidNormSq_mulVec_orth hU1,
        euclidNormSq_piSingle_one]
      have hUTU : Uᵀ.mulVec (U.mulVec (Pi.single a (1 : ℝ))) = Pi.single a 1 := by
        rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      rw [hUTU]
      congr 1; congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hcs : ∑ a : Fin p, |ev a| ≤ Real.sqrt (p : ℝ) := by
      have h1 := abs_dotProduct_le_euclidNorm_mul (fun _ : Fin p => (1 : ℝ)) (fun a => |ev a|)
      have hdot : (fun _ : Fin p => (1 : ℝ)) ⬝ᵥ (fun a => |ev a|) = ∑ a : Fin p, |ev a| := by
        simp [dotProduct]
      have hnn : 0 ≤ ∑ a : Fin p, |ev a| := Finset.sum_nonneg fun a _ => abs_nonneg _
      have hn1 : euclidNorm (fun _ : Fin p => (1 : ℝ)) = Real.sqrt (p : ℝ) := by
        simp [euclidNorm, euclidNormSq]
      have hn2 : euclidNorm (fun a : Fin p => |ev a|) = 1 := by
        simp [euclidNorm, euclidNormSq, sq_abs, hfrob]
      rw [hdot, abs_of_nonneg hnn, hn1, hn2, mul_one] at h1
      exact h1
    have hsum_le : ∑ a : Fin p, Cdiag a ≤ 2 * Real.sqrt (p : ℝ) := by
      calc ∑ a : Fin p, Cdiag a ≤ ∑ a : Fin p, 2 * |ev a| := Finset.sum_le_sum fun a _ => hCdiag_le a
        _ = 2 * ∑ a : Fin p, |ev a| := by rw [← Finset.mul_sum]
        _ ≤ 2 * Real.sqrt (p : ℝ) := by linarith
    nlinarith

/-! ### 4. Sub-exponential concentration on `rawAtomsMeasure p k` -/

lemma stdGauss_integrable_exp_eighth_euclidNormSq (p : ℕ) :
    Integrable (fun x : Fin p → ℝ => Real.exp ((1 / 8 : ℝ) * euclidNormSq x)) (stdGauss p) := by
  have h1 : Integrable (fun x : Fin p → ℝ => Real.exp (-(3 / 8 : ℝ) * euclidNormSq x)) volume :=
    integrable_exp_neg_mul_euclidNormSq (a := 3 / 8) (by norm_num)
  rw [stdGauss_eq_withDensity,
    integrable_withDensity_iff (stdGaussPDF_continuous p).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun x : Fin p → ℝ => Real.exp ((1 / 8 : ℝ) * euclidNormSq x) *
        (ENNReal.ofReal (stdGaussPDF p x)).toReal) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ ^ p * Real.exp (-(3 / 8 : ℝ) * euclidNormSq x) := by
    funext x
    rw [ENNReal.toReal_ofReal (stdGaussPDF_nonneg p x), stdGaussPDF_eq_exp]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [hrew]
  exact h1.const_mul _

/-- MGF bound for a sub-exponential variable on `stdGauss p` (eq. 6.5). -/
lemma stdGauss_subexp_mgf {p : ℕ} {Z : (Fin p → ℝ) → ℝ}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z (stdGauss p))
    {L : ℝ} (hL : 0 < L)
    (hZ_mom : ∀ m : ℕ, 2 ≤ m →
      (∫ x, |Z x - ∫ y, Z y ∂(stdGauss p)| ^ m ∂(stdGauss p)) ≤ (4 * L) ^ m * (m.factorial : ℝ))
    (hZ_exp : Integrable
      (fun x => Real.exp ((1 / (8 * L)) * |Z x - ∫ y, Z y ∂(stdGauss p)|)) (stdGauss p))
    {sgn : ℝ} (hsgn : |sgn| = 1) {s : ℝ} (hs0 : 0 < s) (hs_hi : s ≤ 1 / (8 * L)) :
    let μ := ∫ y, Z y ∂(stdGauss p)
    (∫ x, Real.exp (s * (sgn * (Z x - μ))) ∂(stdGauss p)) ≤ Real.exp (32 * L ^ 2 * s ^ 2) := by
  intro μ
  let W : (Fin p → ℝ) → ℝ := fun x => sgn * (Z x - μ)
  have hW_meas : Measurable W := measurable_const.mul (hZ_meas.sub measurable_const)
  have hW_abs : ∀ x, |W x| = |Z x - μ| := fun x => by
    dsimp only [W]; rw [abs_mul, hsgn, one_mul]
  have hW_mean : (∫ x, W x ∂(stdGauss p)) = 0 := by
    simp only [W, integral_const_mul, integral_sub hZ_int (integrable_const μ), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change sgn * (μ - μ) = 0; ring
  have hW_pow_int : ∀ m : ℕ, Integrable (fun x => (W x) ^ m) (stdGauss p) := by
    intro m
    refine (hZ_exp.const_mul ((8 * L) ^ m * (m.factorial : ℝ))).mono'
      (hW_meas.pow_const m).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow, hW_abs]
    have hexp := pow_div_factorial_le_exp (x := (1 / (8 * L)) * |Z x - μ|) (by positivity) m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : (1 / (8 * L)) ^ m * |Z x - μ| ^ m ≤
        (m.factorial : ℝ) * Real.exp ((1 / (8 * L)) * |Z x - μ|) := by
      rw [← mul_pow]; exact (div_le_iff₀ hfac).mp hexp |>.trans_eq (mul_comm _ _)
    have h2 : (8 * L) ^ m * (1 / (8 * L)) ^ m = 1 := by
      rw [← mul_pow]; field_simp [ne_of_gt hL]; simp
    calc |Z x - μ| ^ m = (8 * L) ^ m * ((1 / (8 * L)) ^ m * |Z x - μ| ^ m) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (8 * L) ^ m * ((m.factorial : ℝ) * Real.exp ((1 / (8 * L)) * |Z x - μ|)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (8 * L) ^ m * (m.factorial : ℝ) * Real.exp ((1 / (8 * L)) * |Z x - μ|) := by ring
  have hW_abs_pow_int : ∀ m : ℕ, Integrable (fun x => |W x| ^ m) (stdGauss p) := by
    intro m
    have h := (hW_pow_int m).abs
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [abs_pow]
  have hint_term : ∀ m : ℕ, Integrable (fun x => (s * W x) ^ m / (m.factorial : ℝ)) (stdGauss p) := by
    intro m
    have heq : (fun x => (s * W x) ^ m / (m.factorial : ℝ)) =
        fun x => (s ^ m / (m.factorial : ℝ)) * (W x) ^ m := funext fun x => by rw [mul_pow]; ring
    rw [heq]; exact (hW_pow_int m).const_mul _
  let S : ℕ → (Fin p → ℝ) → ℝ := fun N x => ∑ m ∈ Finset.range N, (s * W x) ^ m / (m.factorial : ℝ)
  have hS_tendsto : Filter.Tendsto (fun N => ∫ x, S N x ∂(stdGauss p))
      Filter.atTop (nhds (∫ x, Real.exp (s * W x) ∂(stdGauss p))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => Real.exp ((1 / (8 * L)) * |Z x - μ|))
      (fun N => (Finset.measurable_sum _ fun m _ =>
        ((measurable_const.mul hW_meas).pow_const m).div_const _).aestronglyMeasurable)
      hZ_exp (fun N => Filter.Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs]
      calc |S N x|
          ≤ ∑ m ∈ Finset.range N, |(s * W x) ^ m / (m.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ Finset.range N, (s * |W x|) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun m _ => by
              simp only [abs_div, abs_pow, abs_mul, abs_of_pos hs0, Nat.abs_cast]
        _ ≤ Real.exp (s * |W x|) := Real.sum_le_exp_of_nonneg (by positivity) N
        _ ≤ Real.exp ((1 / (8 * L)) * |Z x - μ|) := by
            rw [hW_abs]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs_hi (abs_nonneg _))
    · refine Filter.Eventually.of_forall fun x => ?_
      have hhas : HasSum (fun n : ℕ => (s * W x) ^ n / (n.factorial : ℝ)) (Real.exp (s * W x)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (s * W x)
      simpa [S] using hhas.tendsto_sum_nat
  have h4Ls : 4 * L * s ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hs_hi (by positivity : (0 : ℝ) ≤ 4 * L)
    have hcalc : 4 * L * (1 / (8 * L)) = 1 / 2 := by field_simp [ne_of_gt hL]; ring
    linarith
  have hS_le : ∀ N : ℕ, 2 ≤ N → (∫ x, S N x ∂(stdGauss p)) ≤ 1 + 32 * L ^ 2 * s ^ 2 := by
    intro N hN
    rw [show (∫ x, S N x ∂(stdGauss p)) =
        ∑ m ∈ Finset.range N, ∫ x, (s * W x) ^ m / (m.factorial : ℝ) ∂(stdGauss p) from
      integral_finsetSum _ fun m _ => hint_term m]
    obtain ⟨K, rfl⟩ : ∃ K : ℕ, N = K + 2 := ⟨N - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hm0 : (∫ x : Fin p → ℝ, (s * W x) ^ 0 / ((0 : ℕ).factorial : ℝ) ∂(stdGauss p)) = 1 := by
      simp [Measure.real, measure_univ]
    have hm1 : (∫ x : Fin p → ℝ, (s * W x) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂(stdGauss p)) = 0 := by
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, integral_const_mul, hW_mean,
        mul_zero]
    rw [hm0, hm1, add_zero]
    have hterm : ∀ r ∈ Finset.range K,
        (∫ x, (s * W x) ^ (r + 2) / (((r + 2).factorial : ℝ)) ∂(stdGauss p)) ≤
        (4 * L * s) ^ 2 * (4 * L * s) ^ r := by
      intro r _
      have hfac : (0 : ℝ) < ((r + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hle1 : (∫ x, (s * W x) ^ (r + 2) / (((r + 2).factorial : ℝ)) ∂(stdGauss p)) ≤
          s ^ (r + 2) / ((r + 2).factorial : ℝ) * ∫ x, |W x| ^ (r + 2) ∂(stdGauss p) := by
        have heq : (fun x => (s * W x) ^ (r + 2) / (((r + 2).factorial : ℝ))) =
            fun x => (s ^ (r + 2) / ((r + 2).factorial : ℝ)) * (W x) ^ (r + 2) := by
          funext x; rw [mul_pow]; ring
        rw [heq, integral_const_mul]
        refine mul_le_mul_of_nonneg_left (integral_mono (hW_pow_int (r + 2)) (hW_abs_pow_int (r + 2))
          fun x => by have h := le_abs_self ((W x) ^ (r + 2)); rwa [abs_pow] at h) (by positivity)
      have hmom : (∫ x, |W x| ^ (r + 2) ∂(stdGauss p)) ≤ (4 * L) ^ (r + 2) * ((r + 2).factorial : ℝ) := by
        simp_rw [hW_abs]; exact hZ_mom (r + 2) (by omega)
      calc _ ≤ s ^ (r + 2) / ((r + 2).factorial : ℝ) *
              ((4 * L) ^ (r + 2) * ((r + 2).factorial : ℝ)) :=
            hle1.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
        _ = (4 * L * s) ^ 2 * (4 * L * s) ^ r := by
            field_simp [ne_of_gt hfac]
            rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]
            ring
    have hgeom : (∑ r ∈ Finset.range K, (4 * L * s) ^ r) ≤ 2 := by
      have hr : 4 * L * s ≠ 1 := by linarith
      rw [geom_sum_eq hr]
      have hrew : ((4 * L * s) ^ K - 1) / (4 * L * s - 1) = (1 - (4 * L * s) ^ K) / (1 - 4 * L * s) := by
        have h1 : 4 * L * s - 1 = -(1 - 4 * L * s) := by ring
        have h2 : (4 * L * s) ^ K - 1 = -(1 - (4 * L * s) ^ K) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hrew, div_le_iff₀ (by linarith)]
      have hnn : 0 ≤ (4 * L * s) ^ K := pow_nonneg (by positivity) K
      linarith
    have htail : (∑ r ∈ Finset.range K,
        ∫ x, (s * W x) ^ (r + 2) / (((r + 2).factorial : ℝ)) ∂(stdGauss p)) ≤
        32 * L ^ 2 * s ^ 2 := by
      calc _ ≤ ∑ r ∈ Finset.range K, (4 * L * s) ^ 2 * (4 * L * s) ^ r := Finset.sum_le_sum hterm
        _ = (4 * L * s) ^ 2 * ∑ r ∈ Finset.range K, (4 * L * s) ^ r := by rw [← Finset.mul_sum]
        _ ≤ (4 * L * s) ^ 2 * 2 := mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
        _ = 32 * L ^ 2 * s ^ 2 := by ring
    linarith
  have hlim : (∫ x, Real.exp (s * W x) ∂(stdGauss p)) ≤ 1 + 32 * L ^ 2 * s ^ 2 :=
    le_of_tendsto hS_tendsto (Filter.eventually_atTop.mpr ⟨2, hS_le⟩)
  exact hlim.trans (by linarith [Real.add_one_le_exp (32 * L ^ 2 * s ^ 2)])

/-- Two-sided sub-exponential tail on `rawAtomsMeasure p k` (eq. 6.5). -/
lemma rawAtomsMeasure_subexp_tail {p k : ℕ} (hk : 0 < k) {Z : (Fin p → ℝ) → ℝ}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z (stdGauss p))
    {L : ℝ} (hL : 0 < L)
    (hZ_mom : ∀ m : ℕ, 2 ≤ m →
      (∫ x, |Z x - ∫ y, Z y ∂(stdGauss p)| ^ m ∂(stdGauss p)) ≤ (4 * L) ^ m * (m.factorial : ℝ))
    (hZ_exp : Integrable
      (fun x => Real.exp ((1 / (8 * L)) * |Z x - ∫ y, Z y ∂(stdGauss p)|)) (stdGauss p))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 8 * L) :
    let μ := ∫ y, Z y ∂(stdGauss p)
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ |
      δ ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) := by
  intro μ
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let s : ℝ := δ / (64 * L ^ 2)
  have hs0 : 0 < s := by positivity
  have hs_hi : s ≤ 1 / (8 * L) := by
    dsimp only [s]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have honesided : ∀ (sgn : ℝ), |sgn| = 1 →
      rawAtomsMeasure p k {X : Fin k → Fin p → ℝ |
        δ ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) := by
    intro sgn hsgn
    let W : (Fin p → ℝ) → ℝ := fun x => sgn * (Z x - μ)
    have hW_meas : Measurable W := measurable_const.mul (hZ_meas.sub measurable_const)
    have hmgf1 : (∫ x, Real.exp (s * W x) ∂(stdGauss p)) ≤ Real.exp (32 * L ^ 2 * s ^ 2) :=
      stdGauss_subexp_mgf hZ_meas hZ_int hL hZ_mom hZ_exp hsgn hs0 hs_hi
    have hint_expW : Integrable (fun x => Real.exp (s * W x)) (stdGauss p) := by
      refine hZ_exp.mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul hW_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : W x ≤ |Z x - μ| := by
        calc W x ≤ |W x| := le_abs_self _
          _ = |Z x - μ| := by dsimp only [W]; rw [abs_mul, hsgn, one_mul]
      calc s * W x ≤ s * |Z x - μ| := mul_le_mul_of_nonneg_left h1 hs0.le
        _ ≤ (1 / (8 * L)) * |Z x - μ| := mul_le_mul_of_nonneg_right hs_hi (abs_nonneg _)
    have hprod_lint :
        (∫⁻ X : Fin k → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, W (X i))) ∂(rawAtomsMeasure p k)) ≤
        ENNReal.ofReal (Real.exp ((k : ℝ) * (32 * L ^ 2 * s ^ 2))) := by
      have hrew : ∀ X : Fin k → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, W (X i))) =
          ∏ i : Fin k, ENNReal.ofReal (Real.exp (s * W (X i))) := by
        intro X
        rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      simp_rw [hrew]
      unfold rawAtomsMeasure
      rw [lintegral_fin_prod_eq_prod (f := fun _ x => ENNReal.ofReal (Real.exp (s * W x)))
        (fun _ => (Real.continuous_exp.measurable.comp (measurable_const.mul hW_meas)).ennreal_ofReal),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ofReal_integral_eq_lintegral_ofReal hint_expW (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
      calc (ENNReal.ofReal (∫ x, Real.exp (s * W x) ∂(stdGauss p))) ^ k
          ≤ (ENNReal.ofReal (Real.exp (32 * L ^ 2 * s ^ 2))) ^ k :=
            pow_le_pow_left' (ENNReal.ofReal_le_ofReal hmgf1) k
        _ = ENNReal.ofReal ((Real.exp (32 * L ^ 2 * s ^ 2)) ^ k) :=
            (ENNReal.ofReal_pow (Real.exp_nonneg _) k).symm
        _ = ENNReal.ofReal (Real.exp ((k : ℝ) * (32 * L ^ 2 * s ^ 2))) := by rw [← Real.exp_nat_mul]
    have hmeas_sum : Measurable (fun X : Fin k → Fin p → ℝ =>
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, W (X i)))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun i _ => hW_meas.comp (measurable_pi_apply i)))).ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := rawAtomsMeasure p k) hmeas_sum.aemeasurable
      (ENNReal.ofReal (Real.exp (s * ((k : ℝ) * δ))))
    have hsub : {X : Fin k → Fin p → ℝ | δ ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} ⊆
        {X : Fin k → Fin p → ℝ | ENNReal.ofReal (Real.exp (s * ((k : ℝ) * δ))) ≤
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, W (X i)))} := by
      intro X hX
      have hX' : δ ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ) := hX
      have hsum : ∑ i : Fin k, W (X i) =
          (k : ℝ) * (sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)) := by
        simp only [W, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hkR]
      change ENNReal.ofReal (Real.exp (s * ((k : ℝ) * δ))) ≤
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, W (X i)))
      rw [hsum]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX' hkR.le) hs0.le))
    have hmul := (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hprod_lint)
    have hexp_opt : (k : ℝ) * (32 * L ^ 2 * s ^ 2) - s * ((k : ℝ) * δ) =
        -(k : ℝ) * δ ^ 2 / (128 * L ^ 2) := by
      dsimp only [s]; field_simp [ne_of_gt hL]; ring
    calc rawAtomsMeasure p k {X | δ ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)}
        = ENNReal.ofReal (Real.exp (-(s * ((k : ℝ) * δ)))) *
            (ENNReal.ofReal (Real.exp (s * ((k : ℝ) * δ))) *
              rawAtomsMeasure p k {X | δ ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(s * ((k : ℝ) * δ)))) *
            ENNReal.ofReal (Real.exp ((k : ℝ) * (32 * L ^ 2 * s ^ 2))) := mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← hexp_opt]
            congr 2; ring
  have hsub_two : {X : Fin k → Fin p → ℝ | δ ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ|} ⊆
      {X | δ ≤ 1 * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} ∪
      {X | δ ≤ (-1) * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} := by
    intro X hX
    have hX' : δ ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ| := hX
    rcases le_abs.mp hX' with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  calc rawAtomsMeasure p k {X | δ ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ|}
      ≤ rawAtomsMeasure p k ({X | δ ≤ 1 * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} ∪
          {X | δ ≤ (-1) * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)}) := measure_mono hsub_two
    _ ≤ rawAtomsMeasure p k {X | δ ≤ 1 * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} +
        rawAtomsMeasure p k {X | δ ≤ (-1) * ((k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - μ)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) +
        ENNReal.ofReal (Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) :=
        add_le_add (honesided 1 (by norm_num)) (honesided (-1) (by norm_num))
    _ = ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- Moment bound `𝔼[((v·x)² + 1)^m] ≤ 4^m m!` for `v ∈ S^{p-1}` and `m ≥ 2`. -/
lemma stdGauss_dotSq_add_one_moment_le {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ}
    (hv : v ∈ unitSphere p) {m : ℕ} (hm : 2 ≤ m) :
    (∫ x : Fin p → ℝ, ((v ⬝ᵥ x) ^ 2 + 1) ^ m ∂(stdGauss p)) ≤
      (4 : ℝ) ^ m * (m.factorial : ℝ) := by
  obtain ⟨O, hO1, hOe⟩ := exists_orth_mulVec_piSingle hp hv
  have hrot : (∫ x : Fin p → ℝ, ((v ⬝ᵥ x) ^ 2 + 1) ^ m ∂(stdGauss p)) =
      ∫ u : ℝ, (u ^ 2 + 1) ^ m ∂(gaussianReal 0 1) := by
    rw [← stdGauss_integral_comp_orth hO1]
    have hdot : ∀ x : Fin p → ℝ, v ⬝ᵥ O.mulVec x = x ⟨0, hp⟩ := by
      intro x
      calc v ⬝ᵥ O.mulVec x
          = O.mulVec (Pi.single ⟨0, hp⟩ 1) ⬝ᵥ O.mulVec x := by rw [hOe]
        _ = (Pi.single ⟨0, hp⟩ 1 ᵥ* Oᵀ) ⬝ᵥ O.mulVec x := by rw [Matrix.vecMul_transpose]
        _ = Pi.single ⟨0, hp⟩ 1 ⬝ᵥ (Oᵀ * O).mulVec x := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = Pi.single ⟨0, hp⟩ 1 ⬝ᵥ x := by rw [hO1, Matrix.one_mulVec]
        _ = x ⟨0, hp⟩ := by simp [dotProduct, Pi.single_apply]
    simp_rw [hdot]
    have hmp := stdGauss_coord_law (p := p) ⟨0, hp⟩
    rw [← hmp.map_eq]
    symm
    exact integral_map (measurable_pi_apply (⟨0, hp⟩ : Fin p)).aemeasurable
      (((continuous_pow 2).add continuous_const).pow m).aestronglyMeasurable
  rw [hrot]
  have hpt : ∀ u : ℝ, (u ^ 2 + 1) ^ m ≤ (2 : ℝ) ^ m * (u ^ (2 * m) + 1) := by
    intro u
    have h1 : u ^ 2 + 1 ≤ 2 * max (u ^ 2) 1 := by
      linarith [le_max_left (u ^ 2) (1 : ℝ), le_max_right (u ^ 2) (1 : ℝ)]
    have h2 : (u ^ 2 + 1) ^ m ≤ (2 : ℝ) ^ m * (max (u ^ 2) 1) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 m
    have h3 : (max (u ^ 2) 1) ^ m ≤ u ^ (2 * m) + 1 := by
      rcases le_total (u ^ 2) 1 with h | h
      · rw [max_eq_right h, one_pow]; linarith [pow_nonneg (sq_nonneg u) m, show u ^ (2 * m) = (u ^ 2) ^ m by rw [pow_mul]]
      · rw [max_eq_left h, ← pow_mul]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hint_lhs : Integrable (fun u : ℝ => (u ^ 2 + 1) ^ m) (gaussianReal 0 1) := by
    refine (((integrable_gaussianReal_pow (2 * m)).add (integrable_const (1 : ℝ))).const_mul
      ((2 : ℝ) ^ m)).mono' (((continuous_pow 2).add continuous_const).pow m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt u)
  have hdouble : ∀ n : ℕ, 1 ≤ n →
      (∏ r ∈ Finset.range n, (2 * (r : ℝ) + 1)) ≤ (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · simp
      · have ih' := ih hn'
        rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
        have hpow : (2 : ℝ) ^ (n + 1 - 1) = (2 : ℝ) ^ (n - 1) * 2 := by
          cases n with | zero => omega | succ n => simp [pow_succ]
        rw [hpow]
        have hle : 2 * (n : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc (∏ r ∈ Finset.range n, (2 * (r : ℝ) + 1)) * (2 * (n : ℝ) + 1)
            ≤ ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul ih' hle (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (n - 1) * 2 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by ring
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) * (m.factorial : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    nlinarith
  have hpow2 : (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ (m - 1) * (m.factorial : ℝ))) =
      (4 : ℝ) ^ m * (m.factorial : ℝ) := by
    have hm1 : 2 * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
      cases m with | zero => omega | succ m => simp [pow_succ, mul_comm]
    calc (2 : ℝ) ^ m * (2 * ((2 : ℝ) ^ (m - 1) * (m.factorial : ℝ)))
        = (2 : ℝ) ^ m * (2 * (2 : ℝ) ^ (m - 1)) * (m.factorial : ℝ) := by ring
      _ = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * (m.factorial : ℝ) := by rw [hm1]
      _ = (4 : ℝ) ^ m * (m.factorial : ℝ) := by rw [← mul_pow]; norm_num
  calc ∫ u : ℝ, (u ^ 2 + 1) ^ m ∂(gaussianReal 0 1)
      ≤ ∫ u : ℝ, (2 : ℝ) ^ m * (u ^ (2 * m) + 1) ∂(gaussianReal 0 1) :=
        integral_mono hint_lhs
          (((integrable_gaussianReal_pow (2 * m)).add (integrable_const 1)).const_mul _) hpt
    _ = (2 : ℝ) ^ m * ((∫ u : ℝ, u ^ (2 * m) ∂(gaussianReal 0 1)) + 1) := by
        rw [integral_const_mul, integral_add (integrable_gaussianReal_pow (2 * m)) (integrable_const 1),
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    _ = (2 : ℝ) ^ m * ((∏ r ∈ Finset.range m, (2 * (r : ℝ) + 1)) + 1) := by
        rw [gaussianReal_even_moment m]
    _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (m - 1) * (m.factorial : ℝ) + (2 : ℝ) ^ (m - 1) * (m.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hdouble m (by omega)) h1le) (by positivity)
    _ = (4 : ℝ) ^ m * (m.factorial : ℝ) := by rw [← two_mul]; exact hpow2

/-- Specialization of (6.5) to `Z(x) = a(x) * (v·x)²` with `|a(x)| ≤ L` and `v ∈ S^{p-1}`. -/
lemma rawAtomsMeasure_quadWeight_tail {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    {v : Fin p → ℝ} (hv : v ∈ unitSphere p)
    {a : (Fin p → ℝ) → ℝ} (ha_meas : Measurable a) {L : ℝ} (hL : 0 < L)
    (ha_bd : ∀ x, |a x| ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 8 * L) :
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ |
      δ ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, a (X i) * (v ⬝ᵥ X i) ^ 2) -
        ∫ x : Fin p → ℝ, a x * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) := by
  let Z : (Fin p → ℝ) → ℝ := fun x => a x * (v ⬝ᵥ x) ^ 2
  have hdot_meas : Measurable (fun x : Fin p → ℝ => (v ⬝ᵥ x) ^ 2) :=
    ((continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).pow 2).measurable
  have hZ_meas : Measurable Z := ha_meas.mul hdot_meas
  have hint_dot2 : Integrable (fun x : Fin p → ℝ => (v ⬝ᵥ x) ^ 2) (stdGauss p) := by
    simpa using stdGauss_integrable_dotProduct_pow v 1
  have hZ_int : Integrable Z (stdGauss p) := by
    refine (hint_dot2.const_mul L).mono' hZ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Z]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v ⬝ᵥ x))]
    exact mul_le_mul_of_nonneg_right (ha_bd x) (sq_nonneg _)
  set μ := ∫ x : Fin p → ℝ, Z x ∂(stdGauss p)
  have hμ_le : |μ| ≤ L := by
    calc |μ| ≤ ∫ x, |Z x| ∂(stdGauss p) := abs_integral_le_integral_abs
      _ ≤ ∫ x, L * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p) :=
          integral_mono hZ_int.abs (hint_dot2.const_mul L) fun x => by
            dsimp only [Z]; rw [abs_mul, abs_of_nonneg (sq_nonneg (v ⬝ᵥ x))]
            exact mul_le_mul_of_nonneg_right (ha_bd x) (sq_nonneg _)
      _ = L * ∫ x, (v ⬝ᵥ x) ^ 2 ∂(stdGauss p) := integral_const_mul _ _
      _ = L := by rw [(stdGauss_dotProduct_moments v).1, mem_unitSphere_iff.mp hv, mul_one]
  have hZ'_le : ∀ x : Fin p → ℝ, |Z x - μ| ≤ L * ((v ⬝ᵥ x) ^ 2 + 1) := by
    intro x
    have h1 : |Z x| ≤ L * (v ⬝ᵥ x) ^ 2 := by
      dsimp only [Z]; rw [abs_mul, abs_of_nonneg (sq_nonneg (v ⬝ᵥ x))]
      exact mul_le_mul_of_nonneg_right (ha_bd x) (sq_nonneg _)
    calc |Z x - μ| ≤ |Z x| + |μ| := abs_sub _ _
      _ ≤ L * (v ⬝ᵥ x) ^ 2 + L := add_le_add h1 hμ_le
      _ = L * ((v ⬝ᵥ x) ^ 2 + 1) := by ring
  have hZ_mom : ∀ m : ℕ, 2 ≤ m →
      (∫ x, |Z x - μ| ^ m ∂(stdGauss p)) ≤ (4 * L) ^ m * (m.factorial : ℝ) := by
    intro m hm
    have hint_dom : Integrable (fun x : Fin p → ℝ => L ^ m * ((v ⬝ᵥ x) ^ 2 + 1) ^ m) (stdGauss p) := by
      have hdom := (((stdGauss_integrable_dotProduct_pow v m).add (integrable_const (1 : ℝ))).const_mul
        ((2 * L) ^ m))
      refine hdom.mono'
        (measurable_const.mul ((hdot_meas.add measurable_const).pow_const m)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (v ⬝ᵥ x) ^ 2 + 1 ≤ 2 * max ((v ⬝ᵥ x) ^ 2) 1 := by
        linarith [le_max_left ((v ⬝ᵥ x) ^ 2) (1 : ℝ), le_max_right ((v ⬝ᵥ x) ^ 2) (1 : ℝ)]
      have h2 : ((v ⬝ᵥ x) ^ 2 + 1) ^ m ≤ (2 : ℝ) ^ m * (max ((v ⬝ᵥ x) ^ 2) 1) ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 m
      have h3 : (max ((v ⬝ᵥ x) ^ 2) 1) ^ m ≤ (v ⬝ᵥ x) ^ (2 * m) + 1 := by
        rcases le_total ((v ⬝ᵥ x) ^ 2) 1 with h | h
        · rw [max_eq_right h, one_pow]
          have : 0 ≤ (v ⬝ᵥ x) ^ (2 * m) := by rw [pow_mul]; positivity
          linarith
        · rw [max_eq_left h, ← pow_mul]; linarith
      calc L ^ m * ((v ⬝ᵥ x) ^ 2 + 1) ^ m
          ≤ L ^ m * ((2 : ℝ) ^ m * ((v ⬝ᵥ x) ^ (2 * m) + 1)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
              (by positivity)
        _ = (2 * L) ^ m * ((v ⬝ᵥ x) ^ (2 * m) + 1) := by rw [mul_pow]; ring
    have hint_lhs : Integrable (fun x => |Z x - μ| ^ m) (stdGauss p) := by
      refine hint_dom.mono'
        ((continuous_abs.measurable.comp (hZ_meas.sub measurable_const)).pow_const m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZ'_le x) m
    calc ∫ x, |Z x - μ| ^ m ∂(stdGauss p)
        ≤ ∫ x, L ^ m * ((v ⬝ᵥ x) ^ 2 + 1) ^ m ∂(stdGauss p) :=
          integral_mono hint_lhs hint_dom fun x => by
            rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ'_le x) m
      _ = L ^ m * ∫ x, ((v ⬝ᵥ x) ^ 2 + 1) ^ m ∂(stdGauss p) := integral_const_mul _ _
      _ ≤ L ^ m * ((4 : ℝ) ^ m * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (stdGauss_dotSq_add_one_moment_le hp hv hm) (by positivity)
      _ = (4 * L) ^ m * (m.factorial : ℝ) := by rw [mul_pow]; ring
  have hZ_exp : Integrable (fun x => Real.exp ((1 / (8 * L)) * |Z x - μ|)) (stdGauss p) := by
    refine ((stdGauss_integrable_exp_eighth_euclidNormSq p).const_mul (Real.exp (1 / 8))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (continuous_abs.measurable.comp (hZ_meas.sub measurable_const)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcs : (v ⬝ᵥ x) ^ 2 ≤ euclidNormSq x := by
      have h1 := abs_dotProduct_le_euclidNorm_mul v x
      rw [hv, one_mul] at h1
      rw [← sq_abs, ← euclidNorm_sq x]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hle := mul_le_mul_of_nonneg_left (hZ'_le x) (by positivity : (0 : ℝ) ≤ 1 / (8 * L))
    have hcalc : (1 / (8 * L)) * (L * ((v ⬝ᵥ x) ^ 2 + 1)) = 1 / 8 + (1 / 8 : ℝ) * (v ⬝ᵥ x) ^ 2 := by
      field_simp [ne_of_gt hL]; ring
    linarith
  exact rawAtomsMeasure_subexp_tail hk hZ_meas hZ_int hL hZ_mom hZ_exp hδ0 hδ_hi

/-- Specialization of (6.5) to bounded `|Z(x)| ≤ L`. -/
lemma rawAtomsMeasure_bounded_subexp_tail {p k : ℕ} (hk : 0 < k)
    {Z : (Fin p → ℝ) → ℝ} (hZ_meas : Measurable Z) {L : ℝ} (hL : 0 < L)
    (hZ_bd : ∀ x, |Z x| ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 8 * L) :
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ |
      δ ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - ∫ x : Fin p → ℝ, Z x ∂(stdGauss p)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * δ ^ 2 / (128 * L ^ 2))) := by
  have hZ_int : Integrable Z (stdGauss p) :=
    (integrable_const L).mono' hZ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hZ_bd x)
  set μ := ∫ x : Fin p → ℝ, Z x ∂(stdGauss p)
  have hμ_le : |μ| ≤ L := by
    calc |μ| ≤ ∫ x, |Z x| ∂(stdGauss p) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, L ∂(stdGauss p) := integral_mono hZ_int.abs (integrable_const L) hZ_bd
      _ = L := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hZ'_le : ∀ x, |Z x - μ| ≤ 2 * L := fun x =>
    (abs_sub _ _).trans (by linarith [hZ_bd x])
  have hZ_mom : ∀ m : ℕ, 2 ≤ m →
      (∫ x, |Z x - μ| ^ m ∂(stdGauss p)) ≤ (4 * L) ^ m * (m.factorial : ℝ) := by
    intro m _
    have h1 : ∀ x, |Z x - μ| ^ m ≤ (4 * L) ^ m * (m.factorial : ℝ) := fun x => by
      have ha : |Z x - μ| ^ m ≤ (4 * L) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) ((hZ'_le x).trans (by linarith)) m
      have hb : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * L) m]
    have hint : Integrable (fun x => |Z x - μ| ^ m) (stdGauss p) :=
      (integrable_const ((4 * L) ^ m * (m.factorial : ℝ))).mono'
        ((continuous_abs.measurable.comp (hZ_meas.sub measurable_const)).pow_const m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]; exact h1 x)
    calc ∫ x, |Z x - μ| ^ m ∂(stdGauss p)
        ≤ ∫ _x, (4 * L) ^ m * (m.factorial : ℝ) ∂(stdGauss p) :=
          integral_mono hint (integrable_const _) h1
      _ = (4 * L) ^ m * (m.factorial : ℝ) := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hZ_exp : Integrable (fun x => Real.exp ((1 / (8 * L)) * |Z x - μ|)) (stdGauss p) := by
    refine (integrable_const (Real.exp (1 / 4))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (continuous_abs.measurable.comp (hZ_meas.sub measurable_const)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (hZ'_le x) (by positivity : (0 : ℝ) ≤ 1 / (8 * L))
    have hcalc : (1 / (8 * L)) * (2 * L) = 1 / 4 := by field_simp [ne_of_gt hL]; ring
    linarith
  exact rawAtomsMeasure_subexp_tail hk hZ_meas hZ_int hL hZ_mom hZ_exp hδ0 hδ_hi

/-! ### 5. `L²` Chebyshev averaging on `rawAtomsMeasure p k` -/

lemma rawAtomsMeasure_coord_law {p k : ℕ} (i : Fin k) :
    MeasurePreserving (fun X : Fin k → Fin p → ℝ => X i) (rawAtomsMeasure p k) (stdGauss p) :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin k => stdGauss p) i

lemma chebyshev_rawAtoms_avg {p k : ℕ} (hk : 0 < k)
    {f : (Fin p → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf2_int : Integrable (fun x => (f x) ^ 2) (stdGauss p))
    {v : ℝ} (hv : (∫ x, (f x - ∫ y, f y ∂(stdGauss p)) ^ 2 ∂(stdGauss p)) ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := ∫ y, f y ∂(stdGauss p)
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ |
      ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|} ≤
      ENNReal.ofReal (v / (ε ^ 2 * (k : ℝ))) := by
  intro μ
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hf_int : Integrable f (stdGauss p) := by
    refine (hf2_int.add (integrable_const (1 : ℝ))).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    change |f x| ≤ (f x) ^ 2 + 1
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  let Y : (Fin p → ℝ) → ℝ := fun x => f x - μ
  have hY_meas : Measurable Y := hf_meas.sub measurable_const
  have hY_int : Integrable Y (stdGauss p) := hf_int.sub (integrable_const μ)
  have hY_mean : (∫ x, Y x ∂(stdGauss p)) = 0 := by
    simp only [Y, integral_sub hf_int (integrable_const μ), integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change μ - μ = 0; ring
  have hY2_int : Integrable (fun x => (Y x) ^ 2) (stdGauss p) := by
    have heq : (fun x => (Y x) ^ 2) = fun x => (f x) ^ 2 - 2 * μ * f x + μ ^ 2 :=
      funext fun x => by dsimp only [Y]; ring
    rw [heq]
    exact (hf2_int.sub (hf_int.const_mul (2 * μ))).add (integrable_const (μ ^ 2))
  have hY2_coord_int : ∀ i : Fin k,
      Integrable (fun X : Fin k → Fin p → ℝ => (Y (X i)) ^ 2) (rawAtomsMeasure p k) := by
    intro i
    have hmp := rawAtomsMeasure_coord_law (p := p) (k := k) i
    have h := hY2_int
    rw [← hmp.map_eq] at h
    exact (integrable_map_measure h.aestronglyMeasurable hmp.measurable.aemeasurable).mp h
  have hpair_int : ∀ i j : Fin k,
      Integrable (fun X : Fin k → Fin p → ℝ => Y (X i) * Y (X j)) (rawAtomsMeasure p k) := by
    intro i j
    refine ((hY2_coord_int i).add (hY2_coord_int j)).mono'
      ((hY_meas.comp (measurable_pi_apply i)).mul (hY_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |Y (X i)| * |Y (X j)| ≤ (Y (X i)) ^ 2 + (Y (X j)) ^ 2
    nlinarith [sq_nonneg (|Y (X i)| - |Y (X j)|), sq_abs (Y (X i)), sq_abs (Y (X j))]
  have hpair_zero : ∀ i j : Fin k, i ≠ j →
      (∫ X : Fin k → Fin p → ℝ, Y (X i) * Y (X j) ∂(rawAtomsMeasure p k)) = 0 := by
    intro i j hij
    let g0 : (Fin k → Fin p → ℝ) → (Fin p → ℝ) × (Fin p → ℝ) := fun X => (X i, X j)
    have hmp : MeasurePreserving g0 (rawAtomsMeasure p k) ((stdGauss p).prod (stdGauss p)) := by
      have hmeas : Measurable g0 := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      refine ⟨hmeas, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
      rw [Measure.map_apply hmeas (hA.prod hB)]
      let t : Fin k → Set (Fin p → ℝ) := fun r =>
        if r = i then A else if r = j then B else Set.univ
      have hpre : g0 ⁻¹' (A ×ˢ B) = Set.univ.pi t := by
        ext X
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, g0, t]
        constructor
        · rintro ⟨hiA, hjB⟩ r
          by_cases hri : r = i
          · subst hri; simpa using hiA
          · by_cases hrj : r = j
            · subst hrj; simp [hri, hjB]
            · simp [hri, hrj]
        · intro hX
          exact ⟨by simpa using hX i, by simpa [hij.symm] using hX j⟩
      rw [hpre, rawAtomsMeasure, Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, ← mul_assoc]
      have hrest : (∏ r ∈ (Finset.univ.erase i).erase j, stdGauss p (t r)) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [t, hri, hrj, measure_univ]
      rw [hrest, mul_one]; simp [t, hij.symm]
    have hprod := hY_int.mul_prod hY_int
    have hmap := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hprod.aestronglyMeasurable)
    rw [hmp.map_eq, integral_prod_mul, hY_mean, mul_zero] at hmap
    exact hmap.symm
  have hdiag : ∀ i : Fin k,
      (∫ X : Fin k → Fin p → ℝ, (Y (X i)) ^ 2 ∂(rawAtomsMeasure p k)) =
        ∫ x, (Y x) ^ 2 ∂(stdGauss p) := by
    intro i
    have hmp := rawAtomsMeasure_coord_law (p := p) (k := k) i
    have hmap := integral_map (μ := rawAtomsMeasure p k) (f := fun x => (Y x) ^ 2)
      hmp.measurable.aemeasurable (hY_meas.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hvar_sum :
      (∫ X : Fin k → Fin p → ℝ, (∑ i : Fin k, Y (X i)) ^ 2 ∂(rawAtomsMeasure p k)) ≤ (k : ℝ) * v := by
    have hexp : ∀ X : Fin k → Fin p → ℝ, (∑ i : Fin k, Y (X i)) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, Y (X i) * Y (X j) := fun X => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j]
    have hinner : ∀ i : Fin k,
        (∫ X : Fin k → Fin p → ℝ, ∑ j : Fin k, Y (X i) * Y (X j) ∂(rawAtomsMeasure p k)) =
          ∫ x, (Y x) ^ 2 ∂(stdGauss p) := by
      intro i
      rw [integral_finsetSum _ fun j _ => hpair_int i j, Finset.sum_eq_single i]
      · simpa [sq] using hdiag i
      · intro j _ hji; exact hpair_zero i j (Ne.symm hji)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)
  have hint_sq : Integrable (fun X : Fin k → Fin p → ℝ => (∑ i : Fin k, Y (X i)) ^ 2)
      (rawAtomsMeasure p k) := by
    have hexp : (fun X : Fin k → Fin p → ℝ => (∑ i : Fin k, Y (X i)) ^ 2) =
        fun X => ∑ i : Fin k, ∑ j : Fin k, Y (X i) * Y (X j) := funext fun X => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := rawAtomsMeasure p k)
    (f := fun X : Fin k → Fin p → ℝ => (∑ i : Fin k, Y (X i)) ^ 2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint_sq ((ε * (k : ℝ)) ^ 2)
  have hsub : {X : Fin k → Fin p → ℝ | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|} ⊆
      {X : Fin k → Fin p → ℝ | (ε * (k : ℝ)) ^ 2 ≤ (∑ i : Fin k, Y (X i)) ^ 2} := by
    intro X hX
    have hX' : ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ| := hX
    have hsum : ∑ i : Fin k, Y (X i) = (k : ℝ) * ((k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hkR]
    change (ε * (k : ℝ)) ^ 2 ≤ (∑ i : Fin k, Y (X i)) ^ 2
    rw [hsum, ← sq_abs ((k : ℝ) * ((k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ)), abs_mul,
      abs_of_pos hkR]
    have hlt : ε * (k : ℝ) < (k : ℝ) * |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ| := by nlinarith
    exact pow_le_pow_left₀ (by positivity) hlt.le 2
  have hle : (ε * (k : ℝ)) ^ 2 *
      (rawAtomsMeasure p k {X | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|}).toReal ≤ (k : ℝ) * v := by
    calc (ε * (k : ℝ)) ^ 2 *
            (rawAtomsMeasure p k {X | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|}).toReal
        ≤ (ε * (k : ℝ)) ^ 2 *
            (rawAtomsMeasure p k {X | (ε * (k : ℝ)) ^ 2 ≤ (∑ i : Fin k, Y (X i)) ^ 2}).toReal :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
            (sq_nonneg _)
      _ ≤ ∫ X, (∑ i : Fin k, Y (X i)) ^ 2 ∂(rawAtomsMeasure p k) := hmarkov
      _ ≤ (k : ℝ) * v := hvar_sum
  have htoReal : (rawAtomsMeasure p k {X | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|}).toReal ≤
      v / (ε ^ 2 * (k : ℝ)) := by
    have hpos : 0 < (ε * (k : ℝ)) ^ 2 := by positivity
    have h1 : (rawAtomsMeasure p k {X | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|}).toReal ≤
        ((k : ℝ) * v) / ((ε * (k : ℝ)) ^ 2) := (le_div_iff₀' hpos).mpr hle
    have h2 : ((k : ℝ) * v) / ((ε * (k : ℝ)) ^ 2) = v / (ε ^ 2 * (k : ℝ)) := by
      field_simp [ne_of_gt hε, ne_of_gt hkR]
    rwa [h2] at h1
  calc rawAtomsMeasure p k {X | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|}
      = ENNReal.ofReal (rawAtomsMeasure p k {X | ε < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - μ|}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (v / (ε ^ 2 * (k : ℝ))) := ENNReal.ofReal_le_ofReal htoReal

/-! ### 6. Step 6.1 main theorem (`step61_witness_bound`) -/

private lemma matrix_trace_le_mul_opNorm {p : ℕ} (E : Matrix (Fin p) (Fin p) ℝ) :
    E.trace ≤ (p : ℝ) * opNorm E := by
  unfold Matrix.trace Matrix.diag
  calc ∑ a : Fin p, E a a
      ≤ ∑ _a : Fin p, opNorm E := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := abs_quadForm_le_opNorm E (Pi.single a 1)
        rw [euclidNormSq_piSingle_one, mul_one] at h1
        have h2 : Pi.single a (1 : ℝ) ⬝ᵥ E.mulVec (Pi.single a 1) = E a a := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [h2] at h1
        exact (le_abs_self _).trans h1
    _ = (p : ℝ) * opNorm E := by simp

/-- **Step 6.1 (Conditional Guarantee for Fixed `H`):**
    For `1 ≤ p`, `1 ≤ k`, traceless Hermitian `H` with `‖H‖_F² = 1`, and
    `1 ≤ t ≤ √p / 16384`, `-1/16 ≤ t · λ_min(H)`, `2²⁸ p t² ≤ k`, the clipped witness
    `M = witnessMat t H X` satisfies `λ_min(M) ≥ 1/2`, `tr M ≤ 2p`, and `⟨H, M⟩ ≥ 3t/4`
    except with `rawAtomsMeasure p k` probability at most `6 e^{-25 p} + 40960 / k`. -/
theorem step61_witness_bound {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH_herm : H.IsHermitian)
    (hH_tr : H.trace = 0) (hH_frob : frobNormSq H = 1)
    {t : ℝ} (ht_lo : 1 ≤ t) (ht_hi : t ≤ Real.sqrt (p : ℝ) / 16384)
    (ht_beta : -(1 / 16 : ℝ) ≤ t * lambdaMin H)
    (hk_t : (2 : ℝ) ^ 28 * (p : ℝ) * t ^ 2 ≤ (k : ℝ)) :
    rawAtomsMeasure p k {X : Fin k → Fin p → ℝ | ¬ GoodWit t H X} ≤
      ENNReal.ofReal (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) := by
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have ht0 : 0 ≤ t := by linarith
  let q : (Fin p → ℝ) → ℝ := fun x => x ⬝ᵥ H.mulVec x
  let h : (Fin p → ℝ) → ℝ := fun x => phiClip (q x)
  let μ : ℝ := ∫ x : Fin p → ℝ, h x ∂(stdGauss p)
  have hq_cont : Continuous q := quadForm_continuous H
  have hh_cont : Continuous h := phiClip_continuous.comp hq_cont
  have hμ_abs : |μ| ≤ 8 := by
    have hint_h : Integrable h (stdGauss p) :=
      (integrable_const (8 : ℝ)).mono' hh_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact phiClip_abs_le _)
    calc |μ| ≤ ∫ x, |h x| ∂(stdGauss p) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (8 : ℝ) ∂(stdGauss p) := integral_mono hint_h.abs (integrable_const 8) (fun x => phiClip_abs_le _)
      _ = 8 := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  let aM0 : (Fin p → ℝ) → ℝ := fun x => 1 + t * (h x - μ)
  let M0 : (Fin k → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun X =>
    ∑ i : Fin k, ((k : ℝ)⁻¹ * aM0 (X i)) • rankOneMat (X i)
  let EM0 : Matrix (Fin p) (Fin p) ℝ := expWitnessM0 t H
  let D : (Fin k → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun X =>
    ∑ i : Fin k, (k : ℝ)⁻¹ • rankOneMat (X i)
  let hbar : (Fin k → Fin p → ℝ) → ℝ := fun X => (k : ℝ)⁻¹ * ∑ i : Fin k, h (X i)
  -- Helper for quadratic form of weighted sum of rank-one matrices
  have hquad_sum : ∀ (c : Fin k → ℝ) (X : Fin k → Fin p → ℝ) (v : Fin p → ℝ),
      v ⬝ᵥ (∑ i : Fin k, c i • rankOneMat (X i)).mulVec v =
      ∑ i : Fin k, c i * (v ⬝ᵥ X i) ^ 2 := by
    intro c X v
    have hmv : (∑ i : Fin k, c i • rankOneMat (X i)).mulVec v =
        ∑ i : Fin k, c i • (rankOneMat (X i)).mulVec v := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hmv, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dot_rankOneMat_mulVec]
  -- Hermitian properties
  have hM0_herm : ∀ X, (M0 X).IsHermitian := fun X => by
    ext r c
    simp only [M0, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, rankOneMat,
      Matrix.of_apply, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hD_herm : ∀ X, (D X).IsHermitian := fun X => by
    ext r c
    simp only [D, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, rankOneMat,
      Matrix.of_apply, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Five bad events
  let E1 : Set (Fin k → Fin p → ℝ) := {X | ¬ (opNorm (M0 X - EM0) ≤ 1 / 4)}
  let E2 : Set (Fin k → Fin p → ℝ) := {X | ¬ (opNorm (D X - 1) ≤ 1 / 4)}
  let E3 : Set (Fin k → Fin p → ℝ) := {X | ¬ (|t * (hbar X - μ)| ≤ 1 / 16)}
  let E4 : Set (Fin k → Fin p → ℝ) := {X | ¬ (1 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, q (X i) * h (X i))}
  let E5 : Set (Fin k → Fin p → ℝ) := {X | ¬ (|(k : ℝ)⁻¹ * ∑ i : Fin k, q (X i)| ≤ 1 / 64)}
  -- Deterministic implication: outside `E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5`, `GoodWit t H X` holds
  have hsub_all : {X : Fin k → Fin p → ℝ | ¬ GoodWit t H X} ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro X hnot
    by_contra hmem
    simp only [Set.mem_union, not_or, E1, E2, E3, E4, E5, Set.mem_ofPred_eq, not_not] at hmem
    rcases hmem with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    apply hnot
    -- Decomposition `witnessMat t H X = M0 X - (t * (hbar X - μ)) • D X`
    have hW_eq : witnessMat t H X = M0 X - (t * (hbar X - μ)) • D X := by
      ext r c
      simp only [witnessMat, witnessCoef, M0, D, aM0, hbar, h, q, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hD_op : opNorm (D X) ≤ 5 / 4 := by
      have htri := opNorm_add_le hp0 (D X - 1) 1
      rw [sub_add_cancel, opNorm_one hp0] at htri
      linarith
    have hW_op : opNorm (witnessMat t H X - EM0) ≤ 3 / 8 := by
      have hdiff : witnessMat t H X - EM0 = (M0 X - EM0) - (t * (hbar X - μ)) • D X := by
        rw [hW_eq]; abel
      rw [hdiff]
      have htri := opNorm_sub_le hp0 (M0 X - EM0) ((t * (hbar X - μ)) • D X)
      rw [opNorm_smul hp0] at htri
      have hmul : |t * (hbar X - μ)| * opNorm (D X) ≤ (1 / 16 : ℝ) * (5 / 4) :=
        mul_le_mul h3 hD_op (opNorm_nonneg _) (by norm_num)
      linarith
    obtain ⟨hEM_lam, hEM_tr⟩ := expWitnessM0_spectral_and_trace hp0 ht0 hH_herm hH_tr hH_frob
    refine ⟨?_, ?_, ?_⟩
    · -- `1/2 ≤ lambdaMin (witnessMat t H X)`
      have hlam := lambdaMin_sub_opNorm_ge hp0 (witnessMat t H X) EM0
      linarith
    · -- `(witnessMat t H X).trace ≤ 2 * p`
      have htr_diff : (witnessMat t H X).trace = EM0.trace + (witnessMat t H X - EM0).trace := by
        rw [Matrix.trace_sub]; ring
      have htr_err : (witnessMat t H X - EM0).trace ≤ (p : ℝ) * (3 / 8) :=
        (matrix_trace_le_mul_opNorm _).trans (mul_le_mul_of_nonneg_left hW_op hpR.le)
      have h2t : 2 * t * Real.sqrt (p : ℝ) ≤ (p : ℝ) / 8192 := by
        have hsq := Real.mul_self_sqrt hpR.le
        have := mul_le_mul_of_nonneg_right ht_hi (Real.sqrt_nonneg (p : ℝ))
        nlinarith
      linarith
    · -- `3 * t / 4 ≤ frobInner H (witnessMat t H X)`
      have hfi : frobInner H (witnessMat t H X) =
          t * ((k : ℝ)⁻¹ * ∑ i : Fin k, q (X i) * h (X i)) +
          (1 - t * hbar X) * ((k : ℝ)⁻¹ * ∑ i : Fin k, q (X i)) := by
        unfold witnessMat
        rw [frobInner_sum_right]
        simp_rw [frobInner_smul_right, frobInner_rankOneMat]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (k : ℝ)⁻¹ * (1 + t * (h (X i) - hbar X)) * q (X i) =
          t * ((k : ℝ)⁻¹ * (q (X i) * h (X i))) + (1 - t * hbar X) * ((k : ℝ)⁻¹ * q (X i))
        ring
      have hhbar_abs : |hbar X| ≤ 8 := by
        dsimp only [hbar]
        rw [abs_mul, abs_inv, abs_of_pos hkR]
        calc (k : ℝ)⁻¹ * |∑ i : Fin k, h (X i)|
            ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, |h (X i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hkR.le)
          _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, (8 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => phiClip_abs_le _) (inv_nonneg.mpr hkR.le)
          _ = 8 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hkR]
      have hcoef : |1 - t * hbar X| ≤ 1 + 8 * t := by
        calc |1 - t * hbar X| ≤ |1| + |t * hbar X| := abs_sub _ _
          _ = 1 + t * |hbar X| := by rw [abs_one, abs_mul, abs_of_nonneg ht0]
          _ ≤ 1 + 8 * t := by nlinarith
      have herr : |(1 - t * hbar X) * ((k : ℝ)⁻¹ * ∑ i : Fin k, q (X i))| ≤ (1 + 8 * t) / 64 := by
        rw [abs_mul]
        calc |1 - t * hbar X| * |(k : ℝ)⁻¹ * ∑ i : Fin k, q (X i)|
            ≤ (1 + 8 * t) * (1 / 64) := mul_le_mul hcoef h5 (abs_nonneg _) (by positivity)
          _ = (1 + 8 * t) / 64 := by ring
      have herr' := (abs_le.mp herr).1
      rw [hfi]
      nlinarith
  -- Obtain the `1/4`-net once for `E1` and `E2`
  obtain ⟨𝒩, h𝒩_sph, h𝒩_card, h𝒩_cov⟩ := exists_quarter_net hp0
  -- Bound `E1`: `rawAtomsMeasure p k E1 ≤ ofReal (2 * exp (-25 * p))`
  have hE1 : rawAtomsMeasure p k E1 ≤ ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) := by
    have haM0_meas : Measurable aM0 :=
      measurable_const.add (measurable_const.mul (hh_cont.measurable.sub measurable_const))
    have haM0_bd : ∀ x, |aM0 x| ≤ 17 * t := fun x => by
      dsimp only [aM0]
      have h1 : |h x - μ| ≤ 16 := (abs_sub _ _).trans (by linarith [phiClip_abs_le (q x)])
      calc |1 + t * (h x - μ)| ≤ |1| + |t * (h x - μ)| := abs_add_le _ _
        _ = 1 + t * |h x - μ| := by rw [abs_one, abs_mul, abs_of_nonneg ht0]
        _ ≤ 17 * t := by nlinarith
    have hsub1 : E1 ⊆ ⋃ v ∈ 𝒩, {X : Fin k → Fin p → ℝ |
        (1 / 8 : ℝ) ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, aM0 (X i) * (v ⬝ᵥ X i) ^ 2) -
          ∫ x : Fin p → ℝ, aM0 x * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|} := by
      intro X hX
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      apply hX
      have hop := opNorm_le_two_mul_net hp0 ((hM0_herm X).sub (expWitnessM0_isHermitian t H))
        h𝒩_sph h𝒩_cov (t := 1 / 8) fun v hv => by
        rw [Matrix.sub_mulVec, dotProduct_sub, hquad_sum, expWitnessM0_quadForm t H v]
        have hsum_eq : (∑ i : Fin k, ((k : ℝ)⁻¹ * aM0 (X i)) * (v ⬝ᵥ X i) ^ 2) =
            (k : ℝ)⁻¹ * ∑ i : Fin k, aM0 (X i) * (v ⬝ᵥ X i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]
        exact (hnot v hv).le
      linarith
    have hexp1 : -(k : ℝ) * (1 / 8 : ℝ) ^ 2 / (128 * (17 * t) ^ 2) ≤ -28 * (p : ℝ) := by
      have hden : (0 : ℝ) < 128 * (17 * t) ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have hnum : (28 * (p : ℝ)) * (128 * (17 * t) ^ 2) ≤ (k : ℝ) * (1 / 8 : ℝ) ^ 2 := by
        nlinarith [hk_t]
      linarith
    calc rawAtomsMeasure p k E1
        ≤ rawAtomsMeasure p k (⋃ v ∈ 𝒩, {X | (1 / 8 : ℝ) ≤ |(k : ℝ)⁻¹ *
            (∑ i : Fin k, aM0 (X i) * (v ⬝ᵥ X i) ^ 2) -
            ∫ x : Fin p → ℝ, aM0 x * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|}) := measure_mono hsub1
      _ ≤ ∑ v ∈ 𝒩, rawAtomsMeasure p k {X | (1 / 8 : ℝ) ≤ |(k : ℝ)⁻¹ *
            (∑ i : Fin k, aM0 (X i) * (v ⬝ᵥ X i) ^ 2) -
            ∫ x : Fin p → ℝ, aM0 x * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ 𝒩, ENNReal.ofReal (2 * Real.exp (-28 * (p : ℝ))) := by
          refine Finset.sum_le_sum fun v hv => ?_
          refine (rawAtomsMeasure_quadWeight_tail hp0 hk0 (h𝒩_sph v hv) haM0_meas
            (by positivity : 0 < 17 * t) haM0_bd (by norm_num) (by linarith)).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1)
            (by norm_num))
      _ = (𝒩.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-28 * (p : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((9 : ℝ) ^ p) * ENNReal.ofReal (2 * Real.exp (-28 * (p : ℝ))) := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h𝒩_card)
      _ = ENNReal.ofReal ((9 : ℝ) ^ p * (2 * Real.exp (-28 * (p : ℝ)))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (9 : ℝ) ^ p * (2 * Real.exp (-28 * (p : ℝ)))
              ≤ Real.exp (2.2 * (p : ℝ)) * (2 * Real.exp (-28 * (p : ℝ))) :=
                mul_le_mul_of_nonneg_right (nine_pow_le_exp_two_point_two p) (by positivity)
            _ = 2 * Real.exp (-25.8 * (p : ℝ)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            _ ≤ 2 * Real.exp (-25 * (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  -- Bound `E2`: `rawAtomsMeasure p k E2 ≤ ofReal (2 * exp (-25 * p))`
  have hE2 : rawAtomsMeasure p k E2 ≤ ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) := by
    have hsub2 : E2 ⊆ ⋃ v ∈ 𝒩, {X : Fin k → Fin p → ℝ |
        (1 / 8 : ℝ) ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, (1 : ℝ) * (v ⬝ᵥ X i) ^ 2) -
          ∫ x : Fin p → ℝ, (1 : ℝ) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|} := by
      intro X hX
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      apply hX
      have hop := opNorm_le_two_mul_net hp0 ((hD_herm X).sub Matrix.isHermitian_one)
        h𝒩_sph h𝒩_cov (t := 1 / 8) fun v hv => by
        rw [Matrix.sub_mulVec, dotProduct_sub, hquad_sum, Matrix.one_mulVec,
          ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp (h𝒩_sph v hv)]
        have hint1 : (∫ x : Fin p → ℝ, (1 : ℝ) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)) = 1 := by
          simp_rw [one_mul]; rw [(stdGauss_dotProduct_moments v).1, mem_unitSphere_iff.mp (h𝒩_sph v hv)]
        have hrew : (∑ i : Fin k, (k : ℝ)⁻¹ * (v ⬝ᵥ X i) ^ 2) - 1 =
            (k : ℝ)⁻¹ * (∑ i : Fin k, (1 : ℝ) * (v ⬝ᵥ X i) ^ 2) -
              ∫ x : Fin p → ℝ, (1 : ℝ) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p) := by
          rw [hint1, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        exact (hnot v hv).le
      linarith
    have hexp2 : -(k : ℝ) * (1 / 8 : ℝ) ^ 2 / (128 * (1 : ℝ) ^ 2) ≤ -28 * (p : ℝ) := by
      have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have hk_p : (2 : ℝ) ^ 28 * (p : ℝ) ≤ (k : ℝ) := by nlinarith [hk_t]
      linarith
    calc rawAtomsMeasure p k E2
        ≤ rawAtomsMeasure p k (⋃ v ∈ 𝒩, {X | (1 / 8 : ℝ) ≤ |(k : ℝ)⁻¹ *
            (∑ i : Fin k, (1 : ℝ) * (v ⬝ᵥ X i) ^ 2) -
            ∫ x : Fin p → ℝ, (1 : ℝ) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|}) := measure_mono hsub2
      _ ≤ ∑ v ∈ 𝒩, rawAtomsMeasure p k {X | (1 / 8 : ℝ) ≤ |(k : ℝ)⁻¹ *
            (∑ i : Fin k, (1 : ℝ) * (v ⬝ᵥ X i) ^ 2) -
            ∫ x : Fin p → ℝ, (1 : ℝ) * (v ⬝ᵥ x) ^ 2 ∂(stdGauss p)|} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ 𝒩, ENNReal.ofReal (2 * Real.exp (-28 * (p : ℝ))) := by
          refine Finset.sum_le_sum fun v hv => ?_
          refine (rawAtomsMeasure_quadWeight_tail hp0 hk0 (h𝒩_sph v hv) measurable_const
            (by norm_num : (0 : ℝ) < 1) (fun _ => by norm_num) (by norm_num) (by norm_num)).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2)
            (by norm_num))
      _ = (𝒩.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-28 * (p : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((9 : ℝ) ^ p) * ENNReal.ofReal (2 * Real.exp (-28 * (p : ℝ))) := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h𝒩_card)
      _ = ENNReal.ofReal ((9 : ℝ) ^ p * (2 * Real.exp (-28 * (p : ℝ)))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (9 : ℝ) ^ p * (2 * Real.exp (-28 * (p : ℝ)))
              ≤ Real.exp (2.2 * (p : ℝ)) * (2 * Real.exp (-28 * (p : ℝ))) :=
                mul_le_mul_of_nonneg_right (nine_pow_le_exp_two_point_two p) (by positivity)
            _ = 2 * Real.exp (-25.8 * (p : ℝ)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            _ ≤ 2 * Real.exp (-25 * (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  -- Bound `E3`: `rawAtomsMeasure p k E3 ≤ ofReal (2 * exp (-25 * p))`
  have hE3 : rawAtomsMeasure p k E3 ≤ ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) := by
    let Z : (Fin p → ℝ) → ℝ := fun x => t * h x
    have hsub3 : E3 ⊆ {X : Fin k → Fin p → ℝ |
        (1 / 16 : ℝ) ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - ∫ x : Fin p → ℝ, Z x ∂(stdGauss p)|} := by
      intro X hX
      simp only [E3, Set.mem_ofPred_eq, not_le] at hX
      have hrew : (k : ℝ)⁻¹ * (∑ i : Fin k, Z (X i)) - ∫ x : Fin p → ℝ, Z x ∂(stdGauss p) =
          t * (hbar X - μ) := by
        dsimp only [Z, hbar, μ]
        rw [← Finset.mul_sum, integral_const_mul]; ring
      rw [Set.mem_ofPred_eq, hrew]
      exact hX.le
    have hexp3 : -(k : ℝ) * (1 / 16 : ℝ) ^ 2 / (128 * (8 * t) ^ 2) ≤ -25 * (p : ℝ) := by
      have hden : (0 : ℝ) < 128 * (8 * t) ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      nlinarith [hk_t]
    refine (measure_mono hsub3).trans ?_
    refine (rawAtomsMeasure_bounded_subexp_tail (Z := Z) hk0 (measurable_const.mul hh_cont.measurable)
      (by positivity : 0 < 8 * t)
      (fun x => by change |t * h x| ≤ 8 * t; rw [abs_mul, abs_of_nonneg ht0]; nlinarith [phiClip_abs_le (q x)])
      (by norm_num : (0 : ℝ) < 1 / 16) (by linarith)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp3) (by norm_num))
  -- Bound `E4`: Chebyshev on `q * h`, at most `32768 / k`
  have hE4 : rawAtomsMeasure p k E4 ≤ ENNReal.ofReal (32768 / (k : ℝ)) := by
    obtain ⟨hqh_mean, hqh_sq⟩ := stdGauss_quadForm_phiClip_bounds hH_herm hH_tr hH_frob
    let f : (Fin p → ℝ) → ℝ := fun x => q x * h x
    have hf_cont : Continuous f := hq_cont.mul hh_cont
    have hf2_int : Integrable (fun x => (f x) ^ 2) (stdGauss p) := by
      refine ((stdGauss_integrable_quadForm_pow H 2).const_mul (64 : ℝ)).mono'
        (hf_cont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [f]; rw [mul_pow]
      have h1 : (h x) ^ 2 ≤ 64 := by
        rw [← sq_abs]; nlinarith [phiClip_abs_le (q x), abs_nonneg (h x)]
      change (q x) ^ 2 * (h x) ^ 2 ≤ 64 * (q x) ^ 2
      nlinarith [sq_nonneg (q x)]
    have hf_int : Integrable f (stdGauss p) := by
      refine (hf2_int.add (integrable_const (1 : ℝ))).mono' hf_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]; change |f x| ≤ (f x) ^ 2 + 1
      nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
    have hvar : (∫ x, (f x - ∫ y, f y ∂(stdGauss p)) ^ 2 ∂(stdGauss p)) ≤ 128 := by
      set m := ∫ y, f y ∂(stdGauss p)
      have heq : (fun x => (f x - m) ^ 2) = fun x => (f x) ^ 2 - 2 * m * f x + m ^ 2 :=
        funext fun _ => by ring
      have i12 : Integrable (fun x => (f x) ^ 2 - 2 * m * f x) (stdGauss p) :=
        hf2_int.sub (hf_int.const_mul (2 * m))
      rw [heq, integral_add i12 (integrable_const (m ^ 2)),
        integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      change (∫ x, (f x) ^ 2 ∂(stdGauss p)) - 2 * m * m + m ^ 2 ≤ 128
      nlinarith [sq_nonneg m, hqh_sq]
    have hsub4 : E4 ⊆ {X : Fin k → Fin p → ℝ |
        (1 / 16 : ℝ) < |(k : ℝ)⁻¹ * (∑ i : Fin k, f (X i)) - ∫ y, f y ∂(stdGauss p)|} := by
      intro X hX
      simp only [E4, Set.mem_ofPred_eq, not_le] at hX
      have h1 : (1 / 16 : ℝ) < (∫ y, f y ∂(stdGauss p)) - (k : ℝ)⁻¹ * ∑ i : Fin k, f (X i) := by
        linarith [hqh_mean]
      exact lt_of_lt_of_le h1 (by rw [abs_sub_comm]; exact le_abs_self _)
    refine (measure_mono hsub4).trans ?_
    refine (chebyshev_rawAtoms_avg hk0 hf_cont.measurable hf2_int hvar (by norm_num : (0 : ℝ) < 1 / 16)).trans ?_
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- Bound `E5`: Chebyshev on `q`, at most `8192 / k`
  have hE5 : rawAtomsMeasure p k E5 ≤ ENNReal.ofReal (8192 / (k : ℝ)) := by
    obtain ⟨hq1, hq2, _⟩ := stdGauss_quadForm_moments hH_herm hH_tr hH_frob
    have hvar : (∫ x, (q x - ∫ y, q y ∂(stdGauss p)) ^ 2 ∂(stdGauss p)) ≤ 2 := by
      simp_rw [q, hq1, sub_zero]; exact hq2.le
    have hsub5 : E5 ⊆ {X : Fin k → Fin p → ℝ |
        (1 / 64 : ℝ) < |(k : ℝ)⁻¹ * (∑ i : Fin k, q (X i)) - ∫ y, q y ∂(stdGauss p)|} := by
      intro X hX
      simp only [E5, Set.mem_ofPred_eq, not_le] at hX
      rw [Set.mem_ofPred_eq, hq1, sub_zero]; exact hX
    refine (measure_mono hsub5).trans ?_
    refine (chebyshev_rawAtoms_avg hk0 hq_cont.measurable (stdGauss_integrable_quadForm_pow H 2)
      hvar (by norm_num : (0 : ℝ) < 1 / 64)).trans ?_
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- Union bound over `E1 .. E5`
  calc rawAtomsMeasure p k {X : Fin k → Fin p → ℝ | ¬ GoodWit t H X}
      ≤ rawAtomsMeasure p k (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) := measure_mono hsub_all
    _ ≤ rawAtomsMeasure p k E1 + rawAtomsMeasure p k E2 + rawAtomsMeasure p k E3 +
          rawAtomsMeasure p k E4 + rawAtomsMeasure p k E5 := by
        calc rawAtomsMeasure p k (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5)
            ≤ rawAtomsMeasure p k (E1 ∪ E2 ∪ E3 ∪ E4) + rawAtomsMeasure p k E5 := measure_union_le _ _
          _ ≤ rawAtomsMeasure p k (E1 ∪ E2 ∪ E3) + rawAtomsMeasure p k E4 + rawAtomsMeasure p k E5 :=
              add_le_add_left (measure_union_le _ _) _
          _ ≤ rawAtomsMeasure p k (E1 ∪ E2) + rawAtomsMeasure p k E3 + rawAtomsMeasure p k E4 +
                rawAtomsMeasure p k E5 :=
              add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
          _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) +
          ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) +
          ENNReal.ofReal (2 * Real.exp (-25 * (p : ℝ))) +
          ENNReal.ofReal (32768 / (k : ℝ)) +
          ENNReal.ofReal (8192 / (k : ℝ)) :=
        add_le_add (add_le_add (add_le_add (add_le_add hE1 hE2) hE3) hE4) hE5
    _ = ENNReal.ofReal (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end OverICARecoveryThreshold
