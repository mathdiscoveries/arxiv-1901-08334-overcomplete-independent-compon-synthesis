/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GaussianMoments

/-!
# Spherical Moments, MGF Comparison, Traceless Quadratic Forms, and Subspace Projections

Proves **Lemma 3.1** of the OverICA Part 1 proof together with the exact variance
identity `sphereScoreVar G = (sigmaG G) ^ 2` (for C11) and the pushforward
invariance of `sphereMeasure` under orthonormal subspace projection and
renormalization (`d ↦ unitNormalize (Qᵀ d)`):

1. For `q ≥ 1`, unit `v`, `d` uniform on `S^{q-1}` and natural `m`, the coordinate bounds
   are `𝔼[(q (v · d)²)^m] ≤ (2m - 1)!!`
   and `√((4m - 1)!!) / m! ≤ 4^m`.
2. For the same `q`, `v` and `d`, the MGF comparison is `𝔼[exp(λ q (v · d)²)] ≤ (1 - 2λ)^{-1/2}` (`0 ≤ λ < 1/2`)
   and the upper tail for `t > 0` is `Pr(q (v · d)² ≥ t) ≤ √5 exp(-2t / 5)`.
3. Traceless symmetric quadratic-form moments (`0`, `2/(q(q+2)) ‖M‖_F²`,
   `≤ 60/(q²(q+2)²) ‖M‖_F⁴`, polarization `2/(q(q+2)) ⟨M, N⟩`) and
   `sphereScoreVar G = (sigmaG G)²`.
4. For `1 ≤ q ≤ p` and `Q : ℝ^{p × q}` with orthonormal columns, the module gives
   an orthogonal extension and Gaussian/spherical
   projection laws (`Qᵀ g ~ 𝒩(0, I_q)` and `unitNormalize (Qᵀ d) ~ Unif(S^{q-1})`).
   For `q = m < p` it gives the exact fourth moment `𝔼[‖Qᵀ d‖₂⁴] = m(m+2)/(p(p+2)) ≤ 3 m²/p²`, and,
   for `t > 0`, the subspace projection upper tail `Pr(‖Qᵀ d‖₂² ≥ 4(m + 2t)/p) ≤ exp(-t) + exp(-p/16)`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Coordinate Moments and Double-Factorial Bounds (Lemma 3.1(1)) -/

/-- **Lemma 3.1(1a):** For `q ≥ 1`, `v ∈ S^{q-1}`, and any `m : ℕ`,
    `𝔼[(q (v · d)²)^m] ≤ (2m - 1)!! = ∏_{r < m} (2r + 1)`. -/
lemma spherical_moment_le_doubleFactorial {q : ℕ} (hq : 0 < q)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) (m : ℕ) :
    (∫ d : Fin q → ℝ, ((q : ℝ) * (v ⬝ᵥ d) ^ 2) ^ m ∂(sphereMeasure q)) ≤
      ∏ r ∈ Finset.range m, (2 * (r : ℝ) + 1) := by
  rw [spherical_moment_eq hq hv m]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    have hterm : (q : ℝ) * ((2 * (n : ℝ) + 1) / ((q : ℝ) + 2 * (n : ℝ))) ≤ 2 * (n : ℝ) + 1 := by
      have hdenom : 0 < (q : ℝ) + 2 * (n : ℝ) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hdenom]
      nlinarith
    calc (q : ℝ) ^ n * (q : ℝ) *
            ((∏ r ∈ Finset.range n, ((2 * (r : ℝ) + 1) / ((q : ℝ) + 2 * (r : ℝ)))) *
              ((2 * (n : ℝ) + 1) / ((q : ℝ) + 2 * (n : ℝ))))
        = ((q : ℝ) ^ n * ∏ r ∈ Finset.range n, ((2 * (r : ℝ) + 1) / ((q : ℝ) + 2 * (r : ℝ)))) *
            ((q : ℝ) * ((2 * (n : ℝ) + 1) / ((q : ℝ) + 2 * (n : ℝ)))) := by ring
      _ ≤ (∏ r ∈ Finset.range n, (2 * (r : ℝ) + 1)) * (2 * (n : ℝ) + 1) :=
          mul_le_mul ih hterm (by positivity)
            (Finset.prod_nonneg fun r _ => by positivity)

/-- **Lemma 3.1(1b):** For every `m : ℕ` (in particular `m ≥ 1`),
    `√((4m - 1)!!) / m! ≤ 4^m`. -/
lemma sqrt_quadDoubleFactorial_div_factorial_le (m : ℕ) :
    Real.sqrt (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1)) / (m.factorial : ℝ) ≤ (4 : ℝ) ^ m := by
  have hprod_le : (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1)) ≤
      (16 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2) := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ,
        pow_succ, Nat.factorial_succ]
      have hpair : (2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 1) ≤
          16 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc (∏ r ∈ Finset.range (2 * n), (2 * (r : ℝ) + 1)) *
              (2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 1)
          = (∏ r ∈ Finset.range (2 * n), (2 * (r : ℝ) + 1)) *
              ((2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 1)) := by ring
        _ ≤ ((16 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) * (16 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul ih hpair (by positivity) (by positivity)
        _ = (16 : ℝ) ^ n * 16 * ((((n + 1) * n.factorial : ℕ) : ℝ)) ^ 2 := by
            push_cast; ring
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hfac_pos]
  calc Real.sqrt (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1))
      ≤ Real.sqrt ((16 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2)) := Real.sqrt_le_sqrt hprod_le
    _ = Real.sqrt (((4 : ℝ) ^ m * (m.factorial : ℝ)) ^ 2) := by
        congr 1; rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    _ = (4 : ℝ) ^ m * (m.factorial : ℝ) := Real.sqrt_sq (by positivity)

/-! ## 2. Spherical MGF Comparison and Coordinate-Squared Tail (Lemma 3.1(2)) -/

/-- **Lemma 3.1(2a):** For `q ≥ 1`, `v ∈ S^{q-1}`, and `0 ≤ λ < 1/2`,
    `𝔼[exp(λ q (v · d)²)] ≤ (1 - 2λ)^{-1/2}`. -/
lemma spherical_mgf_le {q : ℕ} (hq : 0 < q) {v : Fin q → ℝ} (hv : v ∈ unitSphere q)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (∫ d : Fin q → ℝ, Real.exp (lam * (q : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure q)) ≤
      (Real.sqrt (1 - 2 * lam))⁻¹ := by
  let X : (Fin q → ℝ) → ℝ := fun d => (q : ℝ) * (v ⬝ᵥ d) ^ 2
  have hX_cont : Continuous X :=
    continuous_const.mul ((Continuous.dotProduct continuous_const continuous_id).pow 2)
  have hX_ae_bd : ∀ᵐ d ∂(sphereMeasure q), 0 ≤ X d ∧ X d ≤ (q : ℝ) := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hq] with d hd
    refine ⟨mul_nonneg (Nat.cast_nonneg q) (sq_nonneg _), ?_⟩
    have hcs := abs_dotProduct_le_euclidNorm_mul v d
    rw [hv, hd, mul_one] at hcs
    have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
    dsimp only [X]; nlinarith
  have hint_pow : ∀ m : ℕ, Integrable (fun d => (lam * X d) ^ m / (m.factorial : ℝ))
      (sphereMeasure q) := by
    intro m
    refine (integrable_const ((lam * (q : ℝ)) ^ m / (m.factorial : ℝ))).mono'
      (((continuous_const.mul hX_cont).pow m).div_const _).aestronglyMeasurable ?_
    filter_upwards [hX_ae_bd] with d ⟨hd0, hdq⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdq hlam0) m)
      (Nat.cast_nonneg _)
  let S : ℕ → (Fin q → ℝ) → ℝ := fun N d =>
    ∑ m ∈ Finset.range N, (lam * X d) ^ m / (m.factorial : ℝ)
  have hS_tendsto : Filter.Tendsto (fun N => ∫ d, S N d ∂(sphereMeasure q))
      Filter.atTop (nhds (∫ d, Real.exp (lam * (q : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure q))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (lam * (q : ℝ)))
      (fun N => (continuous_finsetSum _ fun m _ =>
        ((continuous_const.mul hX_cont).pow m).div_const _).aestronglyMeasurable)
      (integrable_const _) (fun N => ?_) ?_
    · filter_upwards [hX_ae_bd] with d ⟨hd0, hdq⟩
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => by positivity)]
      calc S N d ≤ Real.exp (lam * X d) := Real.sum_le_exp_of_nonneg (by positivity) N
        _ ≤ Real.exp (lam * (q : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdq hlam0)
    · refine Filter.Eventually.of_forall fun d => ?_
      have hhas : HasSum (fun n : ℕ => (lam * X d) ^ n / (n.factorial : ℝ)) (Real.exp (lam * X d)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam * X d)
      have harg : lam * X d = lam * (q : ℝ) * (v ⬝ᵥ d) ^ 2 := by dsimp only [X]; ring
      show Filter.Tendsto (fun N => S N d) Filter.atTop
        (nhds (Real.exp (lam * (q : ℝ) * (v ⬝ᵥ d) ^ 2)))
      rw [← harg]
      exact hhas.tendsto_sum_nat
  have hint_gauss_exp : Integrable (fun x : ℝ => Real.exp (lam * x ^ 2)) (gaussianReal 0 1) := by
    refine integrable_gaussianReal_of_volume
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (lam * x ^ 2))).measurable ?_
    have hb : 0 < (1 - 2 * lam) / 2 := by linarith
    refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; unfold stdGaussPDF1
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hS_le : ∀ N : ℕ, (∫ d, S N d ∂(sphereMeasure q)) ≤ (Real.sqrt (1 - 2 * lam))⁻¹ := by
    intro N
    rw [integral_finsetSum _ fun m _ => hint_pow m]
    have hterm : ∀ m ∈ Finset.range N,
        (∫ d, (lam * X d) ^ m / (m.factorial : ℝ) ∂(sphereMeasure q)) ≤
        ∫ x : ℝ, (lam * x ^ 2) ^ m / (m.factorial : ℝ) ∂(gaussianReal 0 1) := by
      intro m _
      have h1 : (fun d : Fin q → ℝ => (lam * X d) ^ m / (m.factorial : ℝ)) =
          fun d => (lam ^ m / (m.factorial : ℝ)) * (X d) ^ m := by
        funext d; rw [mul_pow]; ring
      have h2 : (fun x : ℝ => (lam * x ^ 2) ^ m / (m.factorial : ℝ)) =
          fun x => (lam ^ m / (m.factorial : ℝ)) * x ^ (2 * m) := by
        funext x; rw [mul_pow, ← pow_mul]; ring
      rw [h1, h2, integral_const_mul, integral_const_mul, gaussianReal_even_moment m]
      exact mul_le_mul_of_nonneg_left (spherical_moment_le_doubleFactorial hq hv m) (by positivity)
    have hint_gpow : ∀ m : ℕ, Integrable (fun x : ℝ => (lam * x ^ 2) ^ m / (m.factorial : ℝ))
        (gaussianReal 0 1) := by
      intro m
      have h2 : (fun x : ℝ => (lam * x ^ 2) ^ m / (m.factorial : ℝ)) =
          fun x => (lam ^ m / (m.factorial : ℝ)) * x ^ (2 * m) := by
        funext x; rw [mul_pow, ← pow_mul]; ring
      rw [h2]; exact (integrable_gaussianReal_pow (2 * m)).const_mul _
    calc ∑ m ∈ Finset.range N, ∫ d, (lam * X d) ^ m / (m.factorial : ℝ) ∂(sphereMeasure q)
        ≤ ∑ m ∈ Finset.range N, ∫ x : ℝ, (lam * x ^ 2) ^ m / (m.factorial : ℝ) ∂(gaussianReal 0 1) :=
          Finset.sum_le_sum hterm
      _ = ∫ x : ℝ, (∑ m ∈ Finset.range N, (lam * x ^ 2) ^ m / (m.factorial : ℝ)) ∂(gaussianReal 0 1) :=
          (integral_finsetSum _ fun m _ => hint_gpow m).symm
      _ ≤ ∫ x : ℝ, Real.exp (lam * x ^ 2) ∂(gaussianReal 0 1) :=
          integral_mono (integrable_finsetSum _ fun m _ => hint_gpow m) hint_gauss_exp
            (fun x => Real.sum_le_exp_of_nonneg (by positivity) N)
      _ = (Real.sqrt (1 - 2 * lam))⁻¹ := gaussianReal_exp_sq_integral hlam
  exact le_of_tendsto hS_tendsto (Filter.Eventually.of_forall hS_le)

/-- **Lemma 3.1(2b):** For `q ≥ 1`, `v ∈ S^{q-1}`, and `t > 0`,
    `Pr(q (v · d)² ≥ t) ≤ √5 exp(-2 t / 5)`. -/
lemma spherical_coord_sq_tail {q : ℕ} (hq : 0 < q) {v : Fin q → ℝ} (hv : v ∈ unitSphere q)
    {t : ℝ} (_ht : 0 < t) :
    sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2} ≤
      ENNReal.ofReal (Real.sqrt 5 * Real.exp (-2 * t / 5)) := by
  have hmgf := spherical_mgf_le hq hv (lam := 2 / 5) (by norm_num) (by norm_num)
  have hsqrt5 : (Real.sqrt (1 - 2 * (2 / 5 : ℝ)))⁻¹ = Real.sqrt 5 := by
    rw [show (1 - 2 * (2 / 5 : ℝ)) = 5⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  rw [hsqrt5] at hmgf
  have hint : Integrable (fun d : Fin q → ℝ => Real.exp ((2 / 5 : ℝ) * (q : ℝ) * (v ⬝ᵥ d) ^ 2))
      (sphereMeasure q) := by
    refine (integrable_const (Real.exp ((2 / 5 : ℝ) * (q : ℝ)))).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul ((Continuous.dotProduct continuous_const continuous_id).pow 2))).aestronglyMeasurable ?_
    filter_upwards [sphereMeasure_ae_mem_unitSphere hq] with d hd
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hcs := abs_dotProduct_le_euclidNorm_mul v d
    rw [hv, hd, mul_one] at hcs
    have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := sphereMeasure q)
    (f := fun d : Fin q → ℝ => Real.exp ((2 / 5 : ℝ) * (q : ℝ) * (v ⬝ᵥ d) ^ 2))
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) hint (Real.exp ((2 / 5 : ℝ) * t))
  have hsub : {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2} ⊆
      {d : Fin q → ℝ | Real.exp ((2 / 5 : ℝ) * t) ≤
        Real.exp ((2 / 5 : ℝ) * (q : ℝ) * (v ⬝ᵥ d) ^ 2)} := by
    intro d hd
    have hd' : t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2 := hd
    exact Real.exp_le_exp.mpr (by linarith)
  have hle : Real.exp ((2 / 5 : ℝ) * t) *
      (sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2}).toReal ≤ Real.sqrt 5 :=
    calc Real.exp ((2 / 5 : ℝ) * t) *
            (sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2}).toReal
        ≤ Real.exp ((2 / 5 : ℝ) * t) *
            (sphereMeasure q {d : Fin q → ℝ | Real.exp ((2 / 5 : ℝ) * t) ≤
              Real.exp ((2 / 5 : ℝ) * (q : ℝ) * (v ⬝ᵥ d) ^ 2)}).toReal :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (Real.exp_nonneg _)
      _ ≤ ∫ d, Real.exp ((2 / 5 : ℝ) * (q : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure q) := hmarkov
      _ ≤ Real.sqrt 5 := hmgf
  have htoReal : (sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2}).toReal ≤
      Real.sqrt 5 * Real.exp (-2 * t / 5) := by
    have hpos := Real.exp_pos ((2 / 5 : ℝ) * t)
    rw [← mul_le_mul_iff_right₀ hpos]
    calc Real.exp ((2 / 5 : ℝ) * t) *
            (sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2}).toReal
        ≤ Real.sqrt 5 := hle
      _ = Real.exp ((2 / 5 : ℝ) * t) * (Real.sqrt 5 * Real.exp (-2 * t / 5)) := by
          rw [mul_left_comm, ← Real.exp_add, show (2 / 5 : ℝ) * t + -2 * t / 5 = 0 by ring,
            Real.exp_zero, mul_one]
  calc sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2}
      = ENNReal.ofReal (sphereMeasure q {d : Fin q → ℝ | t ≤ (q : ℝ) * (v ⬝ᵥ d) ^ 2}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.sqrt 5 * Real.exp (-2 * t / 5)) := ENNReal.ofReal_le_ofReal htoReal

/-! ## 3. Traceless Quadratic-Form Moments (Lemma 3.1(3)) and `sphereScoreVar` -/

lemma sphereMeasure_integrable_quadForm {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) :
    Integrable (fun d : Fin q → ℝ => d ⬝ᵥ M.mulVec d) (sphereMeasure q) := by
  have hcont : Continuous (fun d : Fin q → ℝ => d ⬝ᵥ M.mulVec d) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  refine (integrable_const (opNorm M)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [sphereMeasure_ae_mem_unitSphere hq] with d hd
  rw [Real.norm_eq_abs]
  have h := abs_quadForm_le_opNorm M d
  rwa [mem_unitSphere_iff.mp hd, mul_one] at h

lemma sphereMeasure_integrable_quadForm_mul {q : ℕ} (hq : 0 < q)
    (M N : Matrix (Fin q) (Fin q) ℝ) :
    Integrable (fun d : Fin q → ℝ => (d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d)) (sphereMeasure q) := by
  have hcont : Continuous (fun d : Fin q → ℝ => (d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d)) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  refine (integrable_const (opNorm M * opNorm N)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [sphereMeasure_ae_mem_unitSphere hq] with d hd
  rw [Real.norm_eq_abs, abs_mul]
  have hM := abs_quadForm_le_opNorm M d
  have hN := abs_quadForm_le_opNorm N d
  rw [mem_unitSphere_iff.mp hd, mul_one] at hM hN
  exact mul_le_mul hM hN (abs_nonneg _) (opNorm_nonneg M)

private lemma traceless_single_moments {q : ℕ} (hq : 2 ≤ q)
    {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.IsHermitian) (hMtr : M.trace = 0) :
    (∫ d : Fin q → ℝ, d ⬝ᵥ M.mulVec d ∂(sphereMeasure q)) = 0 ∧
    (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) ^ 2 ∂(sphereMeasure q)) =
      2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq M ∧
    (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) ^ 4 ∂(sphereMeasure q)) ≤
      60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) * (frobNormSq M) ^ 2 := by
  have hq0 : 0 < q := by omega
  by_cases hM0 : M = 0
  · subst hM0; simp [frobNormSq, frobInner]
  · have hsym : symPart M = M := by
      ext a b
      have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM
      simp only [symPart, hMt, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    have htf : traceFreePart M = M := by
      simp [traceFreePart, hsym, hMtr]
    have hNS : NonScalarSym M := by
      rintro ⟨c, hc⟩
      rw [hsym] at hc
      have htr : (c • (1 : Matrix (Fin q) (Fin q) ℝ)).trace = 0 := hc ▸ hMtr
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hqne
      rw [hc0, zero_smul] at hc
      exact hM0 hc
    have hσ_pos : 0 < sigmaG M := sigmaG_pos hq0 hNS
    have hσ_sq : (sigmaG M) ^ 2 = 2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq M := by
      unfold sigmaG
      rw [htf, Real.sq_sqrt (by have := frobNormSq_nonneg M; positivity)]
    have hMeq : ∀ d : Fin q → ℝ, d ⬝ᵥ M.mulVec d =
        sigmaG M * frobInner (normG M) (rankOneMat d) := by
      intro d
      rw [frobInner_rankOneMat, normG, htf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hσ_pos), one_mul]
    obtain ⟨hm1, hm2, hm4⟩ := normG_quadForm_moments hq hNS
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hMeq, integral_const_mul, hm1, mul_zero]
    · simp_rw [hMeq, mul_pow, integral_const_mul, hm2, mul_one, hσ_sq]
    · simp_rw [hMeq, mul_pow, integral_const_mul]
      have hσ4 : (sigmaG M) ^ 4 * 15 =
          60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) * (frobNormSq M) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hσ_sq, mul_pow, div_pow, mul_pow]; ring
      rw [← hσ4]
      exact mul_le_mul_of_nonneg_left (le_of_lt hm4) (pow_nonneg (le_of_lt hσ_pos) 4)

/-- **Lemma 3.1(3)** gives exact first, second and polarized mixed moments and a fourth-moment
    upper bound for symmetric traceless quadratic forms on `S^{q-1}` (`q ≥ 2`). -/
theorem spherical_traceless_quad_moments {q : ℕ} (hq : 2 ≤ q)
    {M N : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (hMtr : M.trace = 0)
    (hN : N.IsHermitian) (hNtr : N.trace = 0) :
    (∫ d : Fin q → ℝ, d ⬝ᵥ M.mulVec d ∂(sphereMeasure q)) = 0 ∧
    (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) ^ 2 ∂(sphereMeasure q)) =
      2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq M ∧
    (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) ^ 4 ∂(sphereMeasure q)) ≤
      60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) * (frobNormSq M) ^ 2 ∧
    (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d) ∂(sphereMeasure q)) =
      2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobInner M N := by
  have hq0 : 0 < q := by omega
  obtain ⟨hM1, hM2, hM4⟩ := traceless_single_moments hq hM hMtr
  obtain ⟨_, hN2, _⟩ := traceless_single_moments hq hN hNtr
  have hMN_herm : (M + N).IsHermitian := hM.add hN
  have hMN_tr : (M + N).trace = 0 := by rw [Matrix.trace_add, hMtr, hNtr, add_zero]
  obtain ⟨_, hMN2, _⟩ := traceless_single_moments hq hMN_herm hMN_tr
  have hpol_int :
      (∫ d : Fin q → ℝ, (d ⬝ᵥ (M + N).mulVec d) ^ 2 ∂(sphereMeasure q)) =
      (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) ^ 2 ∂(sphereMeasure q)) +
      2 * (∫ d : Fin q → ℝ, (d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d) ∂(sphereMeasure q)) +
      (∫ d : Fin q → ℝ, (d ⬝ᵥ N.mulVec d) ^ 2 ∂(sphereMeasure q)) := by
    have hexp : ∀ d : Fin q → ℝ, (d ⬝ᵥ (M + N).mulVec d) ^ 2 =
        (d ⬝ᵥ M.mulVec d) ^ 2 + 2 * ((d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d)) +
        (d ⬝ᵥ N.mulVec d) ^ 2 := fun d => by
      rw [Matrix.add_mulVec, dotProduct_add]; ring
    simp_rw [hexp]
    have iMM : Integrable (fun d : Fin q → ℝ => (d ⬝ᵥ M.mulVec d) ^ 2) (sphereMeasure q) := by
      simpa [sq] using sphereMeasure_integrable_quadForm_mul hq0 M M
    have iNN : Integrable (fun d : Fin q → ℝ => (d ⬝ᵥ N.mulVec d) ^ 2) (sphereMeasure q) := by
      simpa [sq] using sphereMeasure_integrable_quadForm_mul hq0 N N
    have iMN : Integrable (fun d : Fin q → ℝ =>
        2 * ((d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d))) (sphereMeasure q) :=
      (sphereMeasure_integrable_quadForm_mul hq0 M N).const_mul 2
    have iMMN : Integrable (fun d : Fin q → ℝ => (d ⬝ᵥ M.mulVec d) ^ 2 +
        2 * ((d ⬝ᵥ M.mulVec d) * (d ⬝ᵥ N.mulVec d))) (sphereMeasure q) := iMM.add iMN
    rw [integral_add iMMN iNN, integral_add iMM iMN, integral_const_mul]
  have hpol_frob : frobNormSq (M + N) = frobNormSq M + 2 * frobInner M N + frobNormSq N := by
    unfold frobNormSq
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm N M]
    ring
  rw [hM2, hN2] at hpol_int
  rw [hMN2, hpol_frob] at hpol_int
  exact ⟨hM1, hM2, hM4, by linarith⟩

/-- Exact spherical score variance identity (needed directly by C11):
    for `p ≥ 2` and any `G : Matrix (Fin p) (Fin p) ℝ`, `sphereScoreVar G = (sigmaG G) ^ 2`. -/
theorem sphereScoreVar_eq_sigmaG_sq {p : ℕ} (hp : 2 ≤ p) (G : Matrix (Fin p) (Fin p) ℝ) :
    sphereScoreVar G = (sigmaG G) ^ 2 := by
  have hp0 : 0 < p := by omega
  let Gtf := traceFreePart G
  have hGtf_herm : Gtf.IsHermitian := traceFreePart_isHermitian G
  have hGtf_tr : Gtf.trace = 0 := traceFreePart_trace hp0 G
  obtain ⟨h1, h2, _⟩ := traceless_single_moments hp hGtf_herm hGtf_tr
  have hdecomp : ∀ᵐ d : Fin p → ℝ ∂(sphereMeasure p),
      d ⬝ᵥ G.mulVec d = d ⬝ᵥ Gtf.mulVec d + G.trace / (p : ℝ) := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
    have hsym : d ⬝ᵥ G.mulVec d = d ⬝ᵥ (symPart G).mulVec d := by
      rw [← frobInner_rankOneMat, ← frobInner_rankOneMat,
        frobInner_symPart_left G _ (rankOneMat_isHermitian d)]
    rw [hsym]
    simp only [Gtf, traceFreePart, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← euclidNormSq_eq_dotProduct,
      mem_unitSphere_iff.mp hd, mul_one, sub_add_cancel]
  have hmean : (∫ d : Fin p → ℝ, d ⬝ᵥ G.mulVec d ∂(sphereMeasure p)) = G.trace / (p : ℝ) := by
    rw [integral_congr_ae hdecomp,
      integral_add (sphereMeasure_integrable_quadForm hp0 Gtf) (integrable_const _),
      h1, zero_add, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
  have hmemLp : MemLp (fun d : Fin p → ℝ => d ⬝ᵥ G.mulVec d) 2 (sphereMeasure p) := by
    have hcont : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ G.mulVec d) := by
      unfold dotProduct Matrix.mulVec; fun_prop
    refine memLp_of_bounded (a := -opNorm G) (b := opNorm G) ?_ hcont.aestronglyMeasurable 2
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
    have h := abs_quadForm_le_opNorm G d
    rw [mem_unitSphere_iff.mp hd, mul_one] at h
    exact abs_le.mp h
  rw [sphereScoreVar, variance_eq_integral hmemLp.aemeasurable]
  have hsub : (fun d : Fin p → ℝ => (d ⬝ᵥ G.mulVec d -
        ∫ y : Fin p → ℝ, y ⬝ᵥ G.mulVec y ∂(sphereMeasure p)) ^ 2) =ᵐ[sphereMeasure p]
      fun d : Fin p → ℝ => (d ⬝ᵥ Gtf.mulVec d) ^ 2 := by
    filter_upwards [hdecomp] with d hd
    rw [hmean, hd, add_sub_cancel_right]
  rw [integral_congr_ae hsub, h2]
  unfold sigmaG
  rw [Real.sq_sqrt (by have := frobNormSq_nonneg (traceFreePart G); positivity)]

/-! ## 4. Orthonormal Extension, Subspace Projection Pushforward, and Lemma 3.1(4) -/

/-- Any `p × q` matrix `Q` with orthonormal columns (`Qᵀ * Q = 1`, `q ≤ p`) extends to an
    orthogonal `p × p` matrix `O` (`Oᵀ * O = 1`) whose first `q` columns coincide with `Q`. -/
lemma exists_orth_extend {p q : ℕ} (hqp : q ≤ p) {Q : Matrix (Fin p) (Fin q) ℝ}
    (hQ : Qᵀ * Q = 1) :
    ∃ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 ∧
      ∀ (r : Fin p) (j : Fin q), O r ⟨(j : ℕ), lt_of_lt_of_le j.isLt hqp⟩ = Q r j := by
  let cols : Fin q → EuclideanSpace ℝ (Fin p) := fun j => WithLp.toLp 2 (fun r => Q r j)
  have hcols_orth : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij := congrFun (congrFun hQ i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [cols, dotProduct, mul_comm] using hij
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (Set.range cols)
  have hK_dim : Module.finrank ℝ K = q := by
    rw [finrank_span_eq_card hcols_orth.linearIndependent, Fintype.card_fin]
  have hKperp_dim : Module.finrank ℝ (Kᗮ) = p - q := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, hK_dim] at hadd; omega
  let bperp := (stdOrthonormalBasis ℝ (Kᗮ)).reindex (finCongr hKperp_dim)
  let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun r c =>
    if hc : (c : ℕ) < q then Q r ⟨(c : ℕ), hc⟩
    else (bperp ⟨(c : ℕ) - q, by omega⟩ : EuclideanSpace ℝ (Fin p)) r
  have hO_orth : Oᵀ * O = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < q <;> by_cases hj : (j : ℕ) < q
    · simp only [hi, hj, ↓reduceDIte]
      have hij := congrFun (congrFun hQ ⟨(i : ℕ), hi⟩) ⟨(j : ℕ), hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
      have hiff : (⟨(i : ℕ), hi⟩ : Fin q) = ⟨(j : ℕ), hj⟩ ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by simpa using congrArg (Fin.val : Fin q → ℕ) h)
        · intro h; subst h; rfl
      simpa [hiff] using hij
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      have hmem : cols ⟨(i : ℕ), hi⟩ ∈ K := Submodule.subset_span ⟨⟨(i : ℕ), hi⟩, rfl⟩
      have hperp : (bperp ⟨(j : ℕ) - q, by omega⟩ : EuclideanSpace ℝ (Fin p)) ∈ Kᗮ :=
        (bperp ⟨(j : ℕ) - q, by omega⟩).2
      have h0 := Submodule.inner_right_of_mem_orthogonal hmem hperp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [cols, dotProduct, mul_comm] using h0
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, ↓reduceIte]
      have hmem : cols ⟨(j : ℕ), hj⟩ ∈ K := Submodule.subset_span ⟨⟨(j : ℕ), hj⟩, rfl⟩
      have hperp : (bperp ⟨(i : ℕ) - q, by omega⟩ : EuclideanSpace ℝ (Fin p)) ∈ Kᗮ :=
        (bperp ⟨(i : ℕ) - q, by omega⟩).2
      have h0 := Submodule.inner_left_of_mem_orthogonal hmem hperp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [cols, dotProduct, mul_comm] using h0
    · simp only [hi, hj, ↓reduceDIte]
      have horth := orthonormal_iff_ite.mp bperp.orthonormal
        ⟨(i : ℕ) - q, by omega⟩ ⟨(j : ℕ) - q, by omega⟩
      have hinner : @inner ℝ _ _
          (bperp ⟨(i : ℕ) - q, by omega⟩ : EuclideanSpace ℝ (Fin p))
          (bperp ⟨(j : ℕ) - q, by omega⟩ : EuclideanSpace ℝ (Fin p)) =
          if (⟨(i : ℕ) - q, by omega⟩ : Fin (p - q)) = ⟨(j : ℕ) - q, by omega⟩ then 1 else 0 := by
        simpa using horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
      have hiff : (⟨(i : ℕ) - q, by omega⟩ : Fin (p - q)) = ⟨(j : ℕ) - q, by omega⟩ ↔ i = j := by
        constructor
        · intro heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro heq; subst heq; rfl
      simpa [dotProduct, hiff] using hinner
  refine ⟨O, hO_orth, fun r j => ?_⟩
  simp [O, j.isLt]

/-- Squared norm of an orthonormal projection is bounded by the original squared norm:
    `‖Qᵀ d‖₂² ≤ ‖d‖₂²` whenever `Qᵀ * Q = 1` and `q ≤ p`. -/
lemma euclidNormSq_proj_le {p q : ℕ} (hqp : q ≤ p) {Q : Matrix (Fin p) (Fin q) ℝ}
    (hQ : Qᵀ * Q = 1) (d : Fin p → ℝ) :
    euclidNormSq (Qᵀ.mulVec d) ≤ euclidNormSq d := by
  obtain ⟨O, hO, hOQ⟩ := exists_orth_extend hqp hQ
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hQeq : ∀ j : Fin q, Qᵀ.mulVec d j = Oᵀ.mulVec d ⟨(j : ℕ), lt_of_lt_of_le j.isLt hqp⟩ := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [hOQ r j]
  have hnorm_O : euclidNormSq (Oᵀ.mulVec d) = euclidNormSq d :=
    euclidNormSq_mulVec_orth (by simpa using hO') d
  rw [← hnorm_O]
  unfold euclidNormSq
  simp_rw [hQeq]
  let emb : Fin q ↪ Fin p := ⟨fun j => ⟨(j : ℕ), lt_of_lt_of_le j.isLt hqp⟩,
    fun _ _ h => Fin.ext (by simpa using congrArg (Fin.val : Fin p → ℕ) h)⟩
  calc ∑ j : Fin q, (Oᵀ.mulVec d (emb j)) ^ 2
      = ∑ r ∈ Finset.univ.map emb, (Oᵀ.mulVec d r) ^ 2 := (Finset.sum_map Finset.univ emb (fun r => (Oᵀ.mulVec d r) ^ 2)).symm
    _ ≤ ∑ r : Fin p, (Oᵀ.mulVec d r) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg _

/-- Under `g ~ 𝒩(0, I_p)`, an orthonormal projection `Qᵀ g` (`Qᵀ * Q = 1`, `q ≤ p`) has law
    `𝒩(0, I_q)`. -/
lemma stdGauss_proj_law {p q : ℕ} (hqp : q ≤ p) {Q : Matrix (Fin p) (Fin q) ℝ}
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun g : Fin p → ℝ => Qᵀ.mulVec g) (stdGauss p) (stdGauss q) := by
  obtain ⟨O, hO, hOQ⟩ := exists_orth_extend hqp hQ
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hmpO : MeasurePreserving (fun g : Fin p → ℝ => Oᵀ.mulVec g) (stdGauss p) (stdGauss p) :=
    stdGauss_measurePreserving_orth (by simpa using hO')
  let proj : (Fin p → ℝ) → (Fin q → ℝ) := fun x j => x ⟨(j : ℕ), lt_of_lt_of_le j.isLt hqp⟩
  have hmpProj : MeasurePreserving proj (stdGauss p) (stdGauss q) := by
    have hmeas : Measurable proj := measurable_pi_iff.mpr fun j => measurable_pi_apply _
    refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    let t : Fin p → Set ℝ := fun r =>
      if hr : (r : ℕ) < q then s ⟨(r : ℕ), hr⟩ else Set.univ
    have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj, t]
      constructor
      · intro hx r
        split_ifs with hr
        · exact hx ⟨(r : ℕ), hr⟩
        · trivial
      · intro hx j
        have h := hx ⟨(j : ℕ), lt_of_lt_of_le j.isLt hqp⟩
        simpa [j.isLt] using h
    rw [hpre, stdGauss, Measure.pi_pi]
    let emb : Fin q ↪ Fin p := ⟨fun j => ⟨(j : ℕ), lt_of_lt_of_le j.isLt hqp⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg (Fin.val : Fin p → ℕ) h)⟩
    have hprod_split : (∏ r : Fin p, gaussianReal 0 1 (t r)) =
        ∏ r ∈ Finset.univ.map emb, gaussianReal 0 1 (t r) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_
      have hge : ¬ (r : ℕ) < q := by
        intro hlt
        exact hr (Finset.mem_map.mpr ⟨⟨(r : ℕ), hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [t, hge, measure_univ]
    rw [hprod_split, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hlt : ((emb j : Fin p) : ℕ) < q := j.isLt
    have hts : t (emb j) = s j := dite_eq_left hlt
    rw [hts]
  have hcomp_eq : (fun g : Fin p → ℝ => Qᵀ.mulVec g) = proj ∘ (fun g : Fin p → ℝ => Oᵀ.mulVec g) := by
    funext g j
    simp only [Function.comp_apply, proj, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [hOQ r j]
  rw [hcomp_eq]
  exact hmpProj.comp hmpO

/-- Pushforward of `sphereMeasure p` under `d ↦ unitNormalize (Qᵀ d)` is `sphereMeasure q`
    whenever `Qᵀ * Q = 1` and `1 ≤ q ≤ p`. -/
lemma sphereMeasure_proj_unitNormalize_mp {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun d : Fin p → ℝ => unitNormalize (Qᵀ.mulVec d))
      (sphereMeasure p) (sphereMeasure q) := by
  have hp0 : 0 < p := by omega
  have hQt_meas : Measurable (fun d : Fin p → ℝ => Qᵀ.mulVec d) := by
    have hc : Continuous (fun d : Fin p → ℝ => Qᵀ.mulVec d) :=
      continuous_const.matrix_mulVec continuous_id
    exact hc.measurable
  have hmeas : Measurable (fun d : Fin p → ℝ => unitNormalize (Qᵀ.mulVec d)) :=
    (unitNormalize_measurable q).comp hQt_meas
  refine ⟨hmeas, ?_⟩
  unfold sphereMeasure
  rw [Measure.map_map hmeas (unitNormalize_measurable p)]
  have hae : (fun g : Fin p → ℝ => unitNormalize (Qᵀ.mulVec (unitNormalize g))) =ᵐ[stdGauss p]
      (fun g : Fin p → ℝ => unitNormalize (Qᵀ.mulVec g)) := by
    filter_upwards [stdGauss_ae_ne_zero hp0] with g hg
    rw [unitNormalize_of_ne_zero hg, Matrix.mulVec_smul,
      unitNormalize_smul_pos (inv_pos.mpr (euclidNorm_pos_of_ne_zero hg))]
  change Measure.map (fun g : Fin p → ℝ => unitNormalize (Qᵀ.mulVec (unitNormalize g))) (stdGauss p) =
    Measure.map unitNormalize (stdGauss q)
  rw [Measure.map_congr hae]
  change Measure.map (unitNormalize ∘ fun g : Fin p → ℝ => Qᵀ.mulVec g) (stdGauss p) = _
  rw [← Measure.map_map (unitNormalize_measurable q) hQt_meas, (stdGauss_proj_law hqp hQ).map_eq]

/-- Exact pushforward equality:
    `(sphereMeasure p).map (fun d => unitNormalize (Qᵀ.mulVec d)) = sphereMeasure q`. -/
theorem sphereMeasure_proj_unitNormalize_eq {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) :
    (sphereMeasure p).map (fun d : Fin p → ℝ => unitNormalize (Qᵀ.mulVec d)) =
      sphereMeasure q :=
  (sphereMeasure_proj_unitNormalize_mp hq hqp hQ).map_eq

/-- Almost surely under `sphereMeasure p`, the orthonormal projection `Qᵀ d` is nonzero. -/
lemma sphereMeasure_ae_proj_ne_zero {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) :
    ∀ᵐ d : Fin p → ℝ ∂(sphereMeasure p), Qᵀ.mulVec d ≠ 0 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hQt_meas : Measurable (fun g : Fin p → ℝ => Qᵀ.mulVec g) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hae_g : ∀ᵐ g : Fin p → ℝ ∂(stdGauss p), Qᵀ.mulVec g ≠ 0 :=
    (stdGauss_proj_law hqp hQ).quasiMeasurePreserving.ae (stdGauss_ae_ne_zero hq0)
  have hae_norm : ∀ᵐ g : Fin p → ℝ ∂(stdGauss p), Qᵀ.mulVec (unitNormalize g) ≠ 0 := by
    filter_upwards [stdGauss_ae_ne_zero hp0, hae_g] with g hg hQg
    rw [unitNormalize_of_ne_zero hg, Matrix.mulVec_smul]
    exact smul_ne_zero (ne_of_gt (inv_pos.mpr (euclidNorm_pos_of_ne_zero hg))) hQg
  have hset : MeasurableSet {d : Fin p → ℝ | Qᵀ.mulVec d = 0} :=
    hQt_meas (measurableSet_singleton 0)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change sphereMeasure p {d : Fin p → ℝ | Qᵀ.mulVec d = 0} = 0
  unfold sphereMeasure
  rw [Measure.map_apply (unitNormalize_measurable p) hset]
  have h := ae_iff.mp hae_norm
  simp only [ne_eq, not_not] at h
  exact h

/-- **Lemma 3.1(4a) (Subspace projection fourth moment):**
    For `1 ≤ m < p` and `Q : Matrix (Fin p) (Fin m) ℝ` with `Qᵀ * Q = 1`,
    `𝔼[‖Qᵀ d‖₂⁴] = m(m + 2) / (p(p + 2)) ≤ 3 m² / p²`. -/
theorem spherical_proj_fourth_moment {p m : ℕ} (hm : 1 ≤ m) (hmp : m < p)
    {Q : Matrix (Fin p) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    (∫ d : Fin p → ℝ, (euclidNormSq (Qᵀ.mulVec d)) ^ 2 ∂(sphereMeasure p)) =
      (m : ℝ) * ((m : ℝ) + 2) / ((p : ℝ) * ((p : ℝ) + 2)) ∧
    (∫ d : Fin p → ℝ, (euclidNormSq (Qᵀ.mulVec d)) ^ 2 ∂(sphereMeasure p)) ≤
      3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp0 : 0 < p := by omega
  have hmp_le : m ≤ p := le_of_lt hmp
  let f : (Fin p → ℝ) → ℝ := fun d => (min 1 (euclidNormSq (Qᵀ.mulVec d))) ^ 2
  have hQt_cont : Continuous (fun d : Fin p → ℝ => Qᵀ.mulVec d) :=
    continuous_const.matrix_mulVec continuous_id
  have hf_meas : Measurable f :=
    (measurable_const.min ((euclidNormSq_continuous m).comp hQt_cont).measurable).pow_const 2
  have hf_bd : ∀ d : Fin p → ℝ, |f d| ≤ 1 := by
    intro d
    dsimp only [f]
    rw [abs_pow]
    have h0 : 0 ≤ min 1 (euclidNormSq (Qᵀ.mulVec d)) := le_min (by norm_num) (euclidNormSq_nonneg _)
    have h1 : min 1 (euclidNormSq (Qᵀ.mulVec d)) ≤ 1 := min_le_left _ _
    rw [abs_of_nonneg h0]
    exact pow_le_one₀ h0 h1
  have hf_eq : ∀ d ∈ unitSphere p, f d = (euclidNormSq (Qᵀ.mulVec d)) ^ 2 := by
    intro d hd
    have hle : euclidNormSq (Qᵀ.mulVec d) ≤ 1 :=
      (euclidNormSq_proj_le hmp_le hQ d).trans_eq (mem_unitSphere_iff.mp hd)
    simp [f, min_eq_right hle]
  have hfac := stdGauss_radial_angular_mul_integral (p := p) 2 hf_meas
    (by norm_num : (0 : ℝ) ≤ 1) hf_bd
  have hrhs_eq : (∫ d : Fin p → ℝ, f d ∂(sphereMeasure p)) =
      ∫ d : Fin p → ℝ, (euclidNormSq (Qᵀ.mulVec d)) ^ 2 ∂(sphereMeasure p) := by
    refine integral_congr_ae ?_
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
    exact hf_eq d hd
  have hlhs_eq : (∫ g : Fin p → ℝ, (euclidNormSq g) ^ 2 * f (unitNormalize g) ∂(stdGauss p)) =
      ∫ g : Fin p → ℝ, (euclidNormSq (Qᵀ.mulVec g)) ^ 2 ∂(stdGauss p) := by
    refine integral_congr_ae ?_
    filter_upwards [stdGauss_ae_ne_zero hp0] with g hg
    rw [hf_eq _ (unitNormalize_mem_unitSphere hp0 g), unitNormalize_of_ne_zero hg,
      Matrix.mulVec_smul, euclidNormSq_smul, inv_pow, euclidNorm_sq, mul_pow, inv_pow]
    have hpos : euclidNormSq g ≠ 0 := mt euclidNormSq_eq_zero.mp hg
    field_simp [hpos]
  have hgauss_m : (∫ g : Fin p → ℝ, (euclidNormSq (Qᵀ.mulVec g)) ^ 2 ∂(stdGauss p)) =
      (m : ℝ) * ((m : ℝ) + 2) := by
    have hproj := stdGauss_proj_law hmp_le hQ
    have hmap := integral_map (μ := stdGauss p) (f := fun y : Fin m → ℝ => (euclidNormSq y) ^ 2)
      hproj.measurable.aemeasurable ((euclidNormSq_continuous m).pow 2).aestronglyMeasurable
    rw [hproj.map_eq, stdGauss_euclidNormSq_pow_integral m 2] at hmap
    rw [← hmap]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, mul_zero, add_zero,
      Nat.cast_one, mul_one, one_mul]
  rw [hlhs_eq, hrhs_eq, hgauss_m] at hfac
  have hprod_p : (∏ r ∈ Finset.range 2, ((p : ℝ) + 2 * (r : ℝ))) = (p : ℝ) * ((p : ℝ) + 2) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, mul_zero, add_zero,
      Nat.cast_one, mul_one, one_mul]
  rw [hprod_p] at hfac
  have hp_pos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) + 2) := by positivity
  have heq : (∫ d : Fin p → ℝ, (euclidNormSq (Qᵀ.mulVec d)) ^ 2 ∂(sphereMeasure p)) =
      (m : ℝ) * ((m : ℝ) + 2) / ((p : ℝ) * ((p : ℝ) + 2)) :=
    eq_div_of_mul_eq (ne_of_gt hp_pos) (by linarith)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  rw [div_le_div_iff₀ hp_pos (by positivity)]
  have hkey : 0 ≤ (m : ℝ) * (p : ℝ) * (((m : ℝ) - 1) * (p : ℝ) + 3 * (m : ℝ)) :=
    mul_nonneg (mul_nonneg (by linarith) hpR.le)
      (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith) hpR.le])
  nlinarith [hkey]

/-- **Lemma 3.1(4b) (Subspace projection tail):**
    For `1 ≤ m < p`, `Q : Matrix (Fin p) (Fin m) ℝ` with `Qᵀ * Q = 1`, and `t > 0`,
    `Pr(‖Qᵀ d‖₂² ≥ 4(m + 2t)/p) ≤ exp(-t) + exp(-p / 16)`. -/
theorem spherical_proj_tail {p m : ℕ} (hm : 1 ≤ m) (hmp : m < p)
    {Q : Matrix (Fin p) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) {t : ℝ} (_ht : 0 < t) :
    sphereMeasure p {d : Fin p → ℝ | 4 * ((m : ℝ) + 2 * t) / (p : ℝ) ≤ euclidNormSq (Qᵀ.mulVec d)} ≤
      ENNReal.ofReal (Real.exp (-t) + Real.exp (-(p : ℝ) / 16)) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hmp_le : m ≤ p := le_of_lt hmp
  have hQt_cont : Continuous (fun d : Fin p → ℝ => Qᵀ.mulVec d) :=
    continuous_const.matrix_mulVec continuous_id
  have hmeas_d : MeasurableSet
      {d : Fin p → ℝ | 4 * ((m : ℝ) + 2 * t) / (p : ℝ) ≤ euclidNormSq (Qᵀ.mulVec d)} :=
    ((euclidNormSq_continuous m).comp hQt_cont).measurable measurableSet_Ici
  unfold sphereMeasure
  rw [Measure.map_apply (unitNormalize_measurable p) hmeas_d]
  have hsub : unitNormalize ⁻¹'
        {d : Fin p → ℝ | 4 * ((m : ℝ) + 2 * t) / (p : ℝ) ≤ euclidNormSq (Qᵀ.mulVec d)} ⊆
      {g : Fin p → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq (Qᵀ.mulVec g)} ∪
      {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2} := by
    intro g hg
    by_cases hlow : euclidNormSq g ≤ (p : ℝ) / 2
    · exact Or.inr hlow
    · left
      push Not at hlow
      have hpos : 0 < euclidNormSq g := by linarith
      have hgne : g ≠ 0 := by
        intro h0; subst h0; simp [euclidNormSq] at hpos
      have hg' : 4 * ((m : ℝ) + 2 * t) / (p : ℝ) ≤ euclidNormSq (Qᵀ.mulVec (unitNormalize g)) := hg
      rw [unitNormalize_of_ne_zero hgne, Matrix.mulVec_smul, euclidNormSq_smul, inv_pow,
        euclidNorm_sq] at hg'
      have hmul : (4 * ((m : ℝ) + 2 * t) / (p : ℝ)) * euclidNormSq g ≤
          euclidNormSq (Qᵀ.mulVec g) := by
        calc (4 * ((m : ℝ) + 2 * t) / (p : ℝ)) * euclidNormSq g
            ≤ ((euclidNormSq g)⁻¹ * euclidNormSq (Qᵀ.mulVec g)) * euclidNormSq g :=
              mul_le_mul_of_nonneg_right hg' (le_of_lt hpos)
          _ = euclidNormSq (Qᵀ.mulVec g) := by field_simp [ne_of_gt hpos]
      have hnum : 2 * (m : ℝ) + 4 * t ≤ (4 * ((m : ℝ) + 2 * t) / (p : ℝ)) * euclidNormSq g := by
        have h1 : 4 * ((m : ℝ) + 2 * t) / (p : ℝ) * ((p : ℝ) / 2) = 2 * (m : ℝ) + 4 * t := by
          field_simp [ne_of_gt hpR]; ring
        have hnn : 0 ≤ 4 * ((m : ℝ) + 2 * t) / (p : ℝ) := by positivity
        nlinarith
      exact hnum.trans hmul
  -- Upper tail for `‖Qᵀ g‖₂² ~ χ_m²` via Markov on `exp(‖y‖₂² / 4)`
  have hchi_up : stdGauss p {g : Fin p → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq (Qᵀ.mulVec g)} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
    have hproj := stdGauss_proj_law hmp_le hQ
    have hmeas_y : MeasurableSet {y : Fin m → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq y} :=
      (euclidNormSq_continuous m).measurable measurableSet_Ici
    have hpre : (fun g : Fin p → ℝ => Qᵀ.mulVec g) ⁻¹'
        {y : Fin m → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq y} =
        {g : Fin p → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq (Qᵀ.mulVec g)} := rfl
    rw [← hpre, ← Measure.map_apply hproj.measurable hmeas_y, hproj.map_eq]
    have hmgf := stdGauss_exp_diag_sq_lintegral (p := m) (a := fun _ => (1 / 4 : ℝ))
      (fun _ => by norm_num)
    have harg : ∀ y : Fin m → ℝ, (∑ r : Fin m, (1 / 4 : ℝ) * (y r) ^ 2) =
        (1 / 4 : ℝ) * euclidNormSq y := fun y => by
      rw [euclidNormSq, Finset.mul_sum]
    simp_rw [harg] at hmgf
    have hval : (∏ _r : Fin m, (Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹) = (Real.sqrt 2) ^ m := by
      have h1 : (Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹ = Real.sqrt 2 := by
        rw [show (1 - 2 * (1 / 4 : ℝ)) = 2⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    rw [hval] at hmgf
    have hf_meas : Measurable (fun y : Fin m → ℝ =>
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * euclidNormSq y))) :=
      (Real.continuous_exp.comp (continuous_const.mul (euclidNormSq_continuous m))).measurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss m) hf_meas.aemeasurable
      (ENNReal.ofReal (Real.exp ((m : ℝ) / 2 + t)))
    have hsub_y : {y : Fin m → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq y} ⊆
        {y : Fin m → ℝ | ENNReal.ofReal (Real.exp ((m : ℝ) / 2 + t)) ≤
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * euclidNormSq y))} := by
      intro y hy
      have hy' : 2 * (m : ℝ) + 4 * t ≤ euclidNormSq y := hy
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    have hmul := (mul_le_mul_right (measure_mono hsub_y) _).trans (hmarkov.trans_eq hmgf)
    have hbase : Real.exp (-(1 / 2 : ℝ)) * Real.sqrt 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have hsq : Real.sqrt 2 ≤ Real.exp (1 / 2 : ℝ) := by
        have heq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        rw [← Real.sqrt_sq (Real.exp_nonneg (1 / 2 : ℝ)), heq]
        exact Real.sqrt_le_sqrt h2e
      calc Real.exp (-(1 / 2 : ℝ)) * Real.sqrt 2
          ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpow : Real.exp (-((m : ℝ) / 2 + t)) * (Real.sqrt 2) ^ m ≤ Real.exp (-t) := by
      have hrew : Real.exp (-((m : ℝ) / 2 + t)) = Real.exp (-t) * (Real.exp (-(1 / 2 : ℝ))) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hrew, mul_assoc, ← mul_pow]
      exact mul_le_of_le_one_right (Real.exp_nonneg _)
        (pow_le_one₀ (by positivity) hbase)
    calc stdGauss m {y : Fin m → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq y}
        = ENNReal.ofReal (Real.exp (-((m : ℝ) / 2 + t))) *
            (ENNReal.ofReal (Real.exp ((m : ℝ) / 2 + t)) *
              stdGauss m {y : Fin m → ℝ | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq y}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 2 + t))) * ENNReal.ofReal ((Real.sqrt 2) ^ m) :=
          mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp (-((m : ℝ) / 2 + t)) * (Real.sqrt 2) ^ m) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-t)) := ENNReal.ofReal_le_ofReal hpow
  -- Combine with `chiSq_lower_tail` (`-0.09 p ≤ -p / 16`)
  have hlow : stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2} ≤
      ENNReal.ofReal (Real.exp (-(p : ℝ) / 16)) := by
    refine (chiSq_lower_tail p).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    linarith
  calc stdGauss p (unitNormalize ⁻¹'
          {d : Fin p → ℝ | 4 * ((m : ℝ) + 2 * t) / (p : ℝ) ≤ euclidNormSq (Qᵀ.mulVec d)})
      ≤ stdGauss p ({g | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq (Qᵀ.mulVec g)} ∪
          {g | euclidNormSq g ≤ (p : ℝ) / 2}) := measure_mono hsub
    _ ≤ stdGauss p {g | 2 * (m : ℝ) + 4 * t ≤ euclidNormSq (Qᵀ.mulVec g)} +
        stdGauss p {g | euclidNormSq g ≤ (p : ℝ) / 2} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-(p : ℝ) / 16)) :=
        add_le_add hchi_up hlow
    _ = ENNReal.ofReal (Real.exp (-t) + Real.exp (-(p : ℝ) / 16)) :=
        (ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)).symm

end OverICARecoveryThreshold
