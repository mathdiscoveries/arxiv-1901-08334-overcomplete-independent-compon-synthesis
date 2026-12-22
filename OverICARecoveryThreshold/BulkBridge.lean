/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Independence.Integration
public import OverICARecoveryThreshold.MeasurableOrth
public import OverICARecoveryThreshold.WeightedConcentration

/-!
# Shared Probabilistic and Two-Stage Assembly Bridge for Sections 4 and 5

Provides the reusable probabilistic inequalities, projected-sphere moment bounds,
subset-split conditioning reduction, and two-stage dual-certificate assembly used by
both the Gaussian recovery proof (Section 4) and the rank-one recovery proof (Section 5):
1. Generic Cauchy–Schwarz and Hölder `(4, 4, 2)` integral inequalities on any measure `μ`.
2. Conditioned-vs-unconditioned expectation shift bounds on `condSphereMeasure p F`.
3. Projected unit-vector moments (`projUnit Q d`) and Pythagorean quadratic identity.
4. Empirical-mean Chebyshev inequality under i.i.d. product measures `Measure.pi`,
   and binomial Markov tail bound for `|{i : D i ∈ A}|`.
5. General subset-split union conditioning reduction `atomsMeasure_bad_of_split_slice`.
6. Two-stage slack & PosDef assembly `twoStageSlack_from_Rbulk` (and `σ_G`-rescaled form).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Generic Cauchy–Schwarz and Hölder `(4, 4, 2)` -/

/-- Generic Bochner Cauchy–Schwarz:
    `|∫ f g dμ| ≤ √(∫ f² dμ) · √(∫ g² dμ)`. -/
lemma integral_abs_mul_le_sqrt_mul_sqrt_gen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, g x ^ 2 ∂μ
  let C : ℝ := ∫ x, f x * g x ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    have h12 : Integrable (fun x => t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    rw [hexp, integral_add h12 hg2,
      integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hdisc : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · by_contra hgt
      push Not at hgt
      have hCne : C ≠ 0 := by
        intro hC0; rw [hC0, hA] at hgt; norm_num at hgt
      have h1 := hquad (-(B + 1) / (2 * C))
      rw [hA, mul_zero, zero_add] at h1
      have hsimp : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hCne]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have h1 := hquad (-C / A)
      have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [ne_of_gt hApos]; ring
      rw [hsimp, div_nonneg_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsq : |C| ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    exact hdisc
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Integrability of `f * g` from `L²` integrability of `f` and `g`. -/
lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  have h : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (f x), sq_abs (g x)]

/-- Integrability of `f²` from `L⁴` integrability on a finite measure. -/
lemma integrable_sq_of_pow_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf4 : Integrable (fun x => f x ^ 4) μ) :
    Integrable (fun x => f x ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hf4).mono' (hf.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))]
  have h : 0 ≤ (f x ^ 2 - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- Integrability of `f` from `L²` integrability on a finite measure. -/
lemma integrable_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hf (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have h : 0 ≤ (|f x| - 1) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (f x)]

/-- Hölder `(4, 4, 2)` inequality via two Cauchy–Schwarz steps:
    `∫ |f g h| dμ ≤ (∫ f⁴ dμ)^{1/4} (∫ g⁴ dμ)^{1/4} (∫ h² dμ)^{1/2}`. -/
lemma integral_abs_mul_three_le_holder442 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hf4 : Integrable (fun x => f x ^ 4) μ)
    (hg4 : Integrable (fun x => g x ^ 4) μ)
    (hh2 : Integrable (fun x => h x ^ 2) μ) :
    (∫ x, |f x * g x * h x| ∂μ) ≤
      (∫ x, f x ^ 4 ∂μ) ^ (1 / 4 : ℝ) *
      (∫ x, g x ^ 4 ∂μ) ^ (1 / 4 : ℝ) *
      (∫ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hfg2 : Integrable (fun x => (f x * g x) ^ 2) μ := by
    have heq : (fun x => (f x * g x) ^ 2) = fun x => f x ^ 2 * g x ^ 2 := by funext x; ring
    rw [heq]
    exact integrable_mul_of_sq (hf.pow 2) (hg.pow 2)
      (by convert hf4 using 1; funext x; ring) (by convert hg4 using 1; funext x; ring)
  have hfgh : Integrable (fun x => |f x * g x| * |h x|) μ := by
    refine integrable_mul_of_sq (by simpa [Real.norm_eq_abs] using (hf.mul hg).norm)
      (by simpa [Real.norm_eq_abs] using hh.norm) ?_ ?_
    · convert hfg2 using 1; funext x; exact sq_abs _
    · convert hh2 using 1; funext x; exact sq_abs _
  have h1 := integral_abs_mul_le_sqrt_mul_sqrt_gen (μ := μ)
    (f := fun x => |f x * g x|) (g := fun x => |h x|)
    (by convert hfg2 using 1; funext x; exact sq_abs _)
    (by convert hh2 using 1; funext x; exact sq_abs _) hfgh
  have hrew : (fun x => |f x * g x * h x|) = fun x => |f x * g x| * |h x| := by
    funext x; rw [abs_mul]
  rw [hrew]
  have hnn_int : 0 ≤ ∫ x, |f x * g x| * |h x| ∂μ := integral_nonneg fun x => by positivity
  rw [abs_of_nonneg hnn_int] at h1
  simp_rw [sq_abs] at h1
  have h2 := integral_abs_mul_le_sqrt_mul_sqrt_gen (μ := μ)
    (f := fun x => f x ^ 2) (g := fun x => g x ^ 2)
    (by convert hf4 using 1; funext x; ring)
    (by convert hg4 using 1; funext x; ring)
    (by convert hfg2 using 1; funext x; ring)
  have hfg2_eq : (∫ x, (f x * g x) ^ 2 ∂μ) = ∫ x, f x ^ 2 * g x ^ 2 ∂μ := by
    congr 1; funext x; ring
  have hfg2_nn : 0 ≤ ∫ x, f x ^ 2 * g x ^ 2 ∂μ := integral_nonneg fun x => by positivity
  rw [abs_of_nonneg hfg2_nn] at h2
  have hAf4 : 0 ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  have hAg4 : 0 ≤ ∫ x, g x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  have hAh2 : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun x => by positivity
  have hf4_eq : (∫ x, (f x ^ 2) ^ 2 ∂μ) = ∫ x, f x ^ 4 ∂μ := by congr 1; funext x; ring
  have hg4_eq : (∫ x, (g x ^ 2) ^ 2 ∂μ) = ∫ x, g x ^ 4 ∂μ := by congr 1; funext x; ring
  rw [hf4_eq, hg4_eq] at h2
  have hsqrt_le : Real.sqrt (∫ x, (f x * g x) ^ 2 ∂μ) ≤
      (∫ x, f x ^ 4 ∂μ) ^ (1 / 4 : ℝ) * (∫ x, g x ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
    rw [hfg2_eq]
    calc Real.sqrt (∫ x, f x ^ 2 * g x ^ 2 ∂μ)
        ≤ Real.sqrt (Real.sqrt (∫ x, f x ^ 4 ∂μ) * Real.sqrt (∫ x, g x ^ 4 ∂μ)) :=
          Real.sqrt_le_sqrt h2
      _ = Real.sqrt (Real.sqrt (∫ x, f x ^ 4 ∂μ)) * Real.sqrt (Real.sqrt (∫ x, g x ^ 4 ∂μ)) :=
          Real.sqrt_mul (Real.sqrt_nonneg _) _
      _ = (∫ x, f x ^ 4 ∂μ) ^ (1 / 4 : ℝ) * (∫ x, g x ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hAf4, ← Real.rpow_mul hAg4]
          norm_num
  calc (∫ x, |f x * g x| * |h x| ∂μ)
      ≤ Real.sqrt (∫ x, (f x * g x) ^ 2 ∂μ) * Real.sqrt (∫ x, h x ^ 2 ∂μ) := h1
    _ ≤ ((∫ x, f x ^ 4 ∂μ) ^ (1 / 4 : ℝ) * (∫ x, g x ^ 4 ∂μ) ^ (1 / 4 : ℝ)) *
          Real.sqrt (∫ x, h x ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    _ = (∫ x, f x ^ 4 ∂μ) ^ (1 / 4 : ℝ) * (∫ x, g x ^ 4 ∂μ) ^ (1 / 4 : ℝ) *
          (∫ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]

/-! ## 2. Conditioned-vs-unconditioned expectation shift on `condSphereMeasure` -/

/-- Exact relation `(ℙ(F)) · 𝔼_cond[f] = ∫_F f dℙ_unif`. -/
lemma sphereMeasure_mul_integral_cond {p : ℕ} {F : Set (Fin p → ℝ)}
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) (f : (Fin p → ℝ) → ℝ) :
    (sphereMeasure p F).toReal * (∫ d, f d ∂(condSphereMeasure p F)) =
      ∫ d in F, f d ∂(sphereMeasure p) := by
  have hpos : 0 < (sphereMeasure p F).toReal := by linarith
  unfold condSphereMeasure ProbabilityTheory.cond
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt hpos), one_mul]

/-- Exact conditioning shift:
    `ℙ(F) · (𝔼_cond[f] - 𝔼_unif[f]) = (1 - ℙ(F)) · 𝔼_unif[f] - ∫_{Fᶜ} f dℙ_unif`. -/
lemma sphereMeasure_mul_cond_sub_unif {p : ℕ} {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) {f : (Fin p → ℝ) → ℝ}
    (hf : Integrable f (sphereMeasure p)) :
    (sphereMeasure p F).toReal *
        ((∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)) =
      (1 - (sphereMeasure p F).toReal) * (∫ d, f d ∂(sphereMeasure p)) -
        ∫ d in Fᶜ, f d ∂(sphereMeasure p) := by
  have hsplit : (∫ d in F, f d ∂(sphereMeasure p)) + (∫ d in Fᶜ, f d ∂(sphereMeasure p)) =
      ∫ d, f d ∂(sphereMeasure p) :=
    integral_add_compl hF hf
  rw [mul_sub, sphereMeasure_mul_integral_cond hpτ]
  linarith

/-- Indicator `L²` integral equals complement measure:
    `∫ (1_{A})² dℙ_unif = ℙ_unif(A)`. -/
lemma integral_indicator_sq_sphere {p : ℕ} {A : Set (Fin p → ℝ)} (hA : MeasurableSet A) :
    Integrable (fun d => (A.indicator (fun _ => (1 : ℝ)) d) ^ 2) (sphereMeasure p) ∧
    (∫ d, (A.indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(sphereMeasure p)) =
      (sphereMeasure p A).toReal := by
  have heq : (fun d : Fin p → ℝ => (A.indicator (fun _ => (1 : ℝ)) d) ^ 2) =
      A.indicator (fun _ => (1 : ℝ)) := by
    funext d
    by_cases hd : d ∈ A <;> simp [hd]
  rw [heq]
  refine ⟨(integrable_const (1 : ℝ)).indicator hA, ?_⟩
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, Measure.real]

/-- Complement-measure identity `(sphereMeasure p Fᶜ).toReal = 1 - (sphereMeasure p F).toReal`. -/
lemma sphereMeasure_compl_toReal {p : ℕ} {F : Set (Fin p → ℝ)} (hF : MeasurableSet F) :
    (sphereMeasure p Fᶜ).toReal = 1 - (sphereMeasure p F).toReal := by
  have hsum := measure_add_measure_compl hF (μ := sphereMeasure p)
  rw [measure_univ] at hsum
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  linarith

/-- Bounding `|∫_{Fᶜ} f dℙ_unif|` by `∫ |f| · 1_{Fᶜ} dℙ_unif`. -/
lemma abs_setIntegral_le_integral_abs_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (hA : MeasurableSet A) (f : α → ℝ) :
    |∫ x in A, f x ∂μ| ≤ ∫ x, |f x| * A.indicator (fun _ => (1 : ℝ)) x ∂μ := by
  have h1 : |∫ x in A, f x ∂μ| ≤ ∫ x in A, |f x| ∂μ := abs_integral_le_integral_abs
  have h2 : (∫ x in A, |f x| ∂μ) = ∫ x, |f x| * A.indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  exact h1.trans_eq h2

/-- Conditioning shift bound when `p_τ = 1 - ℙ(F) ≤ 1/2`:
    `|𝔼_cond[f] - 𝔼_unif[f]| ≤ 2 p_τ |𝔼_unif[f]| + 2 ∫ |f| · 1_{Fᶜ} dℙ_unif`. -/
lemma abs_integral_cond_sub_unif_le {p : ℕ} {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) {f : (Fin p → ℝ) → ℝ}
    (hf : Integrable f (sphereMeasure p)) :
    |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)| ≤
      2 * (1 - (sphereMeasure p F).toReal) * |∫ d, f d ∂(sphereMeasure p)| +
        2 * ∫ d, |f d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) := by
  have hhalf : (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal := by linarith
  have hrel := sphereMeasure_mul_cond_sub_unif hF hpτ hf
  have hcompl := abs_setIntegral_le_integral_abs_indicator (μ := sphereMeasure p) hF.compl f
  have h1 : (sphereMeasure p F).toReal *
      |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)| ≤
      (1 - (sphereMeasure p F).toReal) * |∫ d, f d ∂(sphereMeasure p)| +
        ∫ d, |f d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) := by
    have hLHS : (sphereMeasure p F).toReal *
        |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)| =
        |(1 - (sphereMeasure p F).toReal) * (∫ d, f d ∂(sphereMeasure p)) -
          ∫ d in Fᶜ, f d ∂(sphereMeasure p)| := by
      calc (sphereMeasure p F).toReal *
            |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)|
          = |(sphereMeasure p F).toReal| *
              |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)| :=
              congrArg (· * |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)|)
                (abs_of_nonneg (show 0 ≤ (sphereMeasure p F).toReal by linarith)).symm
        _ = |(sphereMeasure p F).toReal *
              ((∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p))| :=
              (abs_mul _ _).symm
        _ = |(1 - (sphereMeasure p F).toReal) * (∫ d, f d ∂(sphereMeasure p)) -
              ∫ d in Fᶜ, f d ∂(sphereMeasure p)| := by rw [hrel]
    have hpτ_nn : 0 ≤ 1 - (sphereMeasure p F).toReal := by
      have hle1 : (sphereMeasure p F).toReal ≤ 1 := by
        have hle : sphereMeasure p F ≤ 1 :=
          (measure_mono (Set.subset_univ F)).trans_eq measure_univ
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
      linarith
    calc (sphereMeasure p F).toReal *
          |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)|
        = |(1 - (sphereMeasure p F).toReal) * (∫ d, f d ∂(sphereMeasure p)) -
            ∫ d in Fᶜ, f d ∂(sphereMeasure p)| := hLHS
      _ ≤ |(1 - (sphereMeasure p F).toReal) * (∫ d, f d ∂(sphereMeasure p))| +
            |∫ d in Fᶜ, f d ∂(sphereMeasure p)| := abs_sub _ _
      _ = (1 - (sphereMeasure p F).toReal) * |∫ d, f d ∂(sphereMeasure p)| +
            |∫ d in Fᶜ, f d ∂(sphereMeasure p)| := by rw [abs_mul, abs_of_nonneg hpτ_nn]
      _ ≤ (1 - (sphereMeasure p F).toReal) * |∫ d, f d ∂(sphereMeasure p)| +
            ∫ d, |f d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) :=
          add_le_add le_rfl hcompl
  have hnn : 0 ≤ |(∫ d, f d ∂(condSphereMeasure p F)) - ∫ d, f d ∂(sphereMeasure p)| := abs_nonneg _
  nlinarith

/-! ## 3. Projected unit-vector moments and Pythagorean quadratic identity -/

/-- Exact eighth moment (fourth moment of `(v · ŷ)²`) of projected unit vectors:
    `∫ ((v · projUnit Q d)²)⁴ dℙ_unif ≤ 105 / q⁴` and
    `∫ (v · projUnit Q d)⁴ dℙ_unif ≤ 3 / q²`. -/
lemma projUnit_moments {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    (Integrable (fun d => ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4) (sphereMeasure p) ∧
     (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(sphereMeasure p)) ≤ 105 / (q : ℝ) ^ 4) ∧
    (Integrable (fun d => (v ⬝ᵥ projUnit Q d) ^ 4) (sphereMeasure p) ∧
     (∫ d, (v ⬝ᵥ projUnit Q d) ^ 4 ∂(sphereMeasure p)) ≤ 3 / (q : ℝ) ^ 2) := by
  have hq0 : 0 < q := by omega
  have hmp := sphereMeasure_proj_unitNormalize_mp hq hqp hQ
  have hproj_meas : Measurable (projUnit Q) := hmp.measurable
  have hbd : ∀ d : Fin p → ℝ, |v ⬝ᵥ projUnit Q d| ≤ 1 := fun d => by
    have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
    have hv1 : euclidNorm v = 1 := hv
    have hy1 : euclidNorm (projUnit Q d) = 1 := projUnit_mem_unitSphere hq0 Q d
    rw [hv1, hy1, mul_one] at hcs
    exact hcs
  have hint_pow : ∀ k : ℕ, Integrable (fun d => (v ⬝ᵥ projUnit Q d) ^ k) (sphereMeasure p) := fun k => by
    refine (integrable_const (1 : ℝ)).mono'
      (((continuous_const.dotProduct continuous_id).measurable.comp hproj_meas).pow_const k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbd d)
  have hmap_pow : ∀ m : ℕ,
      (∫ d, (v ⬝ᵥ projUnit Q d) ^ (2 * m) ∂(sphereMeasure p)) =
        ∫ y, (v ⬝ᵥ y) ^ (2 * m) ∂(sphereMeasure q) := fun m => by
    have hcont : Continuous (fun y : Fin q → ℝ => (v ⬝ᵥ y) ^ (2 * m)) :=
      (continuous_const.dotProduct continuous_id).pow (2 * m)
    have h := integral_map (μ := sphereMeasure p) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  refine ⟨⟨?_, ?_⟩, ⟨hint_pow 4, ?_⟩⟩
  · convert hint_pow 8 using 1; funext d; ring
  · have heq : (fun d : Fin p → ℝ => ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4) =
        fun d => (v ⬝ᵥ projUnit Q d) ^ (2 * 4) := by funext d; ring
    rw [heq, hmap_pow 4]
    have hmom := spherical_moment_le_doubleFactorial hq0 hv 4
    have h7 : (∏ r ∈ Finset.range 4, (2 * (r : ℝ) + 1)) = 105 := by
      simp [Finset.prod_range_succ]; norm_num
    rw [h7] at hmom
    have hrew : (fun d : Fin q → ℝ => ((q : ℝ) * (v ⬝ᵥ d) ^ 2) ^ 4) =
        fun d => (q : ℝ) ^ 4 * (v ⬝ᵥ d) ^ (2 * 4) := by funext d; ring
    rw [hrew, integral_const_mul] at hmom
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hmom
  · have heq : (fun d : Fin p → ℝ => (v ⬝ᵥ projUnit Q d) ^ 4) =
        fun d => (v ⬝ᵥ projUnit Q d) ^ (2 * 2) := by funext d; ring
    rw [heq, hmap_pow 2]
    have hmom := spherical_moment_le_doubleFactorial hq0 hv 2
    have h3 : (∏ r ∈ Finset.range 2, (2 * (r : ℝ) + 1)) = 3 := by
      simp [Finset.prod_range_succ]; norm_num
    rw [h3] at hmom
    have hrew : (fun d : Fin q → ℝ => ((q : ℝ) * (v ⬝ᵥ d) ^ 2) ^ 2) =
        fun d => (q : ℝ) ^ 2 * (v ⬝ᵥ d) ^ (2 * 2) := by funext d; ring
    rw [hrew, integral_const_mul] at hmom
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hmom

/-- Fourth moment of centered projected quadratic form `(v · ŷ)² - 1/q`:
    `∫ ((v · ŷ)² - 1/q)⁴ dℙ_unif ≤ 60 / q⁴`. -/
lemma projUnit_centered_fourth_moment {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    Integrable (fun d => ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4) (sphereMeasure p) ∧
    (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 ∂(sphereMeasure p)) ≤ 60 / (q : ℝ) ^ 4 := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hmp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  let M : Matrix (Fin q) (Fin q) ℝ := rankOneMat v - (1 / (q : ℝ)) • 1
  have hM_herm : M.IsHermitian :=
    (rankOneMat_isHermitian v).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have hM_tr : M.trace = 0 := by
    dsimp only [M]
    rw [Matrix.trace_sub, rankOneMat_trace, mem_unitSphere_iff.mp hv, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hqne]; ring
  have hM_frob : frobNormSq M = 1 - 1 / (q : ℝ) := by
    have hv1 : euclidNormSq v = 1 := mem_unitSphere_iff.mp hv
    dsimp only [M]
    rw [frobNormSq, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_right, frobInner_smul_left, frobInner_smul_right,
      frobInner_rankOneMat, frobInner_comm (rankOneMat v) 1,
      frobInner_one_left, frobInner_one_left,
      rankOneMat_trace, hv1, Matrix.trace_one, Fintype.card_fin]
    have hvdot : v ⬝ᵥ (rankOneMat v).mulVec v = 1 := by
      rw [quadForm_rankOneMat, ← euclidNormSq_eq_dotProduct, hv1, one_pow]
    rw [hvdot]
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hqne]; ring
  have hquad_eq : ∀ y ∈ unitSphere q,
      y ⬝ᵥ M.mulVec y = (v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ) := by
    intro y hy
    dsimp only [M]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, quadForm_rankOneMat, dotProduct_comm y v, ← euclidNormSq_eq_dotProduct,
      mem_unitSphere_iff.mp hy, mul_one]
  have hint : Integrable (fun d => ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4) (sphereMeasure p) := by
    refine (integrable_const ((1 + 1 / (q : ℝ)) ^ 4)).mono'
      ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub
        measurable_const |>.pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
    have hv1 : euclidNorm v = 1 := hv
    have hy1 : euclidNorm (projUnit Q d) = 1 := projUnit_mem_unitSphere hq0 Q d
    rw [hv1, hy1, mul_one] at hcs
    have hle1 : (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
    have hnn : 0 ≤ (v ⬝ᵥ projUnit Q d) ^ 2 := sq_nonneg _
    have hqinv : 0 ≤ 1 / (q : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  refine ⟨hint, ?_⟩
  have hcont : Continuous (fun y : Fin q → ℝ => ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 4) := by fun_prop
  have hmap := integral_map (μ := sphereMeasure p) hmp.measurable.aemeasurable
    hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  unfold projUnit
  rw [← hmap]
  have hae : (fun y : Fin q → ℝ => ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 4) =ᵐ[sphereMeasure q]
      fun y => (y ⬝ᵥ M.mulVec y) ^ 4 := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hq0] with y hy
    rw [hquad_eq y hy]
  rw [integral_congr_ae hae]
  have hmom := (spherical_traceless_quad_moments hq hM_herm hM_tr hM_herm hM_tr).2.2.1
  have hfr_le1 : frobNormSq M ≤ 1 := by rw [hM_frob]; linarith [show (0 : ℝ) ≤ 1 / q by positivity]
  have hfr_nn : 0 ≤ frobNormSq M := frobNormSq_nonneg M
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  calc (∫ y, (y ⬝ᵥ M.mulVec y) ^ 4 ∂(sphereMeasure q))
      ≤ 60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) * (frobNormSq M) ^ 2 := hmom
    _ ≤ 60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
    _ ≤ 60 / (q : ℝ) ^ 4 := by
        rw [mul_one]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        nlinarith

/-- Pythagorean projection identity for `Q = orthComplementCols p q (perpProjMat Dpos)`:
    `(v · ŷ)² - ((Q v) · d)² = (v · ŷ)² · ‖P_top d‖₂²` for unit `d` with `Qᵀ d ≠ 0`. -/
lemma projUnit_sq_sub_dot_sq_eq {p m q : ℕ} (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    (v : Fin q → ℝ) {d : Fin p → ℝ} (hd : d ∈ unitSphere p)
    (hQd : (orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec d ≠ 0) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    (v ⬝ᵥ projUnit Q d) ^ 2 - (Q.mulVec v ⬝ᵥ d) ^ 2 =
      (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d) := by
  intro Q
  have hnorm_pos : 0 < euclidNormSq (Qᵀ.mulVec d) :=
    lt_of_le_of_ne (euclidNormSq_nonneg _) (Ne.symm (mt euclidNormSq_eq_zero.mp hQd))
  have hdot_eq : Q.mulVec v ⬝ᵥ d = v ⬝ᵥ Qᵀ.mulVec d := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hy_eq : projUnit Q d = (euclidNorm (Qᵀ.mulVec d))⁻¹ • (Qᵀ.mulVec d) :=
    unitNormalize_of_ne_zero hQd
  have hv_sq : (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq (Qᵀ.mulVec d) = (Q.mulVec v ⬝ᵥ d) ^ 2 := by
    rw [hdot_eq, hy_eq, dotProduct_smul, smul_eq_mul, mul_pow, inv_pow, euclidNorm_sq]
    field_simp [ne_of_gt hnorm_pos]
  have hpyth := euclidNormSq_perp_eq_sub_top hmq hdet d
  rw [mem_unitSphere_iff.mp hd] at hpyth
  have h1 : euclidNormSq (Qᵀ.mulVec d) = 1 - euclidNormSq ((topProjMat Dpos).mulVec d) := hpyth
  nlinarith

/-! ## 4. Empirical-mean Chebyshev and binomial Markov bounds -/

/-- Chebyshev inequality for the empirical average of `n ≥ 1` i.i.d. draws from a probability
    measure `ν`:
    `ν^n({D | t ≤ |n⁻¹ ∑ X(D_j) - 𝔼 X|}) ≤ ofReal ((∫ X² dν) / (n t²))`. -/
theorem pi_mean_chebyshev {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    {X : α → ℝ} (hX : Measurable X) (hX2 : Integrable (fun x => X x ^ 2) ν)
    {t : ℝ} (ht : 0 < t) :
    Measure.pi (fun _ : Fin n => ν)
        {D : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - ∫ x, X x ∂ν|} ≤
      ENNReal.ofReal ((∫ x, X x ^ 2 ∂ν) / ((n : ℝ) * t ^ 2)) := by
  let μn := Measure.pi (fun _ : Fin n => ν)
  let m : ℝ := ∫ x, X x ∂ν
  let Y : α → ℝ := fun x => X x - m
  have hX1 : Integrable X ν := integrable_of_sq hX.aestronglyMeasurable hX2
  have hY_meas : Measurable Y := hX.sub measurable_const
  have hY1 : Integrable Y ν := hX1.sub (integrable_const m)
  have hY2 : Integrable (fun x => Y x ^ 2) ν := by
    have heq : (fun x => Y x ^ 2) = fun x => (X x ^ 2 + (-2 * m) * X x) + m ^ 2 := by
      funext x; dsimp only [Y]; ring
    rw [heq]
    exact (hX2.add (hX1.const_mul (-2 * m))).add (integrable_const (m ^ 2))
  have hY_mean : (∫ x, Y x ∂ν) = 0 := by
    dsimp only [Y]
    rw [integral_sub hX1 (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hY2_le : (∫ x, Y x ^ 2 ∂ν) ≤ ∫ x, X x ^ 2 ∂ν := by
    have heq : (fun x => Y x ^ 2) = fun x => (X x ^ 2 + (-2 * m) * X x) + m ^ 2 := by
      funext x; dsimp only [Y]; ring
    have h12 : Integrable (fun x => X x ^ 2 + (-2 * m) * X x) ν :=
      hX2.add (hX1.const_mul (-2 * m))
    rw [heq, integral_add h12 (integrable_const _),
      integral_add hX2 (hX1.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    change (∫ x, X x ^ 2 ∂ν) + -2 * m * m + m ^ 2 ≤ ∫ x, X x ^ 2 ∂ν
    nlinarith [sq_nonneg m]
  have hindep : iIndepFun (fun (i : Fin n) (D : Fin n → α) => Y (D i)) μn :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => Y) (fun _ => hY_meas.aemeasurable)
  have hcomp_int2 : ∀ i : Fin n, Integrable (fun D : Fin n → α => Y (D i) ^ 2) μn := fun i =>
    (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable hY2
  have hcomp_meas : ∀ i : Fin n, Measurable (fun D : Fin n → α => Y (D i)) := fun i =>
    hY_meas.comp (measurable_pi_apply i)
  have hpair_int : ∀ i j : Fin n, Integrable (fun D : Fin n → α => Y (D i) * Y (D j)) μn :=
    fun i j => integrable_mul_of_sq (hcomp_meas i).aestronglyMeasurable
      (hcomp_meas j).aestronglyMeasurable (hcomp_int2 i) (hcomp_int2 j)
  have hsum_sq_int : Integrable (fun D : Fin n → α => (∑ j : Fin n, Y (D j)) ^ 2) μn := by
    have heq : (fun D : Fin n → α => (∑ j : Fin n, Y (D j)) ^ 2) =
        fun D => ∑ i : Fin n, ∑ j : Fin n, Y (D i) * Y (D j) := by
      funext D; rw [sq, Finset.sum_mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j
  have hsum_sq_eq : (∫ D, (∑ j : Fin n, Y (D j)) ^ 2 ∂μn) = (n : ℝ) * ∫ x, Y x ^ 2 ∂ν := by
    have heq : (fun D : Fin n → α => (∑ j : Fin n, Y (D j)) ^ 2) =
        fun D => ∑ i : Fin n, ∑ j : Fin n, Y (D i) * Y (D j) := by
      funext D; rw [sq, Finset.sum_mul_sum]
    rw [heq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j]
    have hinner : ∀ i : Fin n,
        (∫ D, ∑ j : Fin n, Y (D i) * Y (D j) ∂μn) = ∫ x, Y x ^ 2 ∂ν := by
      intro i
      rw [integral_finsetSum _ fun j _ => hpair_int i j, Finset.sum_eq_single i]
      · have hev := measurePreserving_eval (fun _ : Fin n => ν) i
        have hsq : (fun D : Fin n → α => Y (D i) * Y (D i)) =
            (fun x => Y x ^ 2) ∘ Function.eval i := by funext D; simp [sq]
        have hmap := integral_map (μ := μn) (f := fun x => Y x ^ 2)
          hev.measurable.aemeasurable (hY_meas.pow_const 2).aestronglyMeasurable
        rw [hev.map_eq] at hmap
        rw [hsq]
        exact hmap.symm
      · intro j _ hji
        have hind := hindep.indepFun (Ne.symm hji)
        rw [hind.integral_fun_mul_eq_mul_integral
          (hcomp_meas i).aestronglyMeasurable (hcomp_meas j).aestronglyMeasurable]
        have hevi := measurePreserving_eval (fun _ : Fin n => ν) i
        have hmap := integral_map (μ := μn) (f := Y)
          hevi.measurable.aemeasurable hY_meas.aestronglyMeasurable
        rw [hevi.map_eq] at hmap
        have hmi : (∫ D, Y (D i) ∂μn) = ∫ x, Y x ∂ν := hmap.symm
        rw [hmi, hY_mean, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_meas : Measurable (fun D : Fin n → α =>
      ENNReal.ofReal ((∑ j : Fin n, Y (D j)) ^ 2)) :=
    ((Finset.measurable_sum _ fun j _ => hcomp_meas j).pow_const 2).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μn) hf_meas.aemeasurable
    (ENNReal.ofReal (((n : ℝ) * t) ^ 2))
  have hsub : {D : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m|} ⊆
      {D : Fin n → α | ENNReal.ofReal (((n : ℝ) * t) ^ 2) ≤
        ENNReal.ofReal ((∑ j : Fin n, Y (D j)) ^ 2)} := by
    intro D hD
    have hD' : t ≤ |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m| := hD
    have hsum_Y : ∑ j : Fin n, Y (D j) = (∑ j : Fin n, X (D j)) - (n : ℝ) * m := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hnt : (n : ℝ) * t ≤ |∑ j : Fin n, Y (D j)| := by
      have hmul := mul_le_mul_of_nonneg_left hD' hnR.le
      rw [show (n : ℝ) * |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m| =
          |(n : ℝ) * ((n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m)| by
            rw [abs_mul, abs_of_pos hnR],
        mul_sub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnR), one_mul] at hmul
      rwa [hsum_Y]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (∑ j : Fin n, Y (D j))]
    exact pow_le_pow_left₀ (by positivity) hnt 2
  have hlint_eq : (∫⁻ D, ENNReal.ofReal ((∑ j : Fin n, Y (D j)) ^ 2) ∂μn) =
      ENNReal.ofReal ((n : ℝ) * ∫ x, Y x ^ 2 ∂ν) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_sq_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), hsum_sq_eq]
  have hmul : ENNReal.ofReal (((n : ℝ) * t) ^ 2) *
      μn {D : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m|} ≤
      ENNReal.ofReal ((n : ℝ) * ∫ x, Y x ^ 2 ∂ν) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (hlint_eq ▸ hmarkov)
  have hpos_nt : 0 < ((n : ℝ) * t) ^ 2 := by positivity
  calc μn {D : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m|}
      = ENNReal.ofReal ((((n : ℝ) * t) ^ 2)⁻¹) *
          (ENNReal.ofReal (((n : ℝ) * t) ^ 2) *
            μn {D : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ j : Fin n, X (D j)) - m|}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (ne_of_gt hpos_nt), ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((((n : ℝ) * t) ^ 2)⁻¹) * ENNReal.ofReal ((n : ℝ) * ∫ x, Y x ^ 2 ∂ν) :=
          mul_le_mul_right hmul _
    _ = ENNReal.ofReal ((((n : ℝ) * t) ^ 2)⁻¹ * ((n : ℝ) * ∫ x, Y x ^ 2 ∂ν)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ((∫ x, X x ^ 2 ∂ν) / ((n : ℝ) * t ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (((n : ℝ) * t) ^ 2)⁻¹ * ((n : ℝ) * ∫ x, Y x ^ 2 ∂ν) =
              (∫ x, Y x ^ 2 ∂ν) / ((n : ℝ) * t ^ 2) := by
            field_simp [ne_of_gt hnR, ne_of_gt ht]
          rw [h1]
          exact div_le_div_of_nonneg_right hY2_le (by positivity)

/-- Binomial Markov bound: for measurable `A ⊆ ℝ^p` and `M > 0`,
    `Pr(|{i : D_i ∈ A}| > M) ≤ k · Pr(d ∈ A) / M`. -/
lemma atomsMeasure_filter_card_tail {p k : ℕ} {A : Set (Fin p → ℝ)} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {M : ℝ} (hM : 0 < M) :
    atomsMeasure p k
        {D : Fin k → Fin p → ℝ | M < ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ℝ)} ≤
      ENNReal.ofReal ((k : ℝ) * (sphereMeasure p A).toReal / M) := by
  let f : (Fin k → Fin p → ℝ) → ENNReal := fun D =>
    ∑ i : Fin k, A.indicator (fun _ => (1 : ENNReal)) (D i)
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator hA).comp (measurable_pi_apply i)
  have hf_eq : ∀ D : Fin k → Fin p → ℝ,
      f D = ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ENNReal) := by
    intro D
    dsimp only [f]
    have h1 : ∀ i : Fin k, A.indicator (fun _ => (1 : ENNReal)) (D i) =
        if D i ∈ A then 1 else 0 := fun i => by
      by_cases hi : D i ∈ A <;> simp [hi]
    simp_rw [h1, Finset.sum_boole]
  have hlint : (∫⁻ D, f D ∂(atomsMeasure p k)) = (k : ENNReal) * sphereMeasure p A := by
    dsimp only [f]
    rw [lintegral_finset_sum (s := Finset.univ)
      (f := fun (i : Fin k) (D : Fin k → Fin p → ℝ) => A.indicator (fun _ => (1 : ENNReal)) (D i))
      fun i _ => (measurable_const.indicator hA).comp (measurable_pi_apply i)]
    have hterm : ∀ i : Fin k,
        (∫⁻ D, A.indicator (fun _ => (1 : ENNReal)) (D i) ∂(atomsMeasure p k)) =
          sphereMeasure p A := by
      intro i
      have hev := measurePreserving_eval (fun _ : Fin k => sphereMeasure p) i
      have hmap := lintegral_map (μ := atomsMeasure p k)
        (f := A.indicator (1 : (Fin p → ℝ) → ENNReal)) (measurable_const.indicator hA) hev.measurable
      unfold atomsMeasure at hmap
      rw [hev.map_eq, lintegral_indicator_one hA] at hmap
      exact hmap.symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := atomsMeasure p k) hf_meas.aemeasurable
    (ENNReal.ofReal M)
  have hsub : {D : Fin k → Fin p → ℝ |
        M < ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ℝ)} ⊆
      {D : Fin k → Fin p → ℝ | ENNReal.ofReal M ≤ f D} := by
    intro D hD
    have hD' : M < ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ℝ) := hD
    change ENNReal.ofReal M ≤ f D
    rw [hf_eq D, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hD'.le
  have hmul : ENNReal.ofReal M *
      atomsMeasure p k
        {D : Fin k → Fin p → ℝ | M < ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ℝ)} ≤
      (k : ENNReal) * sphereMeasure p A :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (hlint ▸ hmarkov)
  calc atomsMeasure p k
          {D | M < ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ℝ)}
      = ENNReal.ofReal M⁻¹ * (ENNReal.ofReal M *
          atomsMeasure p k
            {D | M < ((Finset.univ.filter fun i : Fin k => D i ∈ A).card : ℝ)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hM),
            ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal M⁻¹ * ((k : ENNReal) * sphereMeasure p A) := mul_le_mul_right hmul _
    _ = ENNReal.ofReal ((k : ℝ) * (sphereMeasure p A).toReal / M) := by
          have hk_eq : (k : ENNReal) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
          have hA_eq : sphereMeasure p A = ENNReal.ofReal (sphereMeasure p A).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          conv_lhs => rw [hk_eq, hA_eq]
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg k),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-! ## 5. General subset-split union conditioning reduction -/

/-- Exact union-over-subsets conditioning reduction: if `F` is measurable with `ℙ(F) > 0`,
    `I(D) = {i : D i ∉ F}`, `GoodTop S` is a measurable predicate on the top tuple `D_+`,
    `Bad` is a measurable event on `D`, and for every `S` and `D_+ ∈ GoodTop S` the conditional
    bulk slice measure under `condAtomsMeasure p Sᶜ.card F` is at most `δ`, then the joint
    measure of `Bad ∩ {D | D_+ ∈ GoodTop (I D)}` is at most `δ`. -/
theorem atomsMeasure_bad_of_split_slice {p k : ℕ}
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F) (hF0 : sphereMeasure p F ≠ 0)
    (GoodTop : ∀ S : Finset (Fin k), Set (Fin S.card → Fin p → ℝ))
    (hGoodTop : ∀ S, MeasurableSet (GoodTop S))
    {Bad : Set (Fin k → Fin p → ℝ)} (hBad : MeasurableSet Bad)
    {δ : ENNReal}
    (hslice : ∀ (S : Finset (Fin k)) (Dpos : Fin S.card → Fin p → ℝ),
      Dpos ∈ GoodTop S → (∀ a : Fin S.card, Dpos a ∉ F) →
      condAtomsMeasure p Sᶜ.card F {Dneg | (splitCoordsEquiv S).symm (Dpos, Dneg) ∈ Bad} ≤ δ) :
    atomsMeasure p k (Bad ∩ {D : Fin k → Fin p → ℝ |
        ∃ S : Finset (Fin k),
          (∀ i, i ∈ S ↔ D i ∉ F) ∧ (splitCoordsEquiv S D).1 ∈ GoodTop S}) ≤ δ := by
  let Gtop' : ∀ S : Finset (Fin k), Set (Fin S.card → Fin p → ℝ) := fun S =>
    GoodTop S ∩ Set.univ.pi (fun _ : Fin S.card => Fᶜ)
  let Fn : ∀ S : Finset (Fin k), Set (Fin Sᶜ.card → Fin p → ℝ) := fun S =>
    Set.univ.pi (fun _ : Fin Sᶜ.card => F)
  let AS : Finset (Fin k) → Set (Fin k → Fin p → ℝ) := fun S =>
    (splitCoordsEquiv S) ⁻¹' (Gtop' S ×ˢ Fn S)
  let BadS : ∀ S : Finset (Fin k),
      Set ((Fin S.card → Fin p → ℝ) × (Fin Sᶜ.card → Fin p → ℝ)) := fun S =>
    (splitCoordsEquiv S).symm ⁻¹' Bad
  let ES : Finset (Fin k) → Set (Fin k → Fin p → ℝ) := fun S =>
    (splitCoordsEquiv S) ⁻¹' (BadS S ∩ (Gtop' S ×ˢ Fn S))
  have hmem_AS : ∀ (S : Finset (Fin k)) (D : Fin k → Fin p → ℝ),
      D ∈ AS S ↔ (∀ i, i ∈ S ↔ D i ∉ F) ∧ (splitCoordsEquiv S D).1 ∈ GoodTop S := by
    intro S D
    simp only [AS, Gtop', Fn, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_univ_pi,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨hG, hpos⟩, hneg⟩
      refine ⟨fun i => ⟨fun hi => ?_, fun hnotF => ?_⟩, hG⟩
      · have hval : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        simpa [splitCoordsEquiv_fst, hval] using hpos ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      · by_contra hi
        have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hval : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩) = i :=
          congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hic⟩)
        have hF_i : D i ∈ F := by
          simpa [splitCoordsEquiv_snd, hval] using hneg ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩)
        exact hnotF hF_i
    · rintro ⟨hiff, hG⟩
      refine ⟨⟨hG, fun a => ?_⟩, fun b => ?_⟩
      · exact (hiff (S.orderEmbOfFin rfl a)).mp (Finset.orderEmbOfFin_mem S rfl a)
      · have hnotS : Sᶜ.orderEmbOfFin rfl b ∉ S :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl b)
        by_contra hnotF
        exact hnotS ((hiff _).mpr hnotF)
  have hES_eq : ∀ S : Finset (Fin k), ES S = Bad ∩ AS S := by
    intro S; ext D
    simp only [ES, AS, BadS, Set.mem_preimage, Set.mem_inter_iff,
      MeasurableEquiv.symm_apply_apply]
  have hunion_eq : Bad ∩ {D : Fin k → Fin p → ℝ |
        ∃ S : Finset (Fin k), (∀ i, i ∈ S ↔ D i ∉ F) ∧ (splitCoordsEquiv S D).1 ∈ GoodTop S} =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin k))), ES S := by
    ext D
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, hES_eq, hmem_AS]
    constructor
    · rintro ⟨hB, S, h1, h2⟩; exact ⟨S, hB, h1, h2⟩
    · rintro ⟨S, hB, h1, h2⟩; exact ⟨hB, S, h1, h2⟩
  have hAS_meas : ∀ S : Finset (Fin k), MeasurableSet (AS S) := fun S =>
    (splitCoordsEquiv S).measurable
      (((hGoodTop S).inter (MeasurableSet.univ_pi fun _ => hF.compl)).prod
        (MeasurableSet.univ_pi fun _ => hF))
  have hAS_disj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Finset (Fin k))) : Set (Finset (Fin k))) AS := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro D h1 h2
    have hiff1 := (hmem_AS S₁ D).mp h1 |>.1
    have hiff2 := (hmem_AS S₂ D).mp h2 |>.1
    exact hne (Finset.ext fun i => (hiff1 i).trans (hiff2 i).symm)
  have hstep : ∀ S : Finset (Fin k), atomsMeasure p k (ES S) ≤ δ * atomsMeasure p k (AS S) := by
    intro S
    refine atomsMeasure_split_subset_le S hF hF0
      ((hGoodTop S).inter (MeasurableSet.univ_pi fun _ => hF.compl))
      ((splitCoordsEquiv S).symm.measurable hBad) fun Dpos hDpos => ?_
    exact hslice S Dpos hDpos.1 fun a => hDpos.2 a (Set.mem_univ a)
  rw [hunion_eq]
  calc atomsMeasure p k (⋃ S ∈ (Finset.univ : Finset (Finset (Fin k))), ES S)
      ≤ ∑ S : Finset (Fin k), atomsMeasure p k (ES S) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S : Finset (Fin k), δ * atomsMeasure p k (AS S) :=
        Finset.sum_le_sum fun S _ => hstep S
    _ = δ * ∑ S : Finset (Fin k), atomsMeasure p k (AS S) := by rw [← Finset.mul_sum]
    _ = δ * atomsMeasure p k (⋃ S ∈ (Finset.univ : Finset (Finset (Fin k))), AS S) := by
        rw [measure_biUnion_finset hAS_disj (fun S _ => hAS_meas S)]
    _ ≤ δ * 1 := mul_le_mul_right
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) δ
    _ = δ := mul_one δ

/-! ## 6. Two-stage PosDef and dual-certificate assembly helpers -/

/-- A symmetric matrix with Rayleigh quotient bounded below by `c > 0` on `S^{q-1}` is `PosDef`. -/
lemma posDef_of_hermitian_quadForm_ge {q : ℕ} {R : Matrix (Fin q) (Fin q) ℝ}
    (hR : R.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hge : ∀ v ∈ unitSphere q, c ≤ v ⬝ᵥ R.mulVec v) :
    R.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hR, fun x hx => ?_⟩
  simp only [star_trivial]
  have hpos : 0 < euclidNorm x := euclidNorm_pos_of_ne_zero hx
  have hu : (euclidNorm x)⁻¹ • x ∈ unitSphere q := by
    rw [mem_unitSphere_iff, euclidNormSq_smul, inv_pow, euclidNorm_sq]
    exact inv_mul_cancel₀ (mt euclidNormSq_eq_zero.mp hx)
  have h1 := hge _ hu
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at h1
  have hinv_pos : 0 < (euclidNorm x)⁻¹ * (euclidNorm x)⁻¹ := mul_pos (inv_pos.mpr hpos) (inv_pos.mpr hpos)
  nlinarith

/-- Dual basis vectors lifted from `S : Finset (Fin k)` to `Fin k → Fin p → ℝ`. -/
noncomputable def dualVecsOn {p k : ℕ} (D : Fin k → Fin p → ℝ) (S : Finset (Fin k)) :
    Fin k → Fin p → ℝ :=
  fun i =>
    if hi : i ∈ S then
      dualBasisRows (fun a => D (S.orderEmbOfFin rfl a)) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else 0

/-- Top-set slack `S_top = ∑_{i ∈ S \ {i*}} (s_{i*} - s_i) b_i b_iᵀ` for a general score matrix `G`. -/
noncomputable def topSlackOn {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (S : Finset (Fin k)) (iStar : Fin k) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i ∈ S.erase iStar,
    (atomScore D G iStar - atomScore D G i) • rankOneMat (dualVecsOn D S i)

lemma dualVecsOn_biorth {p k : ℕ} {D : Fin k → Fin p → ℝ} {S : Finset (Fin k)}
    (hdet : IsUnit (gramMat (fun a => D (S.orderEmbOfFin rfl a))).det)
    {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) :
    dualVecsOn D S i ⬝ᵥ D j = if i = j then 1 else 0 := by
  simp only [dualVecsOn, hi, ↓reduceDIte]
  let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
  let b := (S.orderIsoOfFin rfl).symm ⟨j, hj⟩
  have hDj : D j = D (S.orderEmbOfFin rfl b) := by
    have hval : S.orderEmbOfFin rfl b = j :=
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    rw [hval]
  rw [hDj, dualBasisRows_biorth hdet a b]
  have hiff : a = b ↔ i = j := by
    constructor
    · intro hab
      have h1 : S.orderEmbOfFin rfl a = S.orderEmbOfFin rfl b := congrArg (S.orderEmbOfFin rfl) hab
      have ha : S.orderEmbOfFin rfl a = i :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      have hb : S.orderEmbOfFin rfl b = j :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
      rw [← ha, ← hb, h1]
    · intro hij; subst hij; rfl
  simp [hiff]

/-- Equation (4.3) for `topSlackOn`: if `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`, `c* > 0`, and every
    `i ∈ S` satisfies `0 ≤ s_{i*} - s_i ≤ c*`, then
    `0 ≤ vᵀ S_top v ≤ (4/3) c* ‖P_top v‖₂²`. -/
lemma topSlackOn_quadForm_bounds {p k : ℕ} {D : Fin k → Fin p → ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} {S : Finset (Fin k)} {iStar : Fin k}
    (hgram : opNorm (gramMat (fun a => D (S.orderEmbOfFin rfl a)) - 1) ≤ 1 / 4)
    {cStar : ℝ} (hcStar : 0 < cStar)
    (hgap_nn : ∀ i ∈ S, 0 ≤ atomScore D G iStar - atomScore D G i)
    (hgap_le : ∀ i ∈ S, atomScore D G iStar - atomScore D G i ≤ cStar)
    (v : Fin p → ℝ) :
    0 ≤ v ⬝ᵥ (topSlackOn D G S iStar).mulVec v ∧
    v ⬝ᵥ (topSlackOn D G S iStar).mulVec v ≤
      (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat (fun a => D (S.orderEmbOfFin rfl a))).mulVec v) := by
  have hquad : v ⬝ᵥ (topSlackOn D G S iStar).mulVec v =
      ∑ i ∈ S.erase iStar, (atomScore D G iStar - atomScore D G i) * (dualVecsOn D S i ⬝ᵥ v) ^ 2 := by
    unfold topSlackOn
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_rankOneMat, dotProduct_comm]
  rw [hquad]
  refine ⟨Finset.sum_nonneg fun i hi =>
      mul_nonneg (hgap_nn i (Finset.mem_erase.mp hi).2) (sq_nonneg _), ?_⟩
  let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
  let w : Fin S.card → ℝ := fun a =>
    (atomScore D G iStar - atomScore D G (S.orderEmbOfFin rfl a)) / cStar
  have hw1 : ∀ a : Fin S.card, w a ≤ 1 := fun a => by
    dsimp only [w]
    rw [div_le_one hcStar]
    exact hgap_le _ (Finset.orderEmbOfFin_mem S rfl a)
  have hsum_le_S : ∑ i ∈ S.erase iStar,
        (atomScore D G iStar - atomScore D G i) * (dualVecsOn D S i ⬝ᵥ v) ^ 2 ≤
      ∑ i ∈ S, (atomScore D G iStar - atomScore D G i) * (dualVecsOn D S i ⬝ᵥ v) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset iStar S) fun i hi _ =>
      mul_nonneg (hgap_nn i hi) (sq_nonneg _)
  have hreindex : (∑ i ∈ S, (atomScore D G iStar - atomScore D G i) * (dualVecsOn D S i ⬝ᵥ v) ^ 2) =
      cStar * ∑ a : Fin S.card, w a * (dualBasisRows Dpos a ⬝ᵥ v) ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun a _ => S.orderEmbOfFin rfl a)
      (fun a _ => Finset.orderEmbOfFin_mem S rfl a)
      (fun a₁ _ a₂ _ h => (S.orderEmbOfFin rfl).injective h)
      (fun i hi => ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]⟩)
      (fun a _ => ?_)).symm
    have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
    have hidx : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
      apply (S.orderIsoOfFin rfl).injective
      rw [(S.orderIsoOfFin rfl).apply_symm_apply]
      exact Subtype.ext rfl
    simp only [dualVecsOn, hmem, ↓reduceDIte, hidx, Dpos, w]
    field_simp [ne_of_gt hcStar]
  have hbd := dualBasis_weighted_sq_le hgram w hw1 v
  calc ∑ i ∈ S.erase iStar, (atomScore D G iStar - atomScore D G i) * (dualVecsOn D S i ⬝ᵥ v) ^ 2
      ≤ cStar * ∑ a : Fin S.card, w a * (dualBasisRows Dpos a ⬝ᵥ v) ^ 2 :=
        hsum_le_S.trans_eq hreindex
    _ ≤ cStar * ((4 / 3 : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec v)) :=
        mul_le_mul_of_nonneg_left hbd hcStar.le
    _ = (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec v) := by ring

/-- Assembles Lemma 2.2(a)+(b) with `orthComplementCols`: if `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`,
    `m + q = p`, `i* ∈ S` is the strict score maximizer for `G`, `γ > 0`, `R_bulk ≻ 0`, and
    `R_bulk` fits all bulk gaps, then `S_mat = S_top + γ Q_⊥ R_bulk Q_⊥ᵀ` yields both
    `UniquelyRecoversTop D G` and `IsDualCertificate D G (s_{i*} I - S_mat)`. -/
theorem twoStageSlack_from_Rbulk {p k q : ℕ}
    {D : Fin k → Fin p → ℝ} (hD : ∀ i, D i ∈ unitSphere p)
    {G : Matrix (Fin p) (Fin p) ℝ}
    {S : Finset (Fin k)} (hmq : S.card + q = p)
    {iStar : Fin k} (hiStar : iStar ∈ S)
    (htop_strict : ∀ j : Fin k, j ≠ iStar → atomScore D G j < atomScore D G iStar)
    (hgram : opNorm (gramMat (fun a => D (S.orderEmbOfFin rfl a)) - 1) ≤ 1 / 4)
    {γ : ℝ} (hγ : 0 < γ)
    {Rbulk : Matrix (Fin q) (Fin q) ℝ} (hR : Rbulk.PosDef)
    (hbulk_fit : ∀ j : Fin k, j ∉ S →
      let Q := orthComplementCols p q (perpProjMat (fun a => D (S.orderEmbOfFin rfl a)))
      (Qᵀ.mulVec (D j)) ⬝ᵥ (γ • Rbulk).mulVec (Qᵀ.mulVec (D j)) =
        atomScore D G iStar - atomScore D G j -
          D j ⬝ᵥ (topSlackOn D G S iStar).mulVec (D j)) :
    let Q := orthComplementCols p q (perpProjMat (fun a => D (S.orderEmbOfFin rfl a)))
    let Smat := topSlackOn D G S iStar + γ • (Q * Rbulk * Qᵀ)
    UniquelyRecoversTop D G ∧
    IsDualCertificate D G (atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - Smat) := by
  intro Q Smat
  let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  obtain ⟨hQTQ, _, hQtop_a, hQker_a⟩ := orthComplementCols_props hmq hdet
  have hQtop : ∀ i ∈ S, Qᵀ.mulVec (D i) = 0 := by
    intro i hi
    have hval : Dpos ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = D i := by
      dsimp only [Dpos]
      have hsub : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]
      rw [hsub]
    rw [← hval]
    exact hQtop_a _
  have hQker : ∀ v : Fin p → ℝ, Qᵀ.mulVec v = 0 →
      ∃ α : Fin k → ℝ, v = ∑ i ∈ S, α i • D i := by
    intro v hv
    obtain ⟨αpos, hαpos⟩ := hQker_a v hv
    refine ⟨fun i => if hi : i ∈ S then αpos ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0, ?_⟩
    rw [hαpos]
    refine Finset.sum_bij (fun a _ => S.orderEmbOfFin rfl a)
      (fun a _ => Finset.orderEmbOfFin_mem S rfl a)
      (fun a₁ _ a₂ _ h => (S.orderEmbOfFin rfl).injective h)
      (fun i hi => ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]⟩)
      (fun a _ => ?_)
    have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
    have hidx : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
      apply (S.orderIsoOfFin rfl).injective
      rw [(S.orderIsoOfFin rfl).apply_symm_apply]
      exact Subtype.ext rfl
    simp only [hmem, ↓reduceDIte, hidx, Dpos]
  have hprops := twoStageSlack_props S hiStar htop_strict (dualVecsOn D S)
    (fun i hi j hj => dualVecsOn_biorth hdet hi hj) Q hQTQ hQtop hQker hγ hR hbulk_fit
  exact unique_recovery_and_dual_cert_of_slack hD htop_strict hprops.1 hprops.2.1 hprops.2.2

/-- Rescaled variant of `twoStageSlack_from_Rbulk` for standardized Gaussian objective `Ĝ`:
    if `atomScore D G i = σ * atomScore D G_hat i + b` with `σ > 0`, and `S_hat` is a valid
    slack for `G_hat`, then `σ • S_hat` yields `UniquelyRecoversTop D G` and
    `IsDualCertificate D G (atomScore D G i* • 1 - σ • S_hat)`. -/
theorem twoStageSlack_from_Rbulk_scaled {p k q : ℕ}
    {D : Fin k → Fin p → ℝ} (hD : ∀ i, D i ∈ unitSphere p)
    {G Ghat : Matrix (Fin p) (Fin p) ℝ} {σ b : ℝ} (hσ : 0 < σ)
    (hscore_rel : ∀ i : Fin k, atomScore D G i = σ * atomScore D Ghat i + b)
    {S : Finset (Fin k)} (hmq : S.card + q = p)
    {iStar : Fin k} (hiStar : iStar ∈ S)
    (htop_strict : ∀ j : Fin k, j ≠ iStar → atomScore D Ghat j < atomScore D Ghat iStar)
    (hgram : opNorm (gramMat (fun a => D (S.orderEmbOfFin rfl a)) - 1) ≤ 1 / 4)
    {γ : ℝ} (hγ : 0 < γ)
    {Rbulk : Matrix (Fin q) (Fin q) ℝ} (hR : Rbulk.PosDef)
    (hbulk_fit : ∀ j : Fin k, j ∉ S →
      let Q := orthComplementCols p q (perpProjMat (fun a => D (S.orderEmbOfFin rfl a)))
      (Qᵀ.mulVec (D j)) ⬝ᵥ (γ • Rbulk).mulVec (Qᵀ.mulVec (D j)) =
        atomScore D Ghat iStar - atomScore D Ghat j -
          D j ⬝ᵥ (topSlackOn D Ghat S iStar).mulVec (D j)) :
    let Q := orthComplementCols p q (perpProjMat (fun a => D (S.orderEmbOfFin rfl a)))
    let Shat := topSlackOn D Ghat S iStar + γ • (Q * Rbulk * Qᵀ)
    UniquelyRecoversTop D G ∧
    IsDualCertificate D G (atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - σ • Shat) := by
  intro Q Shat
  have htop_G : ∀ j : Fin k, j ≠ iStar → atomScore D G j < atomScore D G iStar := fun j hj => by
    rw [hscore_rel j, hscore_rel iStar]; nlinarith [htop_strict j hj]
  have htop_eq : σ • topSlackOn D Ghat S iStar = topSlackOn D G S iStar := by
    unfold topSlackOn
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, hscore_rel iStar, hscore_rel i]
    congr 1; ring
  have hS_eq : σ • Shat = topSlackOn D G S iStar + (σ * γ) • (Q * Rbulk * Qᵀ) := by
    dsimp only [Shat]
    rw [smul_add, htop_eq, smul_smul]
  rw [hS_eq]
  refine twoStageSlack_from_Rbulk hD hmq hiStar htop_G hgram (mul_pos hσ hγ) hR fun j hj => ?_
  have h1 := hbulk_fit j hj
  dsimp only at h1 ⊢
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  rw [← htop_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hscore_rel iStar, hscore_rel j]
  calc σ * γ * ((orthComplementCols p q (perpProjMat fun a => D (S.orderEmbOfFin rfl a)))ᵀ.mulVec (D j) ⬝ᵥ
          Rbulk.mulVec ((orthComplementCols p q (perpProjMat fun a => D (S.orderEmbOfFin rfl a)))ᵀ.mulVec (D j)))
      = σ * (γ * ((orthComplementCols p q (perpProjMat fun a => D (S.orderEmbOfFin rfl a)))ᵀ.mulVec (D j) ⬝ᵥ
          Rbulk.mulVec ((orthComplementCols p q (perpProjMat fun a => D (S.orderEmbOfFin rfl a)))ᵀ.mulVec (D j)))) := by ring
    _ = σ * (atomScore D Ghat iStar - atomScore D Ghat j - D j ⬝ᵥ (topSlackOn D Ghat S iStar).mulVec (D j)) := by rw [h1]
    _ = σ * atomScore D Ghat iStar + b - (σ * atomScore D Ghat j + b) -
          σ * (D j ⬝ᵥ (topSlackOn D Ghat S iStar).mulVec (D j)) := by ring

end OverICARecoveryThreshold

