/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GramSquaredCore

/-!
# Lemma 3.3 Part (1): Operator-norm concentration of `E = G_ŷ - M`

For `2 ≤ q ≤ p`, `n ≥ 1`, `QᵀQ = I_q` and measurable `F` of probability at least `1/2`,
the fourth-moment trace bound is `𝔼_cond[tr(Ẽ⁴)] ≤ 256 n⁴ / q⁶ + 512 n³ / q⁴ + 60000 n² / q⁴`
and the bias bound is `‖E - Ẽ‖_op ≤ 4 √n ‖u‖₂ + n ‖T̄‖_F²`.
If also `p ≥ 64`, `p/2 ≤ q`, `q ≤ n ≤ p (log p)²` and `132 (log p)² ≤ p^{5/8}`, then
`Pr_cond(‖E‖_op > 2 p^{-1/8}) ≤ p^{-1/2} + 2000000 (log p)⁶ / √p`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Centered traceless rank-one matrices `T`, `T̄`, `T̃` -/

/-- Centered rank-one matrix `T(d) = ŷ ŷᵀ - (1/q) I_q ∈ 𝒮_q^0`. -/
noncomputable def tracelessAtom {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ) (d : Fin p → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  rankOneMat (projUnit Q d) - (1 / (q : ℝ)) • (1 : Matrix (Fin q) (Fin q) ℝ)

/-- Conditioned mean `T̄ = 𝔼_cond[T(d)] ∈ 𝒮_q^0`. -/
noncomputable def tracelessMean {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ∫ d, tracelessAtom Q d a b ∂(condSphereMeasure p F)

/-- Centered matrix `T̃(d) = T(d) - T̄`. -/
noncomputable def tracelessCentered {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) (d : Fin p → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  tracelessAtom Q d - tracelessMean Q F

/-- Centered off-diagonal matrix `Ẽ_{ij} = ⟨T̃_i, T̃_j⟩` (`i ≠ j`), `0` (`i = j`). -/
noncomputable def errETilde {p q n : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) (D : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then 0 else frobInner (tracelessCentered Q F (D i)) (tracelessCentered Q F (D j))

/-- Vectorized `q² × q²` covariance matrix `C_{(a,b),(c,d)} = 𝔼_cond[T̃_{ab} T̃_{cd}]`. -/
noncomputable def covMatTilde {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) : Matrix (Fin (q * q)) (Fin (q * q)) ℝ :=
  Matrix.of fun r s =>
    let ab := finProdFinEquiv.symm r
    let cd := finProdFinEquiv.symm s
    ∫ d, tracelessCentered Q F d ab.1 ab.2 * tracelessCentered Q F d cd.1 cd.2
      ∂(condSphereMeasure p F)

private lemma tracelessAtom_entry_abs_le {p q : ℕ} (hq : 1 ≤ q) (Q : Matrix (Fin p) (Fin q) ℝ)
    (d : Fin p → ℝ) (a b : Fin q) :
    |tracelessAtom Q d a b| ≤ 2 := by
  have hq0 : 0 < q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hy := mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d)
  have hcoord : ∀ r : Fin q, |projUnit Q d r| ≤ 1 := fun r => by
    have hsq : projUnit Q d r ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans_eq hy
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (projUnit Q d r)]
  simp only [tracelessAtom, Matrix.sub_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
  have h1 : |projUnit Q d a * projUnit Q d b| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (hcoord a) (abs_nonneg _) (hcoord b)
  have h2 : |1 / (q : ℝ) * (if a = b then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs
    · rw [mul_one, abs_of_nonneg (by positivity), div_le_one (by linarith)]; exact hqR
    · simp
  exact (abs_sub _ _).trans (by linarith)

private lemma tracelessAtom_measurable {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ) (a b : Fin q) :
    Measurable (fun d : Fin p → ℝ => tracelessAtom Q d a b) := by
  have hproj : Measurable (projUnit Q) :=
    (unitNormalize_measurable q).comp (continuous_const.matrix_mulVec continuous_id).measurable
  simp only [tracelessAtom, Matrix.sub_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
  exact (((measurable_pi_apply a).comp hproj).mul ((measurable_pi_apply b).comp hproj)).sub
    measurable_const

private lemma tracelessAtom_isHermitian {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ) (d : Fin p → ℝ) :
    (tracelessAtom Q d).IsHermitian :=
  (rankOneMat_isHermitian _).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))

private lemma tracelessAtom_trace {p q : ℕ} (hq : 1 ≤ q) (Q : Matrix (Fin p) (Fin q) ℝ)
    (d : Fin p → ℝ) :
    (tracelessAtom Q d).trace = 0 := by
  have hq0 : 0 < q := by omega
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [tracelessAtom, Matrix.trace_sub, rankOneMat_trace,
    mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d), Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  field_simp [hqne]; ring

private lemma frobInner_tracelessAtom {p q : ℕ} (hq : 1 ≤ q) (Q : Matrix (Fin p) (Fin q) ℝ)
    (d : Fin p → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    frobInner (tracelessAtom Q d) A =
      projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d) - A.trace / (q : ℝ) := by
  unfold tracelessAtom
  rw [frobInner_sub_left, frobInner_smul_left, frobInner_comm (rankOneMat _) A,
    frobInner_rankOneMat, frobInner_one_left]
  ring

private lemma frobInner_tracelessAtom_tracelessAtom {p q : ℕ} (hq : 1 ≤ q)
    (Q : Matrix (Fin p) (Fin q) ℝ) (d₁ d₂ : Fin p → ℝ) :
    frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂) =
      (projUnit Q d₁ ⬝ᵥ projUnit Q d₂) ^ 2 - 1 / (q : ℝ) := by
  have hq0 : 0 < q := by omega
  rw [frobInner_tracelessAtom hq, tracelessAtom_trace hq, zero_div, sub_zero]
  simp only [tracelessAtom, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, quadForm_rankOneMat,
    ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d₁), mul_one]

private lemma frobNormSq_tracelessAtom {p q : ℕ} (hq : 1 ≤ q) (Q : Matrix (Fin p) (Fin q) ℝ)
    (d : Fin p → ℝ) :
    frobNormSq (tracelessAtom Q d) = 1 - 1 / (q : ℝ) := by
  have hq0 : 0 < q := by omega
  unfold frobNormSq
  rw [frobInner_tracelessAtom_tracelessAtom hq, ← euclidNormSq_eq_dotProduct,
    mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d), one_pow]

private lemma tracelessMean_isHermitian {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) :
    (tracelessMean Q F).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, tracelessMean, Matrix.of_apply, star_trivial]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
  have h := congrFun (congrFun (tracelessAtom_isHermitian Q d) a) b
  simpa [Matrix.conjTranspose_apply] using h

private lemma tracelessMean_trace {p q : ℕ} (hq : 1 ≤ q) (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) :
    (tracelessMean Q F).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, tracelessMean, Matrix.of_apply]
  have hint : ∀ a : Fin q, Integrable (fun d => tracelessAtom Q d a a) (condSphereMeasure p F) :=
    fun a => (integrable_const (2 : ℝ)).mono' (tracelessAtom_measurable Q a a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => by
        simpa [Real.norm_eq_abs] using tracelessAtom_entry_abs_le hq Q d a a)
  rw [← integral_finset_sum _ fun a _ => hint a]
  have hzero : ∀ d : Fin p → ℝ, ∑ a : Fin q, tracelessAtom Q d a a = 0 := fun d =>
    tracelessAtom_trace hq Q d
  simp [hzero]

private lemma vec_frobInner {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) :
    (fun r : Fin (q * q) => A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) ⬝ᵥ
    (fun r : Fin (q * q) => B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) =
      frobInner A B := by
  rw [dotProduct,
    finProdFinEquiv.symm.sum_comp (fun ab : Fin q × Fin q => A ab.1 ab.2 * B ab.1 ab.2),
    Fintype.sum_prod_type, frobInner_eq_sum]

private lemma vec_euclidNormSq {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    euclidNormSq (fun r : Fin (q * q) => A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) =
      frobNormSq A := by
  unfold euclidNormSq
  rw [finProdFinEquiv.symm.sum_comp (fun ab : Fin q × Fin q => A ab.1 ab.2 ^ 2),
    Fintype.sum_prod_type, frobNormSq_eq_sum]

private lemma frobInner_tracelessMean_eq_integral {p q : ℕ} (hq : 1 ≤ q)
    (Q : Matrix (Fin p) (Fin q) ℝ) (F : Set (Fin p → ℝ)) (A : Matrix (Fin q) (Fin q) ℝ) :
    frobInner (tracelessMean Q F) A =
      ∫ d, frobInner (tracelessAtom Q d) A ∂(condSphereMeasure p F) := by
  have hint : ∀ a b : Fin q,
      Integrable (fun d => tracelessAtom Q d a b * A a b) (condSphereMeasure p F) := fun a b =>
    ((integrable_const (2 : ℝ)).mono' (tracelessAtom_measurable Q a b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => by
        simpa [Real.norm_eq_abs] using tracelessAtom_entry_abs_le hq Q d a b)).mul_const (A a b)
  simp only [frobInner_eq_sum, tracelessMean, Matrix.of_apply]
  simp_rw [← integral_mul_const]
  have hinner : ∀ a : Fin q,
      ∑ b : Fin q, ∫ d, tracelessAtom Q d a b * A a b ∂(condSphereMeasure p F) =
        ∫ d, ∑ b : Fin q, tracelessAtom Q d a b * A a b ∂(condSphereMeasure p F) := fun a =>
    (integral_finset_sum _ fun b _ => hint a b).symm
  simp_rw [hinner]
  rw [← integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]

/-- `frobInner B A = frobInner B (traceFreePart A)` whenever `B` is symmetric and traceless. -/
private lemma frobInner_eq_traceFreePart_of_hermitian_traceless {q : ℕ} (hq : 0 < q)
    {B : Matrix (Fin q) (Fin q) ℝ} (hBh : B.IsHermitian) (hBtr : B.trace = 0)
    (A : Matrix (Fin q) (Fin q) ℝ) :
    frobInner B A = frobInner B (traceFreePart A) := by
  unfold traceFreePart
  rw [frobInner_sub_right, frobInner_smul_right, frobInner_comm B 1, frobInner_one_left, hBtr,
    mul_zero, sub_zero, frobInner_comm B (symPart A), frobInner_symPart_left A B hBh,
    frobInner_comm]

private lemma frobNormSq_traceFreePart_le {q : ℕ} (hq : 0 < q) (A : Matrix (Fin q) (Fin q) ℝ) :
    frobNormSq (traceFreePart A) ≤ frobNormSq A := by
  rw [frobNormSq_traceFreePart_eq hq]
  have htr : 0 ≤ A.trace ^ 2 / (q : ℝ) := by positivity
  have hsym : frobNormSq (symPart A) ≤ frobNormSq A := by
    simp only [frobNormSq_eq_sum, symPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have hpt : ∀ a b : Fin q,
        ((1 / 2 : ℝ) * (A a b + A b a)) ^ 2 ≤ (A a b ^ 2 + A b a ^ 2) / 2 := fun a b => by
      nlinarith [sq_nonneg (A a b - A b a)]
    calc ∑ a : Fin q, ∑ b : Fin q, ((1 / 2 : ℝ) * (A a b + A b a)) ^ 2
        ≤ ∑ a : Fin q, ∑ b : Fin q, (A a b ^ 2 + A b a ^ 2) / 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = (∑ a : Fin q, ∑ b : Fin q, A a b ^ 2) / 2 +
          (∑ a : Fin q, ∑ b : Fin q, A b a ^ 2) / 2 := by
          simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      _ = ∑ a : Fin q, ∑ b : Fin q, A a b ^ 2 := by
          rw [Finset.sum_comm (f := fun a b => A b a ^ 2)]; ring
  linarith

/-- Second moment of `⟨T(d), A⟩` under `sphereMeasure p`:
    `∫ ⟨T(d), A⟩² dℙ_unif ≤ (2 / (q(q+2))) ‖A‖_F²` for ANY `A : Matrix (Fin q) (Fin q) ℝ`. -/
private lemma integral_frobInner_tracelessAtom_sq_le {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix (Fin q) (Fin q) ℝ) :
    (∫ d, frobInner (tracelessAtom Q d) A ∂(sphereMeasure p)) = 0 ∧
    (∫ d, frobInner (tracelessAtom Q d) A ^ 2 ∂(sphereMeasure p)) ≤
      2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hmp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  set B := traceFreePart A
  have hBh : B.IsHermitian := traceFreePart_isHermitian A
  have hBtr : B.trace = 0 := traceFreePart_trace hq0 A
  have hEq : ∀ d : Fin p → ℝ,
      frobInner (tracelessAtom Q d) A = projUnit Q d ⬝ᵥ B.mulVec (projUnit Q d) := fun d => by
    rw [frobInner_eq_traceFreePart_of_hermitian_traceless hq0 (tracelessAtom_isHermitian Q d)
      (tracelessAtom_trace hq1 Q d) A, frobInner_tracelessAtom hq1, hBtr, zero_div, sub_zero]
  have hmom := spherical_traceless_quad_moments hq hBh hBtr hBh hBtr
  constructor
  · simp_rw [hEq]
    have hcont : Continuous (fun y : Fin q → ℝ => y ⬝ᵥ B.mulVec y) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hmap := integral_map (μ := sphereMeasure p) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    unfold projUnit
    rw [← hmap, hmom.1]
  · simp_rw [hEq]
    have hcont : Continuous (fun y : Fin q → ℝ => (y ⬝ᵥ B.mulVec y) ^ 2) :=
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).pow 2
    have hmap := integral_map (μ := sphereMeasure p) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    unfold projUnit
    rw [← hmap, hmom.2.1]
    exact mul_le_mul_of_nonneg_left (frobNormSq_traceFreePart_le hq0 A) (by positivity)

/-- Bias bound `‖T̄‖_F² ≤ 8 p_τ / q²` (and hence `≤ 1` and `‖T̃(d)‖_F² ≤ 4`). -/
lemma frobNormSq_tracelessMean_le {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    frobNormSq (tracelessMean Q F) ≤ 8 * (1 - (sphereMeasure p F).toReal) / (q : ℝ) ^ 2 := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set A := tracelessMean Q F
  set f : (Fin p → ℝ) → ℝ := fun d => frobInner (tracelessAtom Q d) A
  have hf_meas : Measurable f := by
    unfold f; simp only [frobInner_eq_sum]
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (tracelessAtom_measurable Q a b).mul measurable_const
  have hf_bd : ∃ M : ℝ, ∀ d, |f d| ≤ M := by
    refine ⟨∑ a : Fin q, ∑ b : Fin q, 2 * |A a b|, fun d => ?_⟩
    unfold f; simp only [frobInner_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tracelessAtom_entry_abs_le hq1 Q d a b) (abs_nonneg _)
  obtain ⟨M, hM⟩ := hf_bd
  have hf_int : Integrable f (sphereMeasure p) :=
    (integrable_const M).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hM d)
  have hf2_int : Integrable (fun d => f d ^ 2) (sphereMeasure p) :=
    (integrable_const (M ^ 2)).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM d) 2)
  obtain ⟨hmean0, hsq_le⟩ := integral_frobInner_tracelessAtom_sq_le hq hqp hQ A
  have hshift := abs_integral_cond_sub_unif_le hF hpτ hf_int
  rw [hmean0, sub_zero, abs_zero, mul_zero, zero_add] at hshift
  obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hF.compl
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt_gen (μ := sphereMeasure p)
    (f := fun d => |f d|) (g := fun d => (Fᶜ).indicator (fun _ => (1 : ℝ)) d)
    (by convert hf2_int using 1; funext d; exact sq_abs _)
    hind_int
    (integrable_mul_of_sq (by simpa [Real.norm_eq_abs] using hf_meas.aestronglyMeasurable.norm)
      ((measurable_const.indicator hF.compl).aestronglyMeasurable)
      (by convert hf2_int using 1; funext d; exact sq_abs _) hind_int)
  have hnn_int : 0 ≤ ∫ d, |f d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) :=
    integral_nonneg fun d => mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [abs_of_nonneg hnn_int] at hcs
  simp_rw [sq_abs] at hcs
  rw [hind_eq, sphereMeasure_compl_toReal hF] at hcs
  have hfr_eq : frobNormSq A = ∫ d, f d ∂(condSphereMeasure p F) :=
    frobInner_tracelessMean_eq_integral hq1 Q F A
  have hle : frobNormSq A ≤
      2 * Real.sqrt (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A) *
        Real.sqrt (1 - (sphereMeasure p F).toReal) := by
    calc frobNormSq A = |∫ d, f d ∂(condSphereMeasure p F)| := by
          rw [← hfr_eq, abs_of_nonneg (frobNormSq_nonneg A)]
      _ ≤ 2 * ∫ d, |f d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) := hshift
      _ ≤ 2 * (Real.sqrt (∫ d, f d ^ 2 ∂(sphereMeasure p)) *
            Real.sqrt (1 - (sphereMeasure p F).toReal)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (Real.sqrt (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A) *
            Real.sqrt (1 - (sphereMeasure p F).toReal)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hpτ_nn : 0 ≤ 1 - (sphereMeasure p F).toReal := by
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; linarith
  have hsq_both := pow_le_pow_left₀ (frobNormSq_nonneg A) hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by have := frobNormSq_nonneg A; positivity),
    Real.sq_sqrt hpτ_nn] at hsq_both
  by_cases hA0 : frobNormSq A = 0
  · rw [hA0]; positivity
  · have hApos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm hA0)
    have hdiv : frobNormSq A ≤ 8 / ((q : ℝ) * ((q : ℝ) + 2)) * (1 - (sphereMeasure p F).toReal) := by
      have : frobNormSq A * frobNormSq A ≤
          (8 / ((q : ℝ) * ((q : ℝ) + 2)) * (1 - (sphereMeasure p F).toReal)) * frobNormSq A := by
        linarith [show 2 ^ 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A) *
          (1 - (sphereMeasure p F).toReal) =
          8 / ((q : ℝ) * ((q : ℝ) + 2)) * (1 - (sphereMeasure p F).toReal) * frobNormSq A by ring,
          sq (frobNormSq A)]
      exact le_of_mul_le_mul_right this hApos
    refine hdiv.trans ?_
    have hfrac : 8 / ((q : ℝ) * ((q : ℝ) + 2)) ≤ 8 / (q : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have := mul_le_mul_of_nonneg_right hfrac hpτ_nn
    linarith [show 8 / (q : ℝ) ^ 2 * (1 - (sphereMeasure p F).toReal) =
      8 * (1 - (sphereMeasure p F).toReal) / (q : ℝ) ^ 2 by ring]

private lemma frobNormSq_tracelessCentered_le_four {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) (d : Fin p → ℝ) :
    frobNormSq (tracelessCentered Q F d) ≤ 4 := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT1 : frobNormSq (tracelessAtom Q d) ≤ 1 := by
    rw [frobNormSq_tracelessAtom hq1]; linarith [show (0 : ℝ) ≤ 1 / q by positivity]
  have hTb : frobNormSq (tracelessMean Q F) ≤ 1 := by
    refine (frobNormSq_tracelessMean_le hq hqp hQ hF hpτ).trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  have hexp : frobNormSq (tracelessAtom Q d - tracelessMean Q F) ≤
      2 * frobNormSq (tracelessAtom Q d) + 2 * frobNormSq (tracelessMean Q F) := by
    simp only [frobNormSq_eq_sum, Matrix.sub_apply]
    calc ∑ a : Fin q, ∑ b : Fin q, (tracelessAtom Q d a b - tracelessMean Q F a b) ^ 2
        ≤ ∑ a : Fin q, ∑ b : Fin q, (2 * tracelessAtom Q d a b ^ 2 + 2 * tracelessMean Q F a b ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            nlinarith [sq_nonneg (tracelessAtom Q d a b + tracelessMean Q F a b)]
      _ = 2 * (∑ a : Fin q, ∑ b : Fin q, tracelessAtom Q d a b ^ 2) +
          2 * (∑ a : Fin q, ∑ b : Fin q, tracelessMean Q F a b ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact hexp.trans (by linarith)

/-! ## 2. Bias difference `E - Ẽ` -/

/-- Deterministic operator norm bound for the bias
    `‖E - Ẽ‖_op ≤ 4 √n ‖u‖₂ + n ‖T̄‖_F²` where `u_i = ⟨T̃_i, T̄⟩`. -/
lemma opNorm_errE_sub_errETilde_le {p q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (Q : Matrix (Fin p) (Fin q) ℝ) (F : Set (Fin p → ℝ)) (D : Fin n → Fin p → ℝ) :
    let u : Fin n → ℝ := fun i => frobInner (tracelessCentered Q F (D i)) (tracelessMean Q F)
    opNorm (errE (fun i => projUnit Q (D i)) - errETilde Q F D) ≤
      4 * Real.sqrt (n : ℝ) * euclidNorm u + (n : ℝ) * frobNormSq (tracelessMean Q F) := by
  intro u
  have hq0 : 0 < q := by omega
  have hn0 : 0 < n := by omega
  set A := errE (fun i => projUnit Q (D i)) - errETilde Q F D
  have hAh : A.IsHermitian := by
    refine (errE_isHermitian _).sub ?_
    ext i j
    simp only [Matrix.conjTranspose_apply, errETilde, Matrix.of_apply, star_trivial, eq_comm]
    split_ifs
    · rfl
    · exact frobInner_comm _ _
  have hentry : ∀ i j : Fin n,
      A i j = if i = j then 0 else u i + u j + frobNormSq (tracelessMean Q F) := by
    intro i j
    dsimp only [A]
    rw [Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      rw [errE_apply_diag (fun r => projUnit_mem_unitSphere hq0 Q (D r)), errETilde,
        Matrix.of_apply, if_pos rfl, if_pos rfl, sub_zero]
    · rw [errE_apply_offdiag _ hij, errETilde, Matrix.of_apply, if_neg hij, if_neg hij,
        ← frobInner_tracelessAtom_tracelessAtom hq]
      have hdecomp : ∀ r : Fin n, tracelessAtom Q (D r) =
          tracelessCentered Q F (D r) + tracelessMean Q F := fun r => by
        unfold tracelessCentered; abel
      rw [hdecomp i, hdecomp j, frobInner_add_left, frobInner_add_right, frobInner_add_right,
        frobInner_comm (tracelessMean Q F) (tracelessCentered Q F (D j))]
      unfold u frobNormSq; ring
  obtain ⟨v, hv, hveq⟩ := opNorm_isHermitian_attained hn0 hAh
  rw [← hveq]
  set c := frobNormSq (tracelessMean Q F)
  have hv1 : ∑ i : Fin n, v i ^ 2 = 1 := mem_unitSphere_iff.mp hv
  have hsum_v : |∑ i : Fin n, v i| ≤ Real.sqrt (n : ℝ) := by
    have hcs := abs_dotProduct_le_euclidNorm_mul v (fun _ : Fin n => (1 : ℝ))
    have h1 : euclidNorm (fun _ : Fin n => (1 : ℝ)) = Real.sqrt (n : ℝ) := by
      simp [euclidNorm, euclidNormSq]
    rw [hv, one_mul, h1] at hcs
    simpa [dotProduct] using hcs
  have hvu : |∑ i : Fin n, v i * u i| ≤ euclidNorm u := by
    have hcs := abs_dotProduct_le_euclidNorm_mul v u
    rw [hv, one_mul] at hcs
    exact hcs
  have hv2u : |∑ i : Fin n, v i ^ 2 * u i| ≤ euclidNorm u := by
    have hu_le : ∀ i : Fin n, |u i| ≤ euclidNorm u := fun i => by
      have hsq : u i ^ 2 ≤ euclidNormSq u :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← sq_abs, ← euclidNorm_sq] at hsq
      exact le_of_pow_le_pow_left₀ two_ne_zero (euclidNorm_nonneg u) hsq
    calc |∑ i : Fin n, v i ^ 2 * u i|
        ≤ ∑ i : Fin n, |v i ^ 2 * u i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, v i ^ 2 * |u i| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ i : Fin n, v i ^ 2 * euclidNorm u :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu_le i) (sq_nonneg _)
      _ = (∑ i : Fin n, v i ^ 2) * euclidNorm u := (Finset.sum_mul _ _ _).symm
      _ = euclidNorm u := by rw [hv1, one_mul]
  have hquad : v ⬝ᵥ A.mulVec v =
      2 * (∑ i : Fin n, v i * u i) * (∑ j : Fin n, v j) - 2 * (∑ i : Fin n, v i ^ 2 * u i) +
        c * ((∑ i : Fin n, v i) ^ 2 - 1) := by
    have h1 : v ⬝ᵥ A.mulVec v =
        ∑ i : Fin n, ∑ j : Fin n,
          (v i * v j * (u i + u j + c) - if i = j then v i * v j * (u i + u j + c) else 0) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hentry i j]; split_ifs <;> ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hA : ∑ i : Fin n, ∑ j : Fin n, v i * v j * (u i + u j + c) =
        2 * (∑ i : Fin n, v i * u i) * (∑ j : Fin n, v j) + c * (∑ i : Fin n, v i) ^ 2 := by
      have hexp : ∀ i j : Fin n, v i * v j * (u i + u j + c) =
          (v i * u i) * v j + v i * (v j * u j) + c * (v i * v j) := fun i j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hB : ∑ i : Fin n, v i * v i * (u i + u i + c) =
        2 * (∑ i : Fin n, v i ^ 2 * u i) + c := by
      have hexp : ∀ i : Fin n, v i * v i * (u i + u i + c) =
          2 * (v i ^ 2 * u i) + c * v i ^ 2 := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hv1, mul_one]
    rw [hA, hB]; ring
  rw [hquad]
  have hsn : 1 ≤ Real.sqrt (n : ℝ) := by
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact_mod_cast hn
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  have hc_nn : 0 ≤ c := frobNormSq_nonneg _
  have hsq_v : |(∑ i : Fin n, v i) ^ 2 - 1| ≤ (n : ℝ) := by
    have hle_n : (∑ i : Fin n, v i) ^ 2 ≤ (n : ℝ) := by
      rw [← sq_abs]
      calc |∑ i : Fin n, v i| ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hsum_v 2
        _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_le]; constructor <;> linarith [sq_nonneg (∑ i : Fin n, v i)]
  calc |2 * (∑ i : Fin n, v i * u i) * (∑ j : Fin n, v j) - 2 * (∑ i : Fin n, v i ^ 2 * u i) +
          c * ((∑ i : Fin n, v i) ^ 2 - 1)|
      ≤ |2 * (∑ i : Fin n, v i * u i) * (∑ j : Fin n, v j)| +
          |2 * (∑ i : Fin n, v i ^ 2 * u i)| +
          |c * ((∑ i : Fin n, v i) ^ 2 - 1)| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * euclidNorm u * Real.sqrt (n : ℝ) + 2 * euclidNorm u + c * (n : ℝ) := by
          have h1 : |2 * (∑ i : Fin n, v i * u i) * (∑ j : Fin n, v j)| ≤
              2 * euclidNorm u * Real.sqrt (n : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hvu (by norm_num)) hsum_v (abs_nonneg _)
              (mul_nonneg (by norm_num) (euclidNorm_nonneg u))
          have h2 : |2 * (∑ i : Fin n, v i ^ 2 * u i)| ≤ 2 * euclidNorm u := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left hv2u (by norm_num)
          have h3 : |c * ((∑ i : Fin n, v i) ^ 2 - 1)| ≤ c * (n : ℝ) := by
            rw [abs_mul, abs_of_nonneg hc_nn]
            exact mul_le_mul_of_nonneg_left hsq_v hc_nn
          linarith
    _ ≤ 4 * Real.sqrt (n : ℝ) * euclidNorm u + (n : ℝ) * c := by
          nlinarith [euclidNorm_nonneg u]

/-- Probability bound on `‖E - Ẽ‖_op` via Markov on `‖u‖₂²`:
    `Pr_cond(‖E - Ẽ‖_op > 24 p^{1/4} n √p_τ / q² + 9 n p_τ / q²) ≤ p^{-1/2}`. -/
lemma condAtomsMeasure_errE_sub_errETilde_tail {p q n : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (hqp : q ≤ p)
    (hn : 1 ≤ n) {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    let pτ := 1 - (sphereMeasure p F).toReal
    condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
            9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 <
            opNorm (errE (fun i => projUnit Q (D i)) - errETilde Q F D)} ≤
      ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
  intro pτ
  have hp0 : 0 < p := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpτ_nn : 0 ≤ pτ := by
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; dsimp only [pτ]; linarith
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  let u1 : (Fin p → ℝ) → ℝ := fun d => frobInner (tracelessCentered Q F d) (tracelessMean Q F)
  have hu1_meas : Measurable u1 := by
    unfold u1; simp only [frobInner_eq_sum, tracelessCentered, Matrix.sub_apply]
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      ((tracelessAtom_measurable Q a b).sub measurable_const).mul measurable_const
  -- Bound `𝔼_cond[u₁²] ≤ 36 p_τ / q⁴`
  have hu1_sq_le : (∫ d, u1 d ^ 2 ∂(condSphereMeasure p F)) ≤ 36 * pτ / (q : ℝ) ^ 4 := by
    set A := tracelessMean Q F
    have hTbar_le := frobNormSq_tracelessMean_le hq hqp hQ hF hpτ
    have hraw_eq : ∀ d, u1 d = frobInner (tracelessAtom Q d) A - frobNormSq A := fun d => by
      unfold u1 tracelessCentered frobNormSq; rw [frobInner_sub_left]
    have hu1_bd : ∃ M : ℝ, ∀ d, |frobInner (tracelessAtom Q d) A| ≤ M := by
      refine ⟨∑ a : Fin q, ∑ b : Fin q, 2 * |A a b|, fun d => ?_⟩
      simp only [frobInner_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tracelessAtom_entry_abs_le hq1 Q d a b) (abs_nonneg _)
    obtain ⟨M, hM⟩ := hu1_bd
    have hraw_meas : Measurable (fun d => frobInner (tracelessAtom Q d) A) := by
      simp only [frobInner_eq_sum]
      exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (tracelessAtom_measurable Q a b).mul measurable_const
    have hraw_int : Integrable (fun d => frobInner (tracelessAtom Q d) A) (condSphereMeasure p F) :=
      (integrable_const M).mono' hraw_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hM d)
    have hraw2_int_u : Integrable (fun d => frobInner (tracelessAtom Q d) A ^ 2) (sphereMeasure p) :=
      (integrable_const (M ^ 2)).mono' (hraw_meas.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM d) 2)
    have hraw2_int_c : Integrable (fun d => frobInner (tracelessAtom Q d) A ^ 2) (condSphereMeasure p F) :=
      integrable_condSphereMeasure_of_integrable hpτ hraw2_int_u
    have hmean_eq : (∫ d, frobInner (tracelessAtom Q d) A ∂(condSphereMeasure p F)) = frobNormSq A :=
      (frobInner_tracelessMean_eq_integral hq1 Q F A).symm
    have hvar_le : (∫ d, u1 d ^ 2 ∂(condSphereMeasure p F)) ≤
        ∫ d, frobInner (tracelessAtom Q d) A ^ 2 ∂(condSphereMeasure p F) := by
      have heq : (fun d => u1 d ^ 2) = fun d =>
          (frobInner (tracelessAtom Q d) A ^ 2 + (-2 * frobNormSq A) * frobInner (tracelessAtom Q d) A) +
            frobNormSq A ^ 2 := by funext d; rw [hraw_eq d]; ring
      have h12 : Integrable (fun d => frobInner (tracelessAtom Q d) A ^ 2 +
          (-2 * frobNormSq A) * frobInner (tracelessAtom Q d) A) (condSphereMeasure p F) :=
        hraw2_int_c.add (hraw_int.const_mul _)
      rw [heq, integral_add h12 (integrable_const _), integral_add hraw2_int_c (hraw_int.const_mul _),
        integral_const_mul, hmean_eq, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg (frobNormSq A)]
    have h2u := (integral_frobInner_tracelessAtom_sq_le hq hqp hQ A).2
    calc ∫ d, u1 d ^ 2 ∂(condSphereMeasure p F)
        ≤ ∫ d, frobInner (tracelessAtom Q d) A ^ 2 ∂(condSphereMeasure p F) := hvar_le
      _ ≤ 2 * ∫ d, frobInner (tracelessAtom Q d) A ^ 2 ∂(sphereMeasure p) :=
          integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => sq_nonneg _)
            (fun _ _ => le_rfl) (fun _ => sq_nonneg _) hraw2_int_u
      _ ≤ 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A) :=
          mul_le_mul_of_nonneg_left h2u (by norm_num)
      _ ≤ 4 / (q : ℝ) ^ 2 * (9 * pτ / (q : ℝ) ^ 2) := by
          have hTbar_le9 : frobNormSq A ≤ 9 * pτ / (q : ℝ) ^ 2 :=
            hTbar_le.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
          have hfrac : 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2))) ≤ 4 / (q : ℝ) ^ 2 := by
            rw [show 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2))) = 4 / ((q : ℝ) * ((q : ℝ) + 2)) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h1 := mul_le_mul hfrac hTbar_le9 (frobNormSq_nonneg A) (by positivity)
          linarith [show 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A) =
            2 * (2 / ((q : ℝ) * ((q : ℝ) + 2))) * frobNormSq A by ring]
      _ = 36 * pτ / (q : ℝ) ^ 4 := by ring
  -- Apply Markov to `∑_i u₁(D i)²` at threshold `36 p^{1/2} n p_τ / q⁴`
  by_cases hpτ0 : pτ = 0
  · have hTbar0 : frobNormSq (tracelessMean Q F) = 0 := by
      have h1 := frobNormSq_tracelessMean_le hq hqp hQ hF hpτ
      have hpτ' : 1 - (sphereMeasure p F).toReal = 0 := hpτ0
      rw [hpτ', mul_zero, zero_div] at h1
      exact le_antisymm h1 (frobNormSq_nonneg _)
    have hTb_eq0 : tracelessMean Q F = 0 := frobNormSq_eq_zero.mp hTbar0
    have hempty : {D : Fin n → Fin p → ℝ |
        24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
          9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 <
          opNorm (errE (fun i => projUnit Q (D i)) - errETilde Q F D)} = ∅ := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hbd := opNorm_errE_sub_errETilde_le hq1 hn Q F D
      dsimp only at hbd
      have hu0 : euclidNorm (fun i => frobInner (tracelessCentered Q F (D i)) (tracelessMean Q F)) = 0 := by
        rw [euclidNorm_eq_zero]; ext i; simp [hTb_eq0, frobInner]
      rw [hu0, hTbar0, mul_zero, mul_zero, add_zero] at hbd
      have hrhs : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
          9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 = 0 := by simp [hpτ0]
      linarith
    rw [hempty, measure_empty]; exact zero_le'
  have hpτ_pos : 0 < pτ := lt_of_le_of_ne hpτ_nn (Ne.symm hpτ0)
  let thr : ℝ := 36 * (p : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * pτ / (q : ℝ) ^ 4
  have hthr_pos : 0 < thr := by dsimp only [thr]; positivity
  have hsub : {D : Fin n → Fin p → ℝ |
      24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
        9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 <
        opNorm (errE (fun i => projUnit Q (D i)) - errETilde Q F D)} ⊆
      {D : Fin n → Fin p → ℝ | ENNReal.ofReal thr ≤
        ENNReal.ofReal (∑ i : Fin n, u1 (D i) ^ 2)} := by
    intro D hD
    have hD' : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
        9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 <
        opNorm (errE (fun i => projUnit Q (D i)) - errETilde Q F D) := hD
    have hdet := opNorm_errE_sub_errETilde_le hq1 hn Q F D
    have hTbar_le := frobNormSq_tracelessMean_le hq hqp hQ hF hpτ
    have hterm2 : (n : ℝ) * frobNormSq (tracelessMean Q F) ≤ 9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 := by
      have hTbar_le9 : frobNormSq (tracelessMean Q F) ≤ 9 * pτ / (q : ℝ) ^ 2 :=
        hTbar_le.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have := mul_le_mul_of_nonneg_left hTbar_le9 (Nat.cast_nonneg n)
      linarith [show (n : ℝ) * (9 * pτ / (q : ℝ) ^ 2) = 9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 by ring]
    have hu_gt : 6 * (p : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 <
        euclidNorm (fun i => u1 (D i)) := by
      have h1 : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 <
          4 * Real.sqrt (n : ℝ) * euclidNorm (fun i => u1 (D i)) := by linarith
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hrew : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 =
          4 * Real.sqrt (n : ℝ) * (6 * (p : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2) := by
        calc 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2
            = 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt pτ / (q : ℝ) ^ 2 := by
              rw [hnsq]
          _ = _ := by ring
      rw [hrew] at h1
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (by positivity) hu_gt.le 2
    rw [euclidNorm_sq] at hsq
    refine le_trans ?_ hsq
    dsimp only [thr]
    have hp14 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
    rw [div_pow, mul_pow, mul_pow, mul_pow, hp14, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt hpτ_nn]
    ring_nf; exact le_rfl
  have hsum_meas : Measurable (fun D : Fin n → Fin p → ℝ =>
      ENNReal.ofReal (∑ i : Fin n, u1 (D i) ^ 2)) :=
    (Finset.measurable_sum _ fun i _ => (hu1_meas.comp (measurable_pi_apply i)).pow_const 2).ennreal_ofReal
  have hu1_sq_int : Integrable (fun d => u1 d ^ 2) (condSphereMeasure p F) := by
    refine (integrable_const (4 : ℝ)).mono' (hu1_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs : u1 d ^ 2 ≤ frobNormSq (tracelessCentered Q F d) * frobNormSq (tracelessMean Q F) := by
      have h1 : |frobInner (tracelessCentered Q F d) (tracelessMean Q F)| ≤
          Real.sqrt (frobNormSq (tracelessCentered Q F d)) * Real.sqrt (frobNormSq (tracelessMean Q F)) := by
        have h := abs_dotProduct_le_euclidNorm_mul
          (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
          (fun r : Fin (q * q) => tracelessMean Q F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
        have hdot := vec_frobInner (tracelessCentered Q F d) (tracelessMean Q F)
        have hn1 : euclidNorm (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) =
            Real.sqrt (frobNormSq (tracelessCentered Q F d)) := by
          unfold euclidNorm; rw [vec_euclidNormSq]
        have hn2 : euclidNorm (fun r : Fin (q * q) => tracelessMean Q F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) =
            Real.sqrt (frobNormSq (tracelessMean Q F)) := by
          unfold euclidNorm; rw [vec_euclidNormSq]
        rwa [hdot, hn1, hn2] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
    have hTc := frobNormSq_tracelessCentered_le_four hq hqp hQ hF hpτ d
    have hTb : frobNormSq (tracelessMean Q F) ≤ 1 := by
      refine (frobNormSq_tracelessMean_le hq hqp hQ hF hpτ).trans ?_
      rw [div_le_one (by positivity)]; nlinarith
    exact hcs.trans (by nlinarith [frobNormSq_nonneg (tracelessMean Q F)])
  have hsum_int : Integrable (fun D : Fin n → Fin p → ℝ => ∑ i : Fin n, u1 (D i) ^ 2)
      (condAtomsMeasure p n F) :=
    integrable_finset_sum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) i).integrable_comp_of_integrable hu1_sq_int
  have hlint_eq : (∫⁻ D, ENNReal.ofReal (∑ i : Fin n, u1 (D i) ^ 2) ∂(condAtomsMeasure p n F)) =
      ENNReal.ofReal ((n : ℝ) * ∫ d, u1 d ^ 2 ∂(condSphereMeasure p F)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum_eq : (∫ D, ∑ i : Fin n, u1 (D i) ^ 2 ∂(condAtomsMeasure p n F)) =
        ∑ i : Fin n, ∫ D, u1 (D i) ^ 2 ∂(condAtomsMeasure p n F) :=
      integral_finset_sum _ fun i _ =>
        (measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) i).integrable_comp_of_integrable hu1_sq_int
    rw [hsum_eq]
    have hterm : ∀ i : Fin n, (∫ D, u1 (D i) ^ 2 ∂(condAtomsMeasure p n F)) =
        ∫ d, u1 d ^ 2 ∂(condSphereMeasure p F) := fun i => by
      have hev := measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) i
      have hmap := integral_map (μ := condAtomsMeasure p n F) (f := fun d => u1 d ^ 2)
        hev.measurable.aemeasurable (hu1_meas.pow_const 2).aestronglyMeasurable
      unfold condAtomsMeasure at hmap; rw [hev.map_eq] at hmap; exact hmap.symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := condAtomsMeasure p n F) hsum_meas.aemeasurable
    (ENNReal.ofReal thr)
  have hmul : ENNReal.ofReal thr * condAtomsMeasure p n F _ ≤
      ENNReal.ofReal ((n : ℝ) * (36 * pτ / (q : ℝ) ^ 4)) :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((hlint_eq ▸ hmarkov).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hu1_sq_le (Nat.cast_nonneg n))))
  calc condAtomsMeasure p n F _
      = ENNReal.ofReal thr⁻¹ * (ENNReal.ofReal thr * condAtomsMeasure p n F _) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hthr_pos),
            ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal thr⁻¹ * ENNReal.ofReal ((n : ℝ) * (36 * pτ / (q : ℝ) ^ 4)) :=
          mul_le_mul_right hmul _
    _ = ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [thr]
          have hp12 : (p : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
          have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hq0' : (q : ℝ) ≠ 0 := by linarith
          field_simp [hp12, hn0', hq0', ne_of_gt hpτ_pos]

/-! ## 3. Fourth-moment trace bound for `Ẽ` via `covMatTilde` -/

/-- `covMatTilde` is symmetric with all Rayleigh quotients in `[0, 4 / q²]`. -/
private lemma covMatTilde_props {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    (covMatTilde Q F).IsHermitian ∧
    (∀ w : Fin (q * q) → ℝ,
      0 ≤ w ⬝ᵥ (covMatTilde Q F).mulVec w ∧
      w ⬝ᵥ (covMatTilde Q F).mulVec w ≤ 4 / (q : ℝ) ^ 2 * euclidNormSq w) ∧
    (covMatTilde Q F * covMatTilde Q F * covMatTilde Q F * covMatTilde Q F).trace ≤
      256 / (q : ℝ) ^ 6 := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hC_herm : (covMatTilde Q F).IsHermitian := by
    ext r s
    simp only [Matrix.conjTranspose_apply, covMatTilde, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (Filter.Eventually.of_forall fun d => mul_comm _ _)
  have hquad : ∀ w : Fin (q * q) → ℝ,
      0 ≤ w ⬝ᵥ (covMatTilde Q F).mulVec w ∧
      w ⬝ᵥ (covMatTilde Q F).mulVec w ≤ 4 / (q : ℝ) ^ 2 * euclidNormSq w := by
    intro w
    let A : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a b => w (finProdFinEquiv (a, b))
    have hA_fr : frobNormSq A = euclidNormSq w := by
      rw [frobNormSq_eq_sum, euclidNormSq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      rfl
    have hTc_bd : ∀ d a b, |tracelessCentered Q F d a b| ≤ 2 := fun d a b => by
      have hsq : tracelessCentered Q F d a b ^ 2 ≤ 4 := by
        have h1 : tracelessCentered Q F d a b ^ 2 ≤ frobNormSq (tracelessCentered Q F d) := by
          rw [frobNormSq_eq_sum]
          exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
        exact h1.trans (frobNormSq_tracelessCentered_le_four hq hqp hQ hF hpτ d)
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg (tracelessCentered Q F d a b)]
    have hTc_meas : ∀ a b, Measurable (fun d => tracelessCentered Q F d a b) := fun a b =>
      (tracelessAtom_measurable Q a b).sub measurable_const
    have hint_rs : ∀ r s : Fin (q * q),
        Integrable (fun d => w r * (tracelessCentered Q F d (finProdFinEquiv.symm r).1
          (finProdFinEquiv.symm r).2 * tracelessCentered Q F d (finProdFinEquiv.symm s).1
          (finProdFinEquiv.symm s).2) * w s) (condSphereMeasure p F) := fun r s =>
      (integrable_const (|w r| * 4 * |w s|)).mono'
        ((measurable_const.mul ((hTc_meas _ _).mul (hTc_meas _ _))).mul measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have h1 := hTc_bd d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
          have h2 := hTc_bd d (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
          have h12 : |tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2| *
              |tracelessCentered Q F d (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2| ≤ 4 := by
            nlinarith [abs_nonneg (tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2),
              abs_nonneg (tracelessCentered Q F d (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h12 (abs_nonneg (w r))) (abs_nonneg (w s)))
    have hquad_eq : w ⬝ᵥ (covMatTilde Q F).mulVec w =
        ∫ d, frobInner (tracelessCentered Q F d) A ^ 2 ∂(condSphereMeasure p F) := by
      have h1 : w ⬝ᵥ (covMatTilde Q F).mulVec w =
          ∑ r : Fin (q * q), ∑ s : Fin (q * q),
            ∫ d, w r * (tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
              tracelessCentered Q F d (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) * w s
              ∂(condSphereMeasure p F) := by
        simp only [dotProduct, Matrix.mulVec, covMatTilde, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
      have hinner : ∀ r : Fin (q * q),
          ∑ s : Fin (q * q),
            ∫ d, w r * (tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
              tracelessCentered Q F d (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) * w s
              ∂(condSphereMeasure p F) =
            ∫ d, ∑ s : Fin (q * q),
              w r * (tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
                tracelessCentered Q F d (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) * w s
              ∂(condSphereMeasure p F) := fun r =>
        (integral_finset_sum _ fun s _ => hint_rs r s).symm
      rw [h1]
      simp_rw [hinner]
      rw [← integral_finset_sum _ fun r _ => integrable_finset_sum _ fun s _ => hint_rs r s]
      refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
      have hfrob : frobInner (tracelessCentered Q F d) A =
          ∑ r : Fin (q * q), w r * tracelessCentered Q F d (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2 := by
        rw [← vec_frobInner (tracelessCentered Q F d) A, dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [A, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]; ring
      dsimp only
      rw [hfrob, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hquad_eq]
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    -- Variance ≤ second moment: `𝔼_cond[⟨T̃, A⟩²] ≤ 𝔼_cond[⟨T, A⟩²] ≤ 2 𝔼_unif[⟨T, A⟩²] ≤ (4/q²) ‖A‖_F²`
    set fA : (Fin p → ℝ) → ℝ := fun d => frobInner (tracelessAtom Q d) A
    have hfA_meas : Measurable fA := by
      unfold fA; simp only [frobInner_eq_sum]
      exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (tracelessAtom_measurable Q a b).mul measurable_const
    have hfA_bd : ∃ M : ℝ, ∀ d, |fA d| ≤ M := by
      refine ⟨∑ a : Fin q, ∑ b : Fin q, 2 * |A a b|, fun d => ?_⟩
      unfold fA; simp only [frobInner_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tracelessAtom_entry_abs_le hq1 Q d a b) (abs_nonneg _)
    obtain ⟨M, hM⟩ := hfA_bd
    have hfA_int_c : Integrable fA (condSphereMeasure p F) :=
      (integrable_const M).mono' hfA_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hM d)
    have hfA2_int_u : Integrable (fun d => fA d ^ 2) (sphereMeasure p) :=
      (integrable_const (M ^ 2)).mono' (hfA_meas.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM d) 2)
    have hfA2_int_c : Integrable (fun d => fA d ^ 2) (condSphereMeasure p F) :=
      integrable_condSphereMeasure_of_integrable hpτ hfA2_int_u
    set mA : ℝ := frobInner (tracelessMean Q F) A
    have hmean_eq : (∫ d, fA d ∂(condSphereMeasure p F)) = mA :=
      (frobInner_tracelessMean_eq_integral hq1 Q F A).symm
    have hvar_le : (∫ d, frobInner (tracelessCentered Q F d) A ^ 2 ∂(condSphereMeasure p F)) ≤
        ∫ d, fA d ^ 2 ∂(condSphereMeasure p F) := by
      have heq : (fun d => frobInner (tracelessCentered Q F d) A ^ 2) =
          fun d => (fA d ^ 2 + (-2 * mA) * fA d) + mA ^ 2 := by
        funext d; unfold tracelessCentered fA mA; rw [frobInner_sub_left]; ring
      have h12 : Integrable (fun d => fA d ^ 2 + (-2 * mA) * fA d) (condSphereMeasure p F) :=
        hfA2_int_c.add (hfA_int_c.const_mul _)
      rw [heq, integral_add h12 (integrable_const _), integral_add hfA2_int_c (hfA_int_c.const_mul _),
        integral_const_mul, hmean_eq, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg mA]
    have h2u := (integral_frobInner_tracelessAtom_sq_le hq hqp hQ A).2
    calc ∫ d, frobInner (tracelessCentered Q F d) A ^ 2 ∂(condSphereMeasure p F)
        ≤ ∫ d, fA d ^ 2 ∂(condSphereMeasure p F) := hvar_le
      _ ≤ 2 * ∫ d, fA d ^ 2 ∂(sphereMeasure p) :=
          integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => sq_nonneg _)
            (fun _ _ => le_rfl) (fun _ => sq_nonneg _) hfA2_int_u
      _ ≤ 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq A) :=
          mul_le_mul_of_nonneg_left h2u (by norm_num)
      _ ≤ 4 / (q : ℝ) ^ 2 * euclidNormSq w := by
          rw [hA_fr]
          have hfrac : 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2))) ≤ 4 / (q : ℝ) ^ 2 := by
            rw [show 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2))) = 4 / ((q : ℝ) * ((q : ℝ) + 2)) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have := mul_le_mul_of_nonneg_right hfrac (euclidNormSq_nonneg w)
          linarith [show 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * euclidNormSq w) =
            2 * (2 / ((q : ℝ) * ((q : ℝ) + 2))) * euclidNormSq w by ring]
  refine ⟨hC_herm, hquad, ?_⟩
  obtain ⟨U, μ, hUTU, hUUT, hspec⟩ := isHermitian_spectral_decomp hC_herm
  have hdiag4 : covMatTilde Q F * covMatTilde Q F * covMatTilde Q F * covMatTilde Q F =
      U * Matrix.diagonal (fun r => μ r ^ 4) * Uᵀ := by
    have hmul : ∀ a b : Fin (q * q) → ℝ,
        (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ) =
          U * Matrix.diagonal (fun r => a r * b r) * Uᵀ := fun a b => by
      calc (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ)
          = U * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᵀ := by
            rw [hUTU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal a) (Matrix.diagonal b)]
        _ = U * Matrix.diagonal (fun r => a r * b r) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]
    have hC2 : covMatTilde Q F * covMatTilde Q F = U * Matrix.diagonal (fun r => μ r * μ r) * Uᵀ := by
      rw [hspec]; exact hmul μ μ
    calc _ = (covMatTilde Q F * covMatTilde Q F) * (covMatTilde Q F * covMatTilde Q F) := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun r => (μ r * μ r) * (μ r * μ r)) * Uᵀ := by rw [hC2]; exact hmul _ _
      _ = U * Matrix.diagonal (fun r => μ r ^ 4) * Uᵀ := by congr 2; ext r; ring
  have htr : (covMatTilde Q F * covMatTilde Q F * covMatTilde Q F * covMatTilde Q F).trace =
      ∑ r : Fin (q * q), μ r ^ 4 := by
    rw [hdiag4, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr]
  have hμ_bd : ∀ r : Fin (q * q), 0 ≤ μ r ∧ μ r ≤ 4 / (q : ℝ) ^ 2 := fun r => by
    let v : Fin (q * q) → ℝ := U.mulVec (Pi.single r 1)
    have hv1 : euclidNormSq v = 1 := by
      dsimp only [v]; rw [euclidNormSq_mulVec_orth hUTU, euclidNormSq_piSingle_one]
    have hqv : v ⬝ᵥ (covMatTilde Q F).mulVec v = μ r := by
      dsimp only [v]; rw [hspec]
      calc U.mulVec (Pi.single r 1) ⬝ᵥ (U * Matrix.diagonal μ * Uᵀ).mulVec (U.mulVec (Pi.single r 1))
          = U.mulVec (Pi.single r 1) ⬝ᵥ ((U * Matrix.diagonal μ * Uᵀ) * U).mulVec (Pi.single r 1) := by
              rw [Matrix.mulVec_mulVec]
        _ = U.mulVec (Pi.single r 1) ⬝ᵥ (U * Matrix.diagonal μ).mulVec (Pi.single r 1) := by
              rw [Matrix.mul_assoc (U * Matrix.diagonal μ) Uᵀ U, hUTU, Matrix.mul_one]
        _ = (Pi.single r (1 : ℝ) ᵥ* Uᵀ) ⬝ᵥ (U * Matrix.diagonal μ).mulVec (Pi.single r 1) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = Pi.single r (1 : ℝ) ⬝ᵥ (Uᵀ * (U * Matrix.diagonal μ)).mulVec (Pi.single r 1) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = Pi.single r (1 : ℝ) ⬝ᵥ (Matrix.diagonal μ).mulVec (Pi.single r 1) := by
              rw [← Matrix.mul_assoc, hUTU, Matrix.one_mul]
        _ = μ r := by
              rw [single_dotProduct, one_mul, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one]
    have hq_v := hquad v
    rw [hqv, hv1, mul_one] at hq_v
    exact hq_v
  calc ∑ r : Fin (q * q), μ r ^ 4
      ≤ ∑ _r : Fin (q * q), (4 / (q : ℝ) ^ 2) ^ 4 :=
        Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (hμ_bd r).1 (hμ_bd r).2 4
    _ = ((q * q : ℕ) : ℝ) * (4 / (q : ℝ) ^ 2) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 256 / (q : ℝ) ^ 6 := by
        push_cast; field_simp [ne_of_gt (by positivity : (0 : ℝ) < q)]; ring

/-- Product of independent single-coordinate functions on `Measure.pi` integrates to the product
    of integrals (for 2, 3, or 4 distinct indices). -/
private lemma integral_pi_distinct2 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫ D, f (D i) * g (D j) ∂(Measure.pi fun _ : Fin n => ν)) =
      (∫ x, f x ∂ν) * (∫ x, g x ∂ν) := by
  have hind : iIndepFun (fun (r : Fin n) (D : Fin n → α) => D r) (Measure.pi fun _ : Fin n => ν) :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)
  have hfg : IndepFun (fun D : Fin n → α => f (D i)) (fun D : Fin n → α => g (D j))
      (Measure.pi fun _ : Fin n => ν) :=
    (hind.indepFun hij).comp hf hg
  rw [hfg.integral_fun_mul_eq_mul_integral
    (hf.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hg.comp (measurable_pi_apply j)).aestronglyMeasurable]
  have hev : ∀ (r : Fin n) (h : α → ℝ), Measurable h →
      (∫ D, h (D r) ∂(Measure.pi fun _ : Fin n => ν)) = ∫ x, h x ∂ν := fun r h hh => by
    have hm := measurePreserving_eval (fun _ : Fin n => ν) r
    have hmap := integral_map (μ := Measure.pi fun _ : Fin n => ν) (f := h)
      hm.measurable.aemeasurable hh.aestronglyMeasurable
    rw [hm.map_eq] at hmap; exact hmap.symm
  rw [hev i f hf, hev j g hg]

private lemma integral_pi_distinct3 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫ D, f (D i) * g (D j) * h (D k) ∂(Measure.pi fun _ : Fin n => ν)) =
      (∫ x, f x ∂ν) * (∫ x, g x ∂ν) * (∫ x, h x ∂ν) := by
  have hind : iIndepFun (fun (r : Fin n) (D : Fin n → α) => D r) (Measure.pi fun _ : Fin n => ν) :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)
  have h12_3 : IndepFun (fun D : Fin n → α => f (D i) * g (D j)) (fun D : Fin n → α => h (D k))
      (Measure.pi fun _ : Fin n => ν) := by
    have hdisj : Disjoint ({i, j} : Finset (Fin n)) ({k} : Finset (Fin n)) := by
      simp [Finset.disjoint_singleton_right, hik.symm, hjk.symm]
    have hfi := hind.indepFun_finset ({i, j} : Finset (Fin n)) ({k} : Finset (Fin n)) hdisj
      (fun _ => measurable_pi_apply _)
    let φ₁ : (∀ r : ({i, j} : Finset (Fin n)), α) → ℝ := fun x =>
      f (x ⟨i, by simp⟩) * g (x ⟨j, by simp⟩)
    let φ₂ : (∀ r : ({k} : Finset (Fin n)), α) → ℝ := fun x => h (x ⟨k, by simp⟩)
    have hφ₁ : Measurable φ₁ :=
      (hf.comp (measurable_pi_apply _)).mul (hg.comp (measurable_pi_apply _))
    have hφ₂ : Measurable φ₂ := hh.comp (measurable_pi_apply _)
    exact hfi.comp hφ₁ hφ₂
  rw [h12_3.integral_fun_mul_eq_mul_integral
    ((hf.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))).aestronglyMeasurable
    (hh.comp (measurable_pi_apply k)).aestronglyMeasurable,
    integral_pi_distinct2 hij hf hg]
  congr 1
  have hm := measurePreserving_eval (fun _ : Fin n => ν) k
  have hmap := integral_map (μ := Measure.pi fun _ : Fin n => ν) (f := h)
    hm.measurable.aemeasurable hh.aestronglyMeasurable
  rw [hm.map_eq] at hmap; exact hmap.symm

private lemma integral_pi_distinct4 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {f g h u : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hu : Measurable u) :
    (∫ D, f (D i) * g (D j) * h (D k) * u (D l) ∂(Measure.pi fun _ : Fin n => ν)) =
      (∫ x, f x ∂ν) * (∫ x, g x ∂ν) * (∫ x, h x ∂ν) * (∫ x, u x ∂ν) := by
  have hind : iIndepFun (fun (r : Fin n) (D : Fin n → α) => D r) (Measure.pi fun _ : Fin n => ν) :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)
  have h123_4 : IndepFun (fun D : Fin n → α => f (D i) * g (D j) * h (D k))
      (fun D : Fin n → α => u (D l)) (Measure.pi fun _ : Fin n => ν) := by
    have hdisj : Disjoint ({i, j, k} : Finset (Fin n)) ({l} : Finset (Fin n)) := by
      simp [Finset.disjoint_singleton_right, hil.symm, hjl.symm, hkl.symm]
    have hfi := hind.indepFun_finset ({i, j, k} : Finset (Fin n)) ({l} : Finset (Fin n)) hdisj
      (fun _ => measurable_pi_apply _)
    let φ₁ : (∀ r : ({i, j, k} : Finset (Fin n)), α) → ℝ := fun x =>
      f (x ⟨i, by simp⟩) * g (x ⟨j, by simp⟩) * h (x ⟨k, by simp⟩)
    let φ₂ : (∀ r : ({l} : Finset (Fin n)), α) → ℝ := fun x => u (x ⟨l, by simp⟩)
    have hφ₁ : Measurable φ₁ :=
      ((hf.comp (measurable_pi_apply _)).mul (hg.comp (measurable_pi_apply _))).mul
        (hh.comp (measurable_pi_apply _))
    have hφ₂ : Measurable φ₂ := hu.comp (measurable_pi_apply _)
    exact hfi.comp hφ₁ hφ₂
  rw [h123_4.integral_fun_mul_eq_mul_integral
    (((hf.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))).mul
      (hh.comp (measurable_pi_apply k))).aestronglyMeasurable
    (hu.comp (measurable_pi_apply l)).aestronglyMeasurable,
    integral_pi_distinct3 hij hik hjk hf hg hh]
  congr 1
  have hm := measurePreserving_eval (fun _ : Fin n => ν) l
  have hmap := integral_map (μ := Measure.pi fun _ : Fin n => ν) (f := u)
    hm.measurable.aemeasurable hu.aestronglyMeasurable
  rw [hm.map_eq] at hmap; exact hmap.symm

/-- Case 2 (two distinct indices `i ≠ j`): `𝔼_cond[Ẽ_{ij}⁴] ≤ 60000 / q⁴`. -/
private lemma integral_errETilde_pair_pow_four {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    (∫ x : (Fin p → ℝ) × (Fin p → ℝ),
        frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4
        ∂((condSphereMeasure p F).prod (condSphereMeasure p F))) ≤
      60000 / (q : ℝ) ^ 4 := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hfourth_A : ∀ A : Matrix (Fin q) (Fin q) ℝ, A.IsHermitian → A.trace = 0 →
      frobNormSq A ≤ 1 →
      (∫ d, frobInner (tracelessAtom Q d) A ^ 4 ∂(condSphereMeasure p F)) ≤ 120 / (q : ℝ) ^ 4 := by
    intro A hAh hAtr hAfr
    have hmp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
    have heq : ∀ d, frobInner (tracelessAtom Q d) A = projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d) := fun d => by
      rw [frobInner_tracelessAtom hq1, hAtr, zero_div, sub_zero]
    simp_rw [heq]
    have hcont : Continuous (fun y : Fin q → ℝ => (y ⬝ᵥ A.mulVec y) ^ 4) :=
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).pow 4
    have hbd_u : Integrable (fun d => (projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d)) ^ 4) (sphereMeasure p) := by
      refine (integrable_const ((opNorm A) ^ 4)).mono'
        (hcont.measurable.comp hmp.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := abs_quadForm_le_opNorm A (projUnit Q d)
      rw [mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d), mul_one] at h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 4
      rwa [show |projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d)| ^ 4 =
        (projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d)) ^ 4 by
          have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
          rw [this, sq_abs]; ring] at hsq
    have hmap := integral_map (μ := sphereMeasure p) hmp.measurable.aemeasurable hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    have hmom := (spherical_traceless_quad_moments hq hAh hAtr hAh hAtr).2.2.1
    calc ∫ d, (projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d)) ^ 4 ∂(condSphereMeasure p F)
        ≤ 2 * ∫ d, (projUnit Q d ⬝ᵥ A.mulVec (projUnit Q d)) ^ 4 ∂(sphereMeasure p) :=
          integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => by positivity)
            (fun _ _ => le_rfl) (fun _ => by positivity) hbd_u
      _ = 2 * ∫ y, (y ⬝ᵥ A.mulVec y) ^ 4 ∂(sphereMeasure q) := by unfold projUnit; rw [← hmap]
      _ ≤ 2 * (60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) * frobNormSq A ^ 2) :=
          mul_le_mul_of_nonneg_left hmom (by norm_num)
      _ ≤ 2 * (60 / (q : ℝ) ^ 4 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hfr2 : frobNormSq A ^ 2 ≤ 1 := by nlinarith [frobNormSq_nonneg A]
          have hden : 60 / ((q : ℝ) ^ 2 * ((q : ℝ) + 2) ^ 2) ≤ 60 / (q : ℝ) ^ 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact mul_le_mul hden hfr2 (sq_nonneg _) (by positivity)
      _ = 120 / (q : ℝ) ^ 4 := by ring
  set Tb := tracelessMean Q F
  have hTb_fr : frobNormSq Tb ≤ 1 := by
    refine (frobNormSq_tracelessMean_le hq hqp hQ hF hpτ).trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  have hTb_fr4 : frobNormSq Tb ^ 4 ≤ 411 / (q : ℝ) ^ 4 := by
    have h1 : frobNormSq Tb ≤ 9 / (2 * (q : ℝ) ^ 2) := by
      refine (frobNormSq_tracelessMean_le hq hqp hQ hF hpτ).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h4 := pow_le_pow_left₀ (frobNormSq_nonneg Tb) h1 4
    refine h4.trans ?_
    rw [div_pow, mul_pow, show (9 : ℝ) ^ 4 = 6561 by norm_num, show (2 : ℝ) ^ 4 = 16 by norm_num,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hq4 : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqR 4
    have hq8 : ((q : ℝ) ^ 2) ^ 4 = (q : ℝ) ^ 4 * (q : ℝ) ^ 4 := by ring
    rw [hq8]; nlinarith
  have hpt : ∀ x : (Fin p → ℝ) × (Fin p → ℝ),
      frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4 ≤
        64 * (frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4 +
              frobInner (tracelessAtom Q x.1) Tb ^ 4 +
              frobInner (tracelessAtom Q x.2) Tb ^ 4 +
              frobNormSq Tb ^ 4) := by
    intro ⟨d₁, d₂⟩
    have hexp : frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂) =
        frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂) -
        frobInner (tracelessAtom Q d₁) Tb -
        frobInner (tracelessAtom Q d₂) Tb + frobNormSq Tb := by
      unfold tracelessCentered Tb frobNormSq
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
        frobInner_comm (tracelessMean Q F) (tracelessAtom Q d₂)]
      ring
    rw [hexp]
    have h4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
      intro a b c d
      have h2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by
        nlinarith [sq_nonneg (u - v)]
      have h1 := h2 (a + b) (c + d)
      have ha := h2 a b
      have hc := h2 c d
      have hsum : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
        have : a + b + c + d = (a + b) + (c + d) := by ring
        rw [this]; linarith
      have hsq := pow_le_pow_left₀ (sq_nonneg _) hsum 2
      have h4a : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 ≤ 4 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
        have h1' := h2 (a ^ 2 + b ^ 2) (c ^ 2 + d ^ 2)
        have ha' := h2 (a ^ 2) (b ^ 2)
        have hc' := h2 (c ^ 2) (d ^ 2)
        have : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) := by ring
        rw [this]; nlinarith
      nlinarith [show ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 by ring]
    have hinst := h4 (frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂))
      (-frobInner (tracelessAtom Q d₁) Tb) (-frobInner (tracelessAtom Q d₂) Tb) (frobNormSq Tb)
    have hneg : ∀ y : ℝ, (-y) ^ 4 = y ^ 4 := fun y => by ring
    simp only [hneg] at hinst
    linarith [show frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂) -
      frobInner (tracelessAtom Q d₁) Tb - frobInner (tracelessAtom Q d₂) Tb + frobNormSq Tb =
      frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂) +
      (-frobInner (tracelessAtom Q d₁) Tb) + (-frobInner (tracelessAtom Q d₂) Tb) + frobNormSq Tb by ring]
  -- Integrate each of the 4 terms over `condSphereMeasure × condSphereMeasure`
  have hI_meas : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4) := by
    have hm : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
        frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2)) := by
      simp only [frobInner_eq_sum, tracelessCentered, Matrix.sub_apply]
      exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (((tracelessAtom_measurable Q a b).comp measurable_fst).sub measurable_const).mul
          (((tracelessAtom_measurable Q a b).comp measurable_snd).sub measurable_const)
    exact hm.pow_const 4
  have hI_int : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4)
      ((condSphereMeasure p F).prod (condSphereMeasure p F)) := by
    refine (integrable_const ((4 : ℝ) ^ 4)).mono' hI_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨d₁, d₂⟩ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcs : |frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂)| ≤ 4 := by
      have h1 := abs_dotProduct_le_euclidNorm_mul
        (fun r : Fin (q * q) => tracelessCentered Q F d₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
        (fun r : Fin (q * q) => tracelessCentered Q F d₂ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
      have hdot := vec_frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂)
      have hn : ∀ d, euclidNorm (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) ≤ 2 := fun d => by
        have hsq : euclidNormSq (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) ≤ 4 := by
          rw [vec_euclidNormSq]
          exact frobNormSq_tracelessCentered_le_four hq hqp hQ hF hpτ d
        have h2 : (euclidNorm (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)) ^ 2 ≤ 2 ^ 2 := by
          rw [euclidNorm_sq]; linarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h2
      rw [hdot] at h1
      exact h1.trans (by nlinarith [hn d₁, hn d₂, euclidNorm_nonneg (fun r : Fin (q * q) => tracelessCentered Q F d₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)])
    have h4' := pow_le_pow_left₀ (abs_nonneg _) hcs 4
    rwa [show |frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂)| ^ 4 =
      frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂) ^ 4 by
        have : ∀ y : ℝ, |y| ^ 4 = (|y| ^ 2) ^ 2 := fun y => by ring
        rw [this, sq_abs]; ring] at h4'
  have hTT_int : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4)
      ((condSphereMeasure p F).prod (condSphereMeasure p F)) := by
    have hm : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
        frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4) := by
      have h1 : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
          frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2)) := by
        simp only [frobInner_eq_sum]
        exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
          ((tracelessAtom_measurable Q a b).comp measurable_fst).mul
            ((tracelessAtom_measurable Q a b).comp measurable_snd)
      exact h1.pow_const 4
    refine (integrable_const ((2 : ℝ) ^ 4)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨d₁, d₂⟩ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), frobInner_tracelessAtom_tracelessAtom hq1]
    have hcs := abs_dotProduct_le_euclidNorm_mul (projUnit Q d₁) (projUnit Q d₂)
    rw [projUnit_mem_unitSphere hq0 Q d₁, projUnit_mem_unitSphere hq0 Q d₂, mul_one] at hcs
    have hsq : (projUnit Q d₁ ⬝ᵥ projUnit Q d₂) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (projUnit Q d₁ ⬝ᵥ projUnit Q d₂)]
    have habs : |(projUnit Q d₁ ⬝ᵥ projUnit Q d₂) ^ 2 - 1 / (q : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg (projUnit Q d₁ ⬝ᵥ projUnit Q d₂),
        show (0 : ℝ) ≤ 1 / q by positivity, show 1 / (q : ℝ) ≤ 1 by rw [div_le_one (by linarith)]; linarith]
    have h4' := pow_le_pow_left₀ (abs_nonneg _) habs 4
    rwa [show |(projUnit Q d₁ ⬝ᵥ projUnit Q d₂) ^ 2 - 1 / (q : ℝ)| ^ 4 =
      ((projUnit Q d₁ ⬝ᵥ projUnit Q d₂) ^ 2 - 1 / (q : ℝ)) ^ 4 by
        have : ∀ y : ℝ, |y| ^ 4 = (|y| ^ 2) ^ 2 := fun y => by ring
        rw [this, sq_abs]; ring] at h4'
  have hTT_le : (∫ x, frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4
      ∂((condSphereMeasure p F).prod (condSphereMeasure p F))) ≤ 120 / (q : ℝ) ^ 4 := by
    rw [integral_prod _ hTT_int]
    calc ∫ d₁, (∫ d₂, frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂) ^ 4
            ∂(condSphereMeasure p F)) ∂(condSphereMeasure p F)
        ≤ ∫ _d₁, (120 / (q : ℝ) ^ 4) ∂(condSphereMeasure p F) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
            (integrable_const _) (Filter.Eventually.of_forall fun d₁ => ?_)
          have hsym : ∀ d₂, frobInner (tracelessAtom Q d₁) (tracelessAtom Q d₂) ^ 4 =
              frobInner (tracelessAtom Q d₂) (tracelessAtom Q d₁) ^ 4 := fun d₂ => by
            rw [frobInner_comm]
          simp_rw [hsym]
          exact hfourth_A (tracelessAtom Q d₁) (tracelessAtom_isHermitian Q d₁)
            (tracelessAtom_trace hq1 Q d₁)
            (by rw [frobNormSq_tracelessAtom hq1]; linarith [show (0 : ℝ) ≤ 1 / q by positivity])
      _ = 120 / (q : ℝ) ^ 4 := by rw [integral_const, probReal_univ, one_smul]
  have hTb1_int : Integrable (fun d => frobInner (tracelessAtom Q d) Tb ^ 4) (condSphereMeasure p F) := by
    have hm : Measurable (fun d => frobInner (tracelessAtom Q d) Tb ^ 4) := by
      have h1 : Measurable (fun d => frobInner (tracelessAtom Q d) Tb) := by
        simp only [frobInner_eq_sum]
        exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
          (tracelessAtom_measurable Q a b).mul measurable_const
      exact h1.pow_const 4
    refine (integrable_const ((∑ a : Fin q, ∑ b : Fin q, 2 * |Tb a b|) ^ 4)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have habs : |frobInner (tracelessAtom Q d) Tb| ≤ ∑ a : Fin q, ∑ b : Fin q, 2 * |Tb a b| := by
      simp only [frobInner_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tracelessAtom_entry_abs_le hq1 Q d a b) (abs_nonneg _)
    have h4' := pow_le_pow_left₀ (abs_nonneg _) habs 4
    rwa [show |frobInner (tracelessAtom Q d) Tb| ^ 4 = frobInner (tracelessAtom Q d) Tb ^ 4 by
      have : ∀ y : ℝ, |y| ^ 4 = (|y| ^ 2) ^ 2 := fun y => by ring
      rw [this, sq_abs]; ring] at h4'
  have hTb1_le : (∫ d, frobInner (tracelessAtom Q d) Tb ^ 4 ∂(condSphereMeasure p F)) ≤
      120 / (q : ℝ) ^ 4 :=
    hfourth_A Tb (tracelessMean_isHermitian Q F) (tracelessMean_trace hq1 Q F) hTb_fr
  have hI1_int : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      frobInner (tracelessAtom Q x.1) Tb ^ 4) ((condSphereMeasure p F).prod (condSphereMeasure p F)) :=
    hTb1_int.comp_fst (condSphereMeasure p F)
  have hI2_int : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      frobInner (tracelessAtom Q x.2) Tb ^ 4) ((condSphereMeasure p F).prod (condSphereMeasure p F)) :=
    hTb1_int.comp_snd (condSphereMeasure p F)
  have hI12 : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4 +
      frobInner (tracelessAtom Q x.1) Tb ^ 4)
      ((condSphereMeasure p F).prod (condSphereMeasure p F)) := hTT_int.add hI1_int
  have hI123 : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      (frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4 +
      frobInner (tracelessAtom Q x.1) Tb ^ 4) +
      frobInner (tracelessAtom Q x.2) Tb ^ 4)
      ((condSphereMeasure p F).prod (condSphereMeasure p F)) := hI12.add hI2_int
  have hI1234 : Integrable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
      64 * (((frobInner (tracelessAtom Q x.1) (tracelessAtom Q x.2) ^ 4 +
      frobInner (tracelessAtom Q x.1) Tb ^ 4) +
      frobInner (tracelessAtom Q x.2) Tb ^ 4) +
      frobNormSq Tb ^ 4))
      ((condSphereMeasure p F).prod (condSphereMeasure p F)) :=
    (hI123.add (integrable_const (frobNormSq Tb ^ 4))).const_mul 64
  have hmono := integral_mono hI_int hI1234 hpt
  rw [integral_const_mul, integral_add hI123 (integrable_const _), integral_add hI12 hI2_int,
    integral_add hTT_int hI1_int, integral_const, probReal_univ, one_smul] at hmono
  have hI1_eq : (∫ x : (Fin p → ℝ) × (Fin p → ℝ), frobInner (tracelessAtom Q x.1) Tb ^ 4
      ∂((condSphereMeasure p F).prod (condSphereMeasure p F))) =
      ∫ d, frobInner (tracelessAtom Q d) Tb ^ 4 ∂(condSphereMeasure p F) := by
    rw [integral_prod _ hI1_int]; simp [integral_const, probReal_univ]
  have hI2_eq : (∫ x : (Fin p → ℝ) × (Fin p → ℝ), frobInner (tracelessAtom Q x.2) Tb ^ 4
      ∂((condSphereMeasure p F).prod (condSphereMeasure p F))) =
      ∫ d, frobInner (tracelessAtom Q d) Tb ^ 4 ∂(condSphereMeasure p F) := by
    rw [integral_prod _ hI2_int]; simp [integral_const, probReal_univ]
  rw [hI1_eq, hI2_eq] at hmono
  calc ∫ x, frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4
          ∂((condSphereMeasure p F).prod (condSphereMeasure p F))
      ≤ 64 * (120 / (q : ℝ) ^ 4 + 120 / (q : ℝ) ^ 4 + 120 / (q : ℝ) ^ 4 + 411 / (q : ℝ) ^ 4) := by
        linarith
    _ = 49344 / (q : ℝ) ^ 4 := by ring
    _ ≤ 60000 / (q : ℝ) ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Fourth-moment trace expectation bound:
    `𝔼_cond[tr(Ẽ⁴)] ≤ 256 n⁴ / q⁶ + 512 n³ / q⁴ + 60000 n² / q⁴`. -/
lemma integral_trace_errETilde_pow_four_le {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    (∫ D, (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace
        ∂(condAtomsMeasure p n F)) ≤
      256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 + 512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 +
        60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4 := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have : IsProbabilityMeasure (condAtomsMeasure p n F) := by
    unfold condAtomsMeasure; infer_instance
  obtain ⟨_, hC_quad, hC_tr4⟩ := covMatTilde_props hq hqp hQ hF hpτ
  -- Vectorized centered matrix `vecT d r = T̃(d)_{finProdFinEquiv.symm r}`
  let vecT : (Fin p → ℝ) → Fin (q * q) → ℝ := fun d r =>
    tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  have hvecT_meas : ∀ r, Measurable (fun d => vecT d r) := fun r =>
    (tracelessAtom_measurable Q _ _).sub measurable_const
  have hvecT_dot : ∀ d₁ d₂, vecT d₁ ⬝ᵥ vecT d₂ =
      frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂) := fun d₁ d₂ =>
    vec_frobInner (tracelessCentered Q F d₁) (tracelessCentered Q F d₂)
  have hvecT_norm : ∀ d, euclidNormSq (vecT d) ≤ 4 := fun d => by
    rw [vec_euclidNormSq]
    exact frobNormSq_tracelessCentered_le_four hq hqp hQ hF hpτ d
  have hE_abs : ∀ (D : Fin n → Fin p → ℝ) (i j : Fin n), |errETilde Q F D i j| ≤ 4 := fun D i j => by
    simp only [errETilde, Matrix.of_apply]
    split_ifs
    · norm_num
    · rw [← hvecT_dot]
      have hcs := abs_dotProduct_le_euclidNorm_mul (vecT (D i)) (vecT (D j))
      have hn : ∀ d, euclidNorm (vecT d) ≤ 2 := fun d => by
        have hsq : euclidNorm (vecT d) ^ 2 ≤ 2 ^ 2 := by rw [euclidNorm_sq]; linarith [hvecT_norm d]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      exact hcs.trans (by nlinarith [hn (D i), hn (D j), euclidNorm_nonneg (vecT (D i))])
  have hE_meas : ∀ i j, Measurable (fun D : Fin n → Fin p → ℝ => errETilde Q F D i j) := fun i j => by
    simp only [errETilde, Matrix.of_apply]
    split_ifs
    · exact measurable_const
    · simp_rw [← hvecT_dot, dotProduct]
      exact Finset.measurable_sum _ fun r _ =>
        ((hvecT_meas r).comp (measurable_pi_apply i)).mul ((hvecT_meas r).comp (measurable_pi_apply j))
  have hterm_int : ∀ i j k l : Fin n,
      Integrable (fun D => errETilde Q F D i j * errETilde Q F D j k *
        errETilde Q F D k l * errETilde Q F D l i) (condAtomsMeasure p n F) := fun i j k l =>
    (integrable_const (256 : ℝ)).mono'
      ((((hE_meas i j).mul (hE_meas j k)).mul (hE_meas k l)).mul (hE_meas l i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun D => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have h1 := hE_abs D i j; have h2 := hE_abs D j k
        have h3 := hE_abs D k l; have h4 := hE_abs D l i
        have h12 : |errETilde Q F D i j| * |errETilde Q F D j k| ≤ 16 := by nlinarith [abs_nonneg (errETilde Q F D i j), abs_nonneg (errETilde Q F D j k)]
        have h34 : |errETilde Q F D k l| * |errETilde Q F D l i| ≤ 16 := by nlinarith [abs_nonneg (errETilde Q F D k l), abs_nonneg (errETilde Q F D l i)]
        nlinarith [mul_nonneg (abs_nonneg (errETilde Q F D i j)) (abs_nonneg (errETilde Q F D j k)),
          mul_nonneg (abs_nonneg (errETilde Q F D k l)) (abs_nonneg (errETilde Q F D l i))])
  have h4sum : ∀ a b c d : Fin (q * q) → ℝ,
      (∑ r, a r) * (∑ r, b r) * (∑ r, c r) * (∑ r, d r) =
        ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, a r₁ * b r₂ * c r₃ * d r₄ := fun a b c d => by
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₃ _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
  -- Expand `tr(Ẽ⁴)` as a 4-fold sum
  have htr_eq : ∀ D : Fin n → Fin p → ℝ,
      (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l * errETilde Q F D l i := by
    intro D
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  simp_rw [htr_eq]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hterm_int i j k l]
  simp_rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hterm_int _ j k l,
    integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hterm_int _ _ k l,
    integral_finset_sum _ fun l _ => hterm_int _ _ _ l]
  -- Bound each tuple `(i, j, k, l)` by indicator-weighted case bounds
  have htuple : ∀ i j k l : Fin n,
      (∫ D, errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l * errETilde Q F D l i
          ∂(condAtomsMeasure p n F)) ≤
        256 / (q : ℝ) ^ 6 +
        (if i = k then 256 / (q : ℝ) ^ 4 else 0) +
        (if j = l then 256 / (q : ℝ) ^ 4 else 0) +
        (if i = k ∧ j = l then 60000 / (q : ℝ) ^ 4 else 0) := by
    intro i j k l
    by_cases hdeg : i = j ∨ j = k ∨ k = l ∨ l = i
    · have hzero : ∀ D, errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l *
          errETilde Q F D l i = 0 := fun D => by
        rcases hdeg with rfl | rfl | rfl | rfl <;> simp [errETilde]
      simp_rw [hzero, integral_zero]
      positivity
    · push Not at hdeg
      obtain ⟨hij, hjk, hkl, hli⟩ := hdeg
      by_cases hik : i = k
      · by_cases hjl : j = l
        · -- Case C: `i = k, j = l, i ≠ j`
          subst hik; subst hjl
          have hpair_eq : (∫ D, errETilde Q F D i j * errETilde Q F D j i *
              errETilde Q F D i j * errETilde Q F D j i ∂(condAtomsMeasure p n F)) =
              ∫ x : (Fin p → ℝ) × (Fin p → ℝ),
                frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4
                ∂((condSphereMeasure p F).prod (condSphereMeasure p F)) := by
            have heq : ∀ D, errETilde Q F D i j * errETilde Q F D j i *
                errETilde Q F D i j * errETilde Q F D j i =
                frobInner (tracelessCentered Q F (D i)) (tracelessCentered Q F (D j)) ^ 4 := fun D => by
              simp only [errETilde, Matrix.of_apply, hij, hij.symm, ↓reduceIte, frobInner_comm _ (tracelessCentered Q F (D i))]
              ring
            simp_rw [heq]
            let φ : (Fin n → Fin p → ℝ) → (Fin p → ℝ) × (Fin p → ℝ) := fun D => (D i, D j)
            have hmp : MeasurePreserving φ (condAtomsMeasure p n F)
                ((condSphereMeasure p F).prod (condSphereMeasure p F)) := by
              have hind : iIndepFun (fun (r : Fin n) (D : Fin n → Fin p → ℝ) => D r) (condAtomsMeasure p n F) :=
                iIndepFun_pi (μ := fun _ : Fin n => condSphereMeasure p F) (X := fun _ x => x)
                  (fun _ => measurable_id.aemeasurable)
              have hpair_ind := hind.indepFun hij
              have hmap_eq : (condAtomsMeasure p n F).map φ =
                  ((condAtomsMeasure p n F).map (fun D => D i)).prod
                    ((condAtomsMeasure p n F).map (fun D => D j)) :=
                (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
                  (measurable_pi_apply j).aemeasurable).mp hpair_ind
              have hi_m := (measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) i).map_eq
              have hj_m := (measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) j).map_eq
              exact ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), by
                rw [hmap_eq]; unfold condAtomsMeasure; rw [hi_m, hj_m]⟩
            have hf_meas : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
                frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2) ^ 4) := by
              have h1 : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
                  frobInner (tracelessCentered Q F x.1) (tracelessCentered Q F x.2)) := by
                simp_rw [← hvecT_dot, dotProduct]
                exact Finset.measurable_sum _ fun r _ =>
                  ((hvecT_meas r).comp measurable_fst).mul ((hvecT_meas r).comp measurable_snd)
              exact h1.pow_const 4
            have hmap := integral_map (μ := condAtomsMeasure p n F) hmp.measurable.aemeasurable
              hf_meas.aestronglyMeasurable
            rw [hmp.map_eq] at hmap; exact hmap.symm
          rw [hpair_eq]
          have hbd := integral_errETilde_pair_pow_four hq hqp hQ hF hpτ
          simp only [↓reduceIte, and_self]
          linarith [show (0 : ℝ) ≤ 256 / (q : ℝ) ^ 6 by positivity,
            show (0 : ℝ) ≤ 256 / (q : ℝ) ^ 4 by positivity]
        · -- Case B1: `i = k, j ≠ l` (3 distinct: `i, j, l`)
          subst hik
          have hexp : ∀ D, errETilde Q F D i j * errETilde Q F D j i *
              errETilde Q F D i l * errETilde Q F D l i =
              ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q), ∑ r₄ : Fin (q * q),
                (vecT (D i) r₁ * vecT (D i) r₂ * vecT (D i) r₃ * vecT (D i) r₄) *
                (vecT (D j) r₁ * vecT (D j) r₂) * (vecT (D l) r₃ * vecT (D l) r₄) := by
            intro D
            simp only [errETilde, Matrix.of_apply, hij, hij.symm, hli, hli.symm, ↓reduceIte,
              ← hvecT_dot, dotProduct]
            rw [h4sum]
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
              Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => by ring
          have hint4 : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              Integrable (fun D : Fin n → Fin p → ℝ =>
                (vecT (D i) r₁ * vecT (D i) r₂ * vecT (D i) r₃ * vecT (D i) r₄) *
                (vecT (D j) r₁ * vecT (D j) r₂) * (vecT (D l) r₃ * vecT (D l) r₄))
                (condAtomsMeasure p n F) := fun r₁ r₂ r₃ r₄ => by
            have hbd_c : ∀ d r, |vecT d r| ≤ 2 := fun d r => by
              have hsq : vecT d r ^ 2 ≤ 4 :=
                (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans (hvecT_norm d)
              rw [← sq_abs] at hsq; nlinarith [abs_nonneg (vecT d r)]
            refine (integrable_const (256 : ℝ)).mono'
              (((((((hvecT_meas r₁).comp (measurable_pi_apply i)).mul
                  ((hvecT_meas r₂).comp (measurable_pi_apply i))).mul
                  ((hvecT_meas r₃).comp (measurable_pi_apply i))).mul
                  ((hvecT_meas r₄).comp (measurable_pi_apply i))).mul
                (((hvecT_meas r₁).comp (measurable_pi_apply j)).mul
                  ((hvecT_meas r₂).comp (measurable_pi_apply j)))).mul
                (((hvecT_meas r₃).comp (measurable_pi_apply l)).mul
                  ((hvecT_meas r₄).comp (measurable_pi_apply l)))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun D => by
                rw [Real.norm_eq_abs]; simp only [abs_mul]
                have h1 := hbd_c (D i) r₁; have h2 := hbd_c (D i) r₂
                have h3 := hbd_c (D i) r₃; have h4 := hbd_c (D i) r₄
                have h5 := hbd_c (D j) r₁; have h6 := hbd_c (D j) r₂
                have h7 := hbd_c (D l) r₃; have h8 := hbd_c (D l) r₄
                have ha : |vecT (D i) r₁| * |vecT (D i) r₂| ≤ 4 := by nlinarith [abs_nonneg (vecT (D i) r₁), abs_nonneg (vecT (D i) r₂)]
                have hb : |vecT (D i) r₃| * |vecT (D i) r₄| ≤ 4 := by nlinarith [abs_nonneg (vecT (D i) r₃), abs_nonneg (vecT (D i) r₄)]
                have hc : |vecT (D j) r₁| * |vecT (D j) r₂| ≤ 4 := by nlinarith [abs_nonneg (vecT (D j) r₁), abs_nonneg (vecT (D j) r₂)]
                have hd : |vecT (D l) r₃| * |vecT (D l) r₄| ≤ 4 := by nlinarith [abs_nonneg (vecT (D l) r₃), abs_nonneg (vecT (D l) r₄)]
                have hab : |vecT (D i) r₁| * |vecT (D i) r₂| * |vecT (D i) r₃| * |vecT (D i) r₄| ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT (D i) r₁)) (abs_nonneg (vecT (D i) r₂)),
                    mul_nonneg (abs_nonneg (vecT (D i) r₃)) (abs_nonneg (vecT (D i) r₄))]
                have hcd : (|vecT (D j) r₁| * |vecT (D j) r₂|) * (|vecT (D l) r₃| * |vecT (D l) r₄|) ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT (D j) r₁)) (abs_nonneg (vecT (D j) r₂)),
                    mul_nonneg (abs_nonneg (vecT (D l) r₃)) (abs_nonneg (vecT (D l) r₄))]
                nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (vecT (D i) r₁)) (abs_nonneg (vecT (D i) r₂)))
                    (mul_nonneg (abs_nonneg (vecT (D i) r₃)) (abs_nonneg (vecT (D i) r₄))),
                  mul_nonneg (mul_nonneg (abs_nonneg (vecT (D j) r₁)) (abs_nonneg (vecT (D j) r₂)))
                    (mul_nonneg (abs_nonneg (vecT (D l) r₃)) (abs_nonneg (vecT (D l) r₄)))])
          simp_rw [hexp]
          rw [integral_finset_sum _ fun r₁ _ => integrable_finset_sum _ fun r₂ _ =>
              integrable_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint4 r₁ r₂ r₃ r₄]
          simp_rw [integral_finset_sum _ fun r₂ _ => integrable_finset_sum _ fun r₃ _ =>
              integrable_finset_sum _ fun r₄ _ => hint4 _ r₂ r₃ r₄,
            integral_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint4 _ _ r₃ r₄,
            integral_finset_sum _ fun r₄ _ => hint4 _ _ _ r₄]
          have hfac : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              (∫ D, (vecT (D i) r₁ * vecT (D i) r₂ * vecT (D i) r₃ * vecT (D i) r₄) *
                (vecT (D j) r₁ * vecT (D j) r₂) * (vecT (D l) r₃ * vecT (D l) r₄)
                ∂(condAtomsMeasure p n F)) =
              (∫ d, vecT d r₁ * vecT d r₂ * vecT d r₃ * vecT d r₄ ∂(condSphereMeasure p F)) *
                covMatTilde Q F r₁ r₂ * covMatTilde Q F r₃ r₄ := fun r₁ r₂ r₃ r₄ =>
            integral_pi_distinct3 hij hli.symm hjl
              (((hvecT_meas r₁).mul (hvecT_meas r₂)).mul (hvecT_meas r₃) |>.mul (hvecT_meas r₄))
              ((hvecT_meas r₁).mul (hvecT_meas r₂)) ((hvecT_meas r₃).mul (hvecT_meas r₄))
          simp_rw [hfac]
          -- Collapse back into `∫ d, (vecT d ⬝ᵥ C *ᵥ vecT d)²`
          have hint_d : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              Integrable (fun d => (vecT d r₁ * vecT d r₂ * vecT d r₃ * vecT d r₄) *
                covMatTilde Q F r₁ r₂ * covMatTilde Q F r₃ r₄) (condSphereMeasure p F) := fun r₁ r₂ r₃ r₄ =>
            (integrable_const (16 * |covMatTilde Q F r₁ r₂| * |covMatTilde Q F r₃ r₄|)).mono'
              (((((hvecT_meas r₁).mul (hvecT_meas r₂)).mul (hvecT_meas r₃)).mul (hvecT_meas r₄)).mul
                measurable_const |>.mul measurable_const).aestronglyMeasurable
              (Filter.Eventually.of_forall fun d => by
                have hbd_c : ∀ r, |vecT d r| ≤ 2 := fun r => by
                  have hsq : vecT d r ^ 2 ≤ 4 :=
                    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans (hvecT_norm d)
                  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (vecT d r)]
                rw [Real.norm_eq_abs]; simp only [abs_mul]
                have h1 := hbd_c r₁; have h2 := hbd_c r₂; have h3 := hbd_c r₃; have h4 := hbd_c r₄
                have h12 : |vecT d r₁| * |vecT d r₂| ≤ 4 := by nlinarith [abs_nonneg (vecT d r₁), abs_nonneg (vecT d r₂)]
                have h34 : |vecT d r₃| * |vecT d r₄| ≤ 4 := by nlinarith [abs_nonneg (vecT d r₃), abs_nonneg (vecT d r₄)]
                have h1234 : |vecT d r₁| * |vecT d r₂| * |vecT d r₃| * |vecT d r₄| ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT d r₁)) (abs_nonneg (vecT d r₂)),
                    mul_nonneg (abs_nonneg (vecT d r₃)) (abs_nonneg (vecT d r₄))]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1234 (abs_nonneg _)) (abs_nonneg _))
          have hpull : ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q), ∑ r₄ : Fin (q * q),
                (∫ d, vecT d r₁ * vecT d r₂ * vecT d r₃ * vecT d r₄ ∂(condSphereMeasure p F)) *
                  covMatTilde Q F r₁ r₂ * covMatTilde Q F r₃ r₄ =
              ∫ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2 ∂(condSphereMeasure p F) := by
            simp_rw [← integral_mul_const]
            simp_rw [← integral_finset_sum _ fun r₄ _ => hint_d _ _ _ r₄]
            simp_rw [← integral_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint_d _ _ r₃ r₄]
            simp_rw [← integral_finset_sum _ fun r₂ _ => integrable_finset_sum _ fun r₃ _ =>
              integrable_finset_sum _ fun r₄ _ => hint_d _ r₂ r₃ r₄]
            rw [← integral_finset_sum _ fun r₁ _ => integrable_finset_sum _ fun r₂ _ =>
                integrable_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint_d r₁ r₂ r₃ r₄]
            refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
            simp only [dotProduct, Matrix.mulVec, sq]
            have h2sum : ∀ f g : Fin (q * q) → Fin (q * q) → ℝ,
                (∑ r₁, ∑ r₂, f r₁ r₂) * (∑ r₃, ∑ r₄, g r₃ r₄) =
                  ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, f r₁ r₂ * g r₃ r₄ := fun f g => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₃ _ => ?_
              rw [Finset.mul_sum]
            have hq_exp : ∑ r₁ : Fin (q * q), vecT d r₁ * ∑ r₂ : Fin (q * q), covMatTilde Q F r₁ r₂ * vecT d r₂ =
                ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), vecT d r₁ * (covMatTilde Q F r₁ r₂ * vecT d r₂) :=
              Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
            rw [hq_exp, h2sum]
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
              Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => by ring
          rw [hpull]
          have hle_256 : (∫ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2
              ∂(condSphereMeasure p F)) ≤ 256 / (q : ℝ) ^ 4 := by
            have hpt : ∀ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2 ≤ 256 / (q : ℝ) ^ 4 := fun d => by
              have hq1' := hC_quad (vecT d)
              have hle : vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d) ≤ 16 / (q : ℝ) ^ 2 := by
                calc vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)
                    ≤ 4 / (q : ℝ) ^ 2 * euclidNormSq (vecT d) := hq1'.2
                  _ ≤ 4 / (q : ℝ) ^ 2 * 4 := mul_le_mul_of_nonneg_left (hvecT_norm d) (by positivity)
                  _ = 16 / (q : ℝ) ^ 2 := by ring
              have hsq := pow_le_pow_left₀ hq1'.1 hle 2
              linarith [show (16 / (q : ℝ) ^ 2) ^ 2 = 256 / (q : ℝ) ^ 4 by ring]
            calc ∫ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2 ∂(condSphereMeasure p F)
                ≤ ∫ _d, (256 / (q : ℝ) ^ 4) ∂(condSphereMeasure p F) :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall hpt)
              _ = 256 / (q : ℝ) ^ 4 := by rw [integral_const, probReal_univ, one_smul]
          simp only [↓reduceIte, hjl, and_false]
          linarith [show (0 : ℝ) ≤ 256 / (q : ℝ) ^ 6 by positivity]
      · by_cases hjl : j = l
        · -- Case B2: `j = l, i ≠ k` (symmetric to B1 by rotating `(i,j,k,l) ↦ (j,k,l,i)`)
          subst hjl
          have hexp : ∀ D, errETilde Q F D i j * errETilde Q F D j k *
              errETilde Q F D k j * errETilde Q F D j i =
              ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q), ∑ r₄ : Fin (q * q),
                (vecT (D j) r₁ * vecT (D j) r₂ * vecT (D j) r₃ * vecT (D j) r₄) *
                (vecT (D i) r₁ * vecT (D i) r₂) * (vecT (D k) r₃ * vecT (D k) r₄) := by
            intro D
            have hreord : errETilde Q F D i j * errETilde Q F D j k *
                errETilde Q F D k j * errETilde Q F D j i =
                errETilde Q F D i j * errETilde Q F D j i *
                errETilde Q F D j k * errETilde Q F D k j := by ring
            rw [hreord]
            simp only [errETilde, Matrix.of_apply, hij, hij.symm, hjk, hjk.symm, ↓reduceIte,
              ← hvecT_dot, dotProduct]
            rw [h4sum]
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
              Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => by ring
          have hint4 : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              Integrable (fun D : Fin n → Fin p → ℝ =>
                (vecT (D j) r₁ * vecT (D j) r₂ * vecT (D j) r₃ * vecT (D j) r₄) *
                (vecT (D i) r₁ * vecT (D i) r₂) * (vecT (D k) r₃ * vecT (D k) r₄))
                (condAtomsMeasure p n F) := fun r₁ r₂ r₃ r₄ => by
            have hbd_c : ∀ d r, |vecT d r| ≤ 2 := fun d r => by
              have hsq : vecT d r ^ 2 ≤ 4 :=
                (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans (hvecT_norm d)
              rw [← sq_abs] at hsq; nlinarith [abs_nonneg (vecT d r)]
            refine (integrable_const (256 : ℝ)).mono'
              (((((((hvecT_meas r₁).comp (measurable_pi_apply j)).mul
                  ((hvecT_meas r₂).comp (measurable_pi_apply j))).mul
                  ((hvecT_meas r₃).comp (measurable_pi_apply j))).mul
                  ((hvecT_meas r₄).comp (measurable_pi_apply j))).mul
                (((hvecT_meas r₁).comp (measurable_pi_apply i)).mul
                  ((hvecT_meas r₂).comp (measurable_pi_apply i)))).mul
                (((hvecT_meas r₃).comp (measurable_pi_apply k)).mul
                  ((hvecT_meas r₄).comp (measurable_pi_apply k)))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun D => by
                rw [Real.norm_eq_abs]; simp only [abs_mul]
                have h1 := hbd_c (D j) r₁; have h2 := hbd_c (D j) r₂
                have h3 := hbd_c (D j) r₃; have h4 := hbd_c (D j) r₄
                have h5 := hbd_c (D i) r₁; have h6 := hbd_c (D i) r₂
                have h7 := hbd_c (D k) r₃; have h8 := hbd_c (D k) r₄
                have ha : |vecT (D j) r₁| * |vecT (D j) r₂| ≤ 4 := by nlinarith [abs_nonneg (vecT (D j) r₁), abs_nonneg (vecT (D j) r₂)]
                have hb : |vecT (D j) r₃| * |vecT (D j) r₄| ≤ 4 := by nlinarith [abs_nonneg (vecT (D j) r₃), abs_nonneg (vecT (D j) r₄)]
                have hc : |vecT (D i) r₁| * |vecT (D i) r₂| ≤ 4 := by nlinarith [abs_nonneg (vecT (D i) r₁), abs_nonneg (vecT (D i) r₂)]
                have hd : |vecT (D k) r₃| * |vecT (D k) r₄| ≤ 4 := by nlinarith [abs_nonneg (vecT (D k) r₃), abs_nonneg (vecT (D k) r₄)]
                have hab : |vecT (D j) r₁| * |vecT (D j) r₂| * |vecT (D j) r₃| * |vecT (D j) r₄| ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT (D j) r₁)) (abs_nonneg (vecT (D j) r₂)),
                    mul_nonneg (abs_nonneg (vecT (D j) r₃)) (abs_nonneg (vecT (D j) r₄))]
                have hcd : (|vecT (D i) r₁| * |vecT (D i) r₂|) * (|vecT (D k) r₃| * |vecT (D k) r₄|) ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT (D i) r₁)) (abs_nonneg (vecT (D i) r₂)),
                    mul_nonneg (abs_nonneg (vecT (D k) r₃)) (abs_nonneg (vecT (D k) r₄))]
                nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (vecT (D j) r₁)) (abs_nonneg (vecT (D j) r₂)))
                    (mul_nonneg (abs_nonneg (vecT (D j) r₃)) (abs_nonneg (vecT (D j) r₄))),
                  mul_nonneg (mul_nonneg (abs_nonneg (vecT (D i) r₁)) (abs_nonneg (vecT (D i) r₂)))
                    (mul_nonneg (abs_nonneg (vecT (D k) r₃)) (abs_nonneg (vecT (D k) r₄)))])
          simp_rw [hexp]
          rw [integral_finset_sum _ fun r₁ _ => integrable_finset_sum _ fun r₂ _ =>
              integrable_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint4 r₁ r₂ r₃ r₄]
          simp_rw [integral_finset_sum _ fun r₂ _ => integrable_finset_sum _ fun r₃ _ =>
              integrable_finset_sum _ fun r₄ _ => hint4 _ r₂ r₃ r₄,
            integral_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint4 _ _ r₃ r₄,
            integral_finset_sum _ fun r₄ _ => hint4 _ _ _ r₄]
          have hfac : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              (∫ D, (vecT (D j) r₁ * vecT (D j) r₂ * vecT (D j) r₃ * vecT (D j) r₄) *
                (vecT (D i) r₁ * vecT (D i) r₂) * (vecT (D k) r₃ * vecT (D k) r₄)
                ∂(condAtomsMeasure p n F)) =
              (∫ d, vecT d r₁ * vecT d r₂ * vecT d r₃ * vecT d r₄ ∂(condSphereMeasure p F)) *
                covMatTilde Q F r₁ r₂ * covMatTilde Q F r₃ r₄ := fun r₁ r₂ r₃ r₄ =>
            integral_pi_distinct3 hij.symm hjk hik
              (((hvecT_meas r₁).mul (hvecT_meas r₂)).mul (hvecT_meas r₃) |>.mul (hvecT_meas r₄))
              ((hvecT_meas r₁).mul (hvecT_meas r₂)) ((hvecT_meas r₃).mul (hvecT_meas r₄))
          simp_rw [hfac]
          have hint_d : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              Integrable (fun d => (vecT d r₁ * vecT d r₂ * vecT d r₃ * vecT d r₄) *
                covMatTilde Q F r₁ r₂ * covMatTilde Q F r₃ r₄) (condSphereMeasure p F) := fun r₁ r₂ r₃ r₄ =>
            (integrable_const (16 * |covMatTilde Q F r₁ r₂| * |covMatTilde Q F r₃ r₄|)).mono'
              (((((hvecT_meas r₁).mul (hvecT_meas r₂)).mul (hvecT_meas r₃)).mul (hvecT_meas r₄)).mul
                measurable_const |>.mul measurable_const).aestronglyMeasurable
              (Filter.Eventually.of_forall fun d => by
                have hbd_c : ∀ r, |vecT d r| ≤ 2 := fun r => by
                  have hsq : vecT d r ^ 2 ≤ 4 :=
                    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans (hvecT_norm d)
                  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (vecT d r)]
                rw [Real.norm_eq_abs]; simp only [abs_mul]
                have h1 := hbd_c r₁; have h2 := hbd_c r₂; have h3 := hbd_c r₃; have h4 := hbd_c r₄
                have h12 : |vecT d r₁| * |vecT d r₂| ≤ 4 := by nlinarith [abs_nonneg (vecT d r₁), abs_nonneg (vecT d r₂)]
                have h34 : |vecT d r₃| * |vecT d r₄| ≤ 4 := by nlinarith [abs_nonneg (vecT d r₃), abs_nonneg (vecT d r₄)]
                have h1234 : |vecT d r₁| * |vecT d r₂| * |vecT d r₃| * |vecT d r₄| ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT d r₁)) (abs_nonneg (vecT d r₂)),
                    mul_nonneg (abs_nonneg (vecT d r₃)) (abs_nonneg (vecT d r₄))]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1234 (abs_nonneg _)) (abs_nonneg _))
          have hpull : ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q), ∑ r₄ : Fin (q * q),
                (∫ d, vecT d r₁ * vecT d r₂ * vecT d r₃ * vecT d r₄ ∂(condSphereMeasure p F)) *
                  covMatTilde Q F r₁ r₂ * covMatTilde Q F r₃ r₄ =
              ∫ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2 ∂(condSphereMeasure p F) := by
            simp_rw [← integral_mul_const]
            simp_rw [← integral_finset_sum _ fun r₄ _ => hint_d _ _ _ r₄]
            simp_rw [← integral_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint_d _ _ r₃ r₄]
            simp_rw [← integral_finset_sum _ fun r₂ _ => integrable_finset_sum _ fun r₃ _ =>
              integrable_finset_sum _ fun r₄ _ => hint_d _ r₂ r₃ r₄]
            rw [← integral_finset_sum _ fun r₁ _ => integrable_finset_sum _ fun r₂ _ =>
                integrable_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint_d r₁ r₂ r₃ r₄]
            refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
            simp only [dotProduct, Matrix.mulVec, sq]
            have h2sum : ∀ f g : Fin (q * q) → Fin (q * q) → ℝ,
                (∑ r₁, ∑ r₂, f r₁ r₂) * (∑ r₃, ∑ r₄, g r₃ r₄) =
                  ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, f r₁ r₂ * g r₃ r₄ := fun f g => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₃ _ => ?_
              rw [Finset.mul_sum]
            have hq_exp : ∑ r₁ : Fin (q * q), vecT d r₁ * ∑ r₂ : Fin (q * q), covMatTilde Q F r₁ r₂ * vecT d r₂ =
                ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), vecT d r₁ * (covMatTilde Q F r₁ r₂ * vecT d r₂) :=
              Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
            rw [hq_exp, h2sum]
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
              Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => by ring
          rw [hpull]
          have hle_256 : (∫ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2
              ∂(condSphereMeasure p F)) ≤ 256 / (q : ℝ) ^ 4 := by
            have hpt : ∀ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2 ≤ 256 / (q : ℝ) ^ 4 := fun d => by
              have hq1' := hC_quad (vecT d)
              have hle : vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d) ≤ 16 / (q : ℝ) ^ 2 := by
                calc vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)
                    ≤ 4 / (q : ℝ) ^ 2 * euclidNormSq (vecT d) := hq1'.2
                  _ ≤ 4 / (q : ℝ) ^ 2 * 4 := mul_le_mul_of_nonneg_left (hvecT_norm d) (by positivity)
                  _ = 16 / (q : ℝ) ^ 2 := by ring
              have hsq := pow_le_pow_left₀ hq1'.1 hle 2
              linarith [show (16 / (q : ℝ) ^ 2) ^ 2 = 256 / (q : ℝ) ^ 4 by ring]
            calc ∫ d, (vecT d ⬝ᵥ (covMatTilde Q F).mulVec (vecT d)) ^ 2 ∂(condSphereMeasure p F)
                ≤ ∫ _d, (256 / (q : ℝ) ^ 4) ∂(condSphereMeasure p F) :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall hpt)
              _ = 256 / (q : ℝ) ^ 4 := by rw [integral_const, probReal_univ, one_smul]
          simp only [hik, ↓reduceIte, false_and]
          linarith [show (0 : ℝ) ≤ 256 / (q : ℝ) ^ 6 by positivity]
        · -- Case A: all 4 indices `i, j, k, l` pairwise distinct! Equals `tr(C⁴) ≤ 256 / q⁶`.
          have hexp : ∀ D, errETilde Q F D i j * errETilde Q F D j k *
              errETilde Q F D k l * errETilde Q F D l i =
              ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q), ∑ r₄ : Fin (q * q),
                (vecT (D i) r₄ * vecT (D i) r₁) * (vecT (D j) r₁ * vecT (D j) r₂) *
                (vecT (D k) r₂ * vecT (D k) r₃) * (vecT (D l) r₃ * vecT (D l) r₄) := by
            intro D
            simp only [errETilde, Matrix.of_apply, hij, hjk, hkl, hli, ↓reduceIte, ← hvecT_dot,
              dotProduct]
            rw [h4sum]
            refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
              Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => by ring
          have hint4 : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              Integrable (fun D : Fin n → Fin p → ℝ =>
                (vecT (D i) r₄ * vecT (D i) r₁) * (vecT (D j) r₁ * vecT (D j) r₂) *
                (vecT (D k) r₂ * vecT (D k) r₃) * (vecT (D l) r₃ * vecT (D l) r₄))
                (condAtomsMeasure p n F) := fun r₁ r₂ r₃ r₄ => by
            have hbd_c : ∀ d r, |vecT d r| ≤ 2 := fun d r => by
              have hsq : vecT d r ^ 2 ≤ 4 :=
                (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans (hvecT_norm d)
              rw [← sq_abs] at hsq; nlinarith [abs_nonneg (vecT d r)]
            refine (integrable_const (256 : ℝ)).mono'
              ((((((hvecT_meas r₄).comp (measurable_pi_apply i)).mul
                  ((hvecT_meas r₁).comp (measurable_pi_apply i))).mul
                (((hvecT_meas r₁).comp (measurable_pi_apply j)).mul
                  ((hvecT_meas r₂).comp (measurable_pi_apply j)))).mul
                (((hvecT_meas r₂).comp (measurable_pi_apply k)).mul
                  ((hvecT_meas r₃).comp (measurable_pi_apply k)))).mul
                (((hvecT_meas r₃).comp (measurable_pi_apply l)).mul
                  ((hvecT_meas r₄).comp (measurable_pi_apply l)))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun D => by
                rw [Real.norm_eq_abs]; simp only [abs_mul]
                have ha : |vecT (D i) r₄| * |vecT (D i) r₁| ≤ 4 := by nlinarith [hbd_c (D i) r₄, hbd_c (D i) r₁, abs_nonneg (vecT (D i) r₄), abs_nonneg (vecT (D i) r₁)]
                have hb : |vecT (D j) r₁| * |vecT (D j) r₂| ≤ 4 := by nlinarith [hbd_c (D j) r₁, hbd_c (D j) r₂, abs_nonneg (vecT (D j) r₁), abs_nonneg (vecT (D j) r₂)]
                have hc : |vecT (D k) r₂| * |vecT (D k) r₃| ≤ 4 := by nlinarith [hbd_c (D k) r₂, hbd_c (D k) r₃, abs_nonneg (vecT (D k) r₂), abs_nonneg (vecT (D k) r₃)]
                have hd : |vecT (D l) r₃| * |vecT (D l) r₄| ≤ 4 := by nlinarith [hbd_c (D l) r₃, hbd_c (D l) r₄, abs_nonneg (vecT (D l) r₃), abs_nonneg (vecT (D l) r₄)]
                have hab : (|vecT (D i) r₄| * |vecT (D i) r₁|) * (|vecT (D j) r₁| * |vecT (D j) r₂|) ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT (D i) r₄)) (abs_nonneg (vecT (D i) r₁)),
                    mul_nonneg (abs_nonneg (vecT (D j) r₁)) (abs_nonneg (vecT (D j) r₂))]
                have hcd : (|vecT (D k) r₂| * |vecT (D k) r₃|) * (|vecT (D l) r₃| * |vecT (D l) r₄|) ≤ 16 := by
                  nlinarith [mul_nonneg (abs_nonneg (vecT (D k) r₂)) (abs_nonneg (vecT (D k) r₃)),
                    mul_nonneg (abs_nonneg (vecT (D l) r₃)) (abs_nonneg (vecT (D l) r₄))]
                nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (vecT (D i) r₄)) (abs_nonneg (vecT (D i) r₁)))
                    (mul_nonneg (abs_nonneg (vecT (D j) r₁)) (abs_nonneg (vecT (D j) r₂))),
                  mul_nonneg (mul_nonneg (abs_nonneg (vecT (D k) r₂)) (abs_nonneg (vecT (D k) r₃)))
                    (mul_nonneg (abs_nonneg (vecT (D l) r₃)) (abs_nonneg (vecT (D l) r₄)))])
          simp_rw [hexp]
          rw [integral_finset_sum _ fun r₁ _ => integrable_finset_sum _ fun r₂ _ =>
              integrable_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint4 r₁ r₂ r₃ r₄]
          simp_rw [integral_finset_sum _ fun r₂ _ => integrable_finset_sum _ fun r₃ _ =>
              integrable_finset_sum _ fun r₄ _ => hint4 _ r₂ r₃ r₄,
            integral_finset_sum _ fun r₃ _ => integrable_finset_sum _ fun r₄ _ => hint4 _ _ r₃ r₄,
            integral_finset_sum _ fun r₄ _ => hint4 _ _ _ r₄]
          have hfac : ∀ r₁ r₂ r₃ r₄ : Fin (q * q),
              (∫ D, (vecT (D i) r₄ * vecT (D i) r₁) * (vecT (D j) r₁ * vecT (D j) r₂) *
                (vecT (D k) r₂ * vecT (D k) r₃) * (vecT (D l) r₃ * vecT (D l) r₄)
                ∂(condAtomsMeasure p n F)) =
              covMatTilde Q F r₄ r₁ * covMatTilde Q F r₁ r₂ * covMatTilde Q F r₂ r₃ *
                covMatTilde Q F r₃ r₄ := fun r₁ r₂ r₃ r₄ =>
            integral_pi_distinct4 hij hik hli.symm hjk hjl hkl
              ((hvecT_meas r₄).mul (hvecT_meas r₁)) ((hvecT_meas r₁).mul (hvecT_meas r₂))
              ((hvecT_meas r₂).mul (hvecT_meas r₃)) ((hvecT_meas r₃).mul (hvecT_meas r₄))
          simp_rw [hfac]
          have htrC : ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q), ∑ r₄ : Fin (q * q),
                covMatTilde Q F r₄ r₁ * covMatTilde Q F r₁ r₂ * covMatTilde Q F r₂ r₃ *
                  covMatTilde Q F r₃ r₄ =
              (covMatTilde Q F * covMatTilde Q F * covMatTilde Q F * covMatTilde Q F).trace := by
            have htr_exp : (covMatTilde Q F * covMatTilde Q F * covMatTilde Q F * covMatTilde Q F).trace =
                ∑ r₄ : Fin (q * q), ∑ r₁ : Fin (q * q), ∑ r₂ : Fin (q * q), ∑ r₃ : Fin (q * q),
                  covMatTilde Q F r₄ r₁ * covMatTilde Q F r₁ r₂ * covMatTilde Q F r₂ r₃ *
                    covMatTilde Q F r₃ r₄ := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₄ _ => ?_
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            rw [htr_exp]
            conv_lhs => arg 2; ext r₁; arg 2; ext r₂; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r₁; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [htrC]
          simp only [hik, hjl, ↓reduceIte, and_self, add_zero]
          exact hC_tr4
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∫ D, errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l * errETilde Q F D l i
          ∂(condAtomsMeasure p n F)
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (256 / (q : ℝ) ^ 6 +
           (if i = k then 256 / (q : ℝ) ^ 4 else 0) +
           (if j = l then 256 / (q : ℝ) ^ 4 else 0) +
           (if i = k ∧ j = l then 60000 / (q : ℝ) ^ 4 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => htuple i j k l
    _ = 256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 + 512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 +
          60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have h1 : ∀ i j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (if i = k ∧ j = l then (60000 : ℝ) / (q : ℝ) ^ 4 else 0) = 60000 / (q : ℝ) ^ 4 := by
          intro i j
          rw [Finset.sum_eq_single i (fun k _ hki =>
            Finset.sum_eq_zero fun l _ => if_neg (fun h => hki h.1.symm))
            (fun h => absurd (Finset.mem_univ i) h)]
          simp [Finset.sum_ite_eq]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 : ∀ i : Fin n, ∑ k : Fin n, (n : ℝ) * (if i = k then (256 : ℝ) / (q : ℝ) ^ 4 else 0) =
            (n : ℝ) * (256 / (q : ℝ) ^ 4) := fun i => by
          rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lemma 3.3(1):** Operator norm bound on `E = G_ŷ - M`:
    for `QᵀQ = I_q`, measurable `F`, `p ≥ 64`, `p/2 ≤ q ≤ p`, `q ≤ n ≤ p (log p)²`, `1 - ℙ(F) ≤ 1/2`, and
    `132 (log p)² ≤ p^{5/8}`,
    `Pr_cond(2 p^{-1/8} < ‖E‖_op) ≤ p^{-1/2} + 2000000 (log p)⁶ / √p`. -/
theorem gramSq_errE_opNorm_tail {p q n : ℕ} (hp : 64 ≤ p) (hq_lo : (p : ℝ) / 2 ≤ (q : ℝ))
    (hqp : q ≤ p) (hqn : q ≤ n) (hn_hi : (n : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2)
    (hbig : 132 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ))
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE (fun i => projUnit Q (D i)))} ≤
      ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ +
        2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) := by
  have hp0 : 0 < p := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : 2 ≤ q := by
    have : (32 : ℝ) ≤ q := by linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ q)
  have hn1 : 1 ≤ n := by omega
  have hqR : (0 : ℝ) < q := by linarith
  have hlogp : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  -- First show the bias threshold `24 p^{1/4} n √p_τ / q² + 9 n p_τ / q² ≤ p^{-1/8}`
  set pτ := 1 - (sphereMeasure p F).toReal
  have hpτ_nn : 0 ≤ pτ := by
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; dsimp only [pτ]; linarith
  have hbias_le : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
      9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hspτ : Real.sqrt pτ ≤ 1 := by
      have hsq : Real.sqrt pτ ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt hpτ_nn]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hq2_ge : (p : ℝ) ^ 2 / 4 ≤ (q : ℝ) ^ 2 := by nlinarith
    have hinv_q2 : 1 / (q : ℝ) ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hp14_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hnum : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ + 9 * (n : ℝ) * pτ ≤
        33 * (p : ℝ) ^ (1 / 4 : ℝ) * ((p : ℝ) * Real.log (p : ℝ) ^ 2) := by
      have h1 : 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ ≤
          24 * (p : ℝ) ^ (1 / 4 : ℝ) * ((p : ℝ) * Real.log (p : ℝ) ^ 2) := by
        have ha : (n : ℝ) * Real.sqrt pτ ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 * 1 :=
          mul_le_mul hn_hi hspτ (Real.sqrt_nonneg _) (by positivity)
        rw [mul_one] at ha
        nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 24 * (p : ℝ) ^ (1 / 4 : ℝ) by positivity)]
      have h2 : 9 * (n : ℝ) * pτ ≤ 9 * (p : ℝ) ^ (1 / 4 : ℝ) * ((p : ℝ) * Real.log (p : ℝ) ^ 2) := by
        have ha : (n : ℝ) * pτ ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
          have := mul_le_mul hn_hi (show pτ ≤ 1 by linarith) hpτ_nn (by positivity)
          linarith [mul_one ((p : ℝ) * Real.log (p : ℝ) ^ 2)]
        have hb : 9 * (n : ℝ) * pτ ≤ 9 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hp14_ge1 (show 0 ≤ 9 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) by positivity)]
      linarith
    calc 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
          9 * (n : ℝ) * pτ / (q : ℝ) ^ 2
        = (24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ + 9 * (n : ℝ) * pτ) *
            (1 / (q : ℝ) ^ 2) := by ring
      _ ≤ (33 * (p : ℝ) ^ (1 / 4 : ℝ) * ((p : ℝ) * Real.log (p : ℝ) ^ 2)) * (4 / (p : ℝ) ^ 2) :=
            mul_le_mul hnum hinv_q2 (by positivity) (by positivity)
      _ = 132 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
            have hpow : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) / (p : ℝ) ^ 2 = (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
              have hp2 : (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (p : ℝ) 2).symm
              calc (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) / (p : ℝ) ^ 2
                  = (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (2 : ℝ) := by
                      rw [Real.rpow_one, hp2]
                _ = (p : ℝ) ^ ((1 / 4 : ℝ) + 1) / (p : ℝ) ^ (2 : ℝ) := by
                      rw [← Real.rpow_add (by linarith)]
                _ = (p : ℝ) ^ ((1 / 4 : ℝ) + 1 - 2) := (Real.rpow_sub (by linarith) _ _).symm
                _ = (p : ℝ) ^ (-(3 / 4 : ℝ)) := by norm_num
            calc (33 * (p : ℝ) ^ (1 / 4 : ℝ) * ((p : ℝ) * Real.log (p : ℝ) ^ 2)) * (4 / (p : ℝ) ^ 2)
                = 132 * Real.log (p : ℝ) ^ 2 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) / (p : ℝ) ^ 2) := by ring
              _ = _ := by rw [hpow]
      _ ≤ (p : ℝ) ^ (5 / 8 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg (by linarith) _)
      _ = (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
  -- Split `{‖E‖_op > 2 p^{-1/8}}` into `{‖E - Ẽ‖_op > p^{-1/8}} ∪ {‖Ẽ‖_op > p^{-1/8}}`
  let E1 : Set (Fin n → Fin p → ℝ) :=
    {D | 24 * (p : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt pτ / (q : ℝ) ^ 2 +
      9 * (n : ℝ) * pτ / (q : ℝ) ^ 2 < opNorm (errE (fun i => projUnit Q (D i)) - errETilde Q F D)}
  let E2 : Set (Fin n → Fin p → ℝ) :=
    {D | (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errETilde Q F D)}
  have hsub : {D : Fin n → Fin p → ℝ |
      2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE (fun i => projUnit Q (D i)))} ⊆ E1 ∪ E2 := by
    intro D hD
    by_contra hnot
    simp only [Set.mem_union, E1, E2, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hsplit : errE (fun i => projUnit Q (D i)) =
        (errE (fun i => projUnit Q (D i)) - errETilde Q F D) + errETilde Q F D := by abel
    have htri := opNorm_add_le (by omega : 0 < n)
      (errE (fun i => projUnit Q (D i)) - errETilde Q F D) (errETilde Q F D)
    rw [← hsplit] at htri
    have hD' : 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE (fun i => projUnit Q (D i))) := hD
    linarith [hnot.1.trans hbias_le, hnot.2]
  -- Bound `E2` via Markov on `tr(Ẽ⁴)`
  have hE2 : condAtomsMeasure p n F E2 ≤
      ENNReal.ofReal (2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) := by
    let thr : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
    have hthr_pos : 0 < thr := Real.rpow_pos_of_pos (by linarith) _
    have hE2_sub : E2 ⊆ {D | ENNReal.ofReal thr ≤
        ENNReal.ofReal (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace} := by
      intro D hD
      have hD' : (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errETilde Q F D) := hD
      refine ENNReal.ofReal_le_ofReal ?_
      have hHerm : (errETilde Q F D).IsHermitian := by
        ext i j; simp only [Matrix.conjTranspose_apply, errETilde, Matrix.of_apply, star_trivial, eq_comm]
        split_ifs
        · rfl
        · exact frobInner_comm _ _
      have h4 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hD'.le 4
      have hpow : ((p : ℝ) ^ (-(1 / 8 : ℝ))) ^ 4 = thr := by
        dsimp only [thr]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
      rw [hpow] at h4
      exact h4.trans (opNorm_pow_four_le_trace (by omega) hHerm)
    have htr_meas : Measurable (fun D : Fin n → Fin p → ℝ =>
        (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace) := by
      have hE_m : ∀ i j, Measurable (fun D : Fin n → Fin p → ℝ => errETilde Q F D i j) := fun i j => by
        simp only [errETilde, Matrix.of_apply]
        split_ifs
        · exact measurable_const
        · simp only [frobInner_eq_sum, tracelessCentered, Matrix.sub_apply]
          exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
            (((tracelessAtom_measurable Q a b).comp (measurable_pi_apply i)).sub measurable_const).mul
              (((tracelessAtom_measurable Q a b).comp (measurable_pi_apply j)).sub measurable_const)
      have htr_e : ∀ D : Fin n → Fin p → ℝ,
          (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l * errETilde Q F D l i := by
        intro D
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      simp_rw [htr_e]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
          (((hE_m i j).mul (hE_m j k)).mul (hE_m k l)).mul (hE_m l i)
    have htr_nn : ∀ D : Fin n → Fin p → ℝ,
        0 ≤ (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace := fun D => by
      have hHerm : (errETilde Q F D).IsHermitian := by
        ext i j; simp only [Matrix.conjTranspose_apply, errETilde, Matrix.of_apply, star_trivial, eq_comm]
        split_ifs
        · rfl
        · exact frobInner_comm _ _
      exact (pow_nonneg (opNorm_nonneg _) 4).trans (opNorm_pow_four_le_trace (by omega) hHerm)
    haveI : IsProbabilityMeasure (condAtomsMeasure p n F) := by
      unfold condAtomsMeasure; infer_instance
    have htr_int : Integrable (fun D : Fin n → Fin p → ℝ =>
        (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace)
        (condAtomsMeasure p n F) := by
      refine (integrable_const ((n : ℝ) ^ 4 * 256)).mono' htr_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun D => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (htr_nn D)]
      have hE_abs : ∀ i j, |errETilde Q F D i j| ≤ 4 := fun i j => by
        simp only [errETilde, Matrix.of_apply]; split_ifs
        · norm_num
        · have h1 := abs_dotProduct_le_euclidNorm_mul
            (fun r : Fin (q * q) => tracelessCentered Q F (D i) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
            (fun r : Fin (q * q) => tracelessCentered Q F (D j) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
          have hdot := vec_frobInner (tracelessCentered Q F (D i)) (tracelessCentered Q F (D j))
          have hn' : ∀ d, euclidNorm (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) ≤ 2 := fun d => by
            have hsq : euclidNorm (fun r : Fin (q * q) => tracelessCentered Q F d (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) ^ 2 ≤ 2 ^ 2 := by
              rw [euclidNorm_sq, vec_euclidNormSq]
              linarith [frobNormSq_tracelessCentered_le_four hq2 hqp hQ hF hpτ d]
            exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
          rw [hdot] at h1
          exact h1.trans (by nlinarith [hn' (D i), hn' (D j), euclidNorm_nonneg (fun r : Fin (q * q) => tracelessCentered Q F (D i) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)])
      have htr_e : (errETilde Q F D * errETilde Q F D * errETilde Q F D * errETilde Q F D).trace =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l * errETilde Q F D l i := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [htr_e]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              errETilde Q F D i j * errETilde Q F D j k * errETilde Q F D k l * errETilde Q F D l i
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, ∑ _l : Fin n, (256 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_mul]
            have h1 := hE_abs i j; have h2 := hE_abs j k; have h3 := hE_abs k l; have h4 := hE_abs l i
            have h12 : |errETilde Q F D i j| * |errETilde Q F D j k| ≤ 16 := by nlinarith [abs_nonneg (errETilde Q F D i j), abs_nonneg (errETilde Q F D j k)]
            have h34 : |errETilde Q F D k l| * |errETilde Q F D l i| ≤ 16 := by nlinarith [abs_nonneg (errETilde Q F D k l), abs_nonneg (errETilde Q F D l i)]
            nlinarith [mul_nonneg (abs_nonneg (errETilde Q F D i j)) (abs_nonneg (errETilde Q F D j k)),
              mul_nonneg (abs_nonneg (errETilde Q F D k l)) (abs_nonneg (errETilde Q F D l i))]
        _ = (n : ℝ) ^ 4 * 256 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := condAtomsMeasure p n F)
      htr_meas.ennreal_ofReal.aemeasurable (ENNReal.ofReal thr)
    rw [← ofReal_integral_eq_lintegral_ofReal htr_int (Filter.Eventually.of_forall htr_nn)] at hmarkov
    have htr_le := integral_trace_errETilde_pow_four_le (n := n) hq2 hqp hQ hF hpτ
    have hmul : ENNReal.ofReal thr * condAtomsMeasure p n F E2 ≤
        ENNReal.ofReal (256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 + 512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 +
          60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4) :=
      (mul_le_mul_right (measure_mono hE2_sub) _).trans
        (hmarkov.trans (ENNReal.ofReal_le_ofReal htr_le))
    calc condAtomsMeasure p n F E2
        = ENNReal.ofReal thr⁻¹ * (ENNReal.ofReal thr * condAtomsMeasure p n F E2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hthr_pos),
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal thr⁻¹ * ENNReal.ofReal (256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 +
            512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 + 60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4) :=
          mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.sqrt (p : ℝ) * (256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 +
            512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 + 60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hinv : thr⁻¹ = Real.sqrt (p : ℝ) := by
            dsimp only [thr]; rw [Real.rpow_neg (by linarith), inv_inv, ← Real.sqrt_eq_rpow]
          rw [hinv]
      _ ≤ ENNReal.ofReal (2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          -- Bound each term using `q ≥ p/2`, `n ≤ p (log p)²`, and `(log p)² ≤ p`
          have hlp2_le_p : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by
            have h1 : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ) := by
              linarith [hbig, sq_nonneg (Real.log (p : ℝ))]
            have h2 : (p : ℝ) ^ (5 / 8 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            rw [Real.rpow_one] at h2; linarith
          have hq4_ge : (p : ℝ) ^ 4 / 16 ≤ (q : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (p : ℝ) / 2) hq_lo 4
            linarith [show ((p : ℝ) / 2) ^ 4 = (p : ℝ) ^ 4 / 16 by ring]
          have hq6_ge : (p : ℝ) ^ 6 / 64 ≤ (q : ℝ) ^ 6 := by
            have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (p : ℝ) / 2) hq_lo 6
            linarith [show ((p : ℝ) / 2) ^ 6 = (p : ℝ) ^ 6 / 64 by ring]
          have ht1 : 256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 ≤ 16384 * Real.log (p : ℝ) ^ 6 / (p : ℝ) := by
            have hn4 : (n : ℝ) ^ 4 ≤ (p : ℝ) ^ 5 * Real.log (p : ℝ) ^ 6 := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_hi 4
              rw [mul_pow] at h1
              calc (n : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 * (Real.log (p : ℝ) ^ 2) ^ 4 := h1
                _ = (p : ℝ) ^ 4 * Real.log (p : ℝ) ^ 2 * Real.log (p : ℝ) ^ 6 := by ring
                _ ≤ (p : ℝ) ^ 4 * (p : ℝ) * Real.log (p : ℝ) ^ 6 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlp2_le_p (by positivity))
                      (by positivity)
                _ = (p : ℝ) ^ 5 * Real.log (p : ℝ) ^ 6 := by ring
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 256 * (n : ℝ) ^ 4 * (p : ℝ) ≤ 256 * ((p : ℝ) ^ 5 * Real.log (p : ℝ) ^ 6) * (p : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn4 (by norm_num)) (by linarith)
              _ = 16384 * Real.log (p : ℝ) ^ 6 * ((p : ℝ) ^ 6 / 64) := by ring
              _ ≤ 16384 * Real.log (p : ℝ) ^ 6 * (q : ℝ) ^ 6 :=
                  mul_le_mul_of_nonneg_left hq6_ge (by positivity)
          have ht2 : 512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 ≤ 8192 * Real.log (p : ℝ) ^ 6 / (p : ℝ) := by
            have hn3 : (n : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 * Real.log (p : ℝ) ^ 6 := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_hi 3
              rw [mul_pow] at h1; linarith [show (Real.log (p : ℝ) ^ 2) ^ 3 = Real.log (p : ℝ) ^ 6 by ring]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 512 * (n : ℝ) ^ 3 * (p : ℝ) ≤ 512 * ((p : ℝ) ^ 3 * Real.log (p : ℝ) ^ 6) * (p : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn3 (by norm_num)) (by linarith)
              _ = 8192 * Real.log (p : ℝ) ^ 6 * ((p : ℝ) ^ 4 / 16) := by ring
              _ ≤ 8192 * Real.log (p : ℝ) ^ 6 * (q : ℝ) ^ 4 :=
                  mul_le_mul_of_nonneg_left hq4_ge (by positivity)
          have ht3 : 60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4 ≤ 960000 * Real.log (p : ℝ) ^ 6 / (p : ℝ) := by
            have hn2 : (n : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 * Real.log (p : ℝ) ^ 6 := by
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_hi 2
              rw [mul_pow] at h1
              have hge1 : (1 : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by nlinarith
              calc (n : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * (Real.log (p : ℝ) ^ 2) ^ 2 := h1
                _ ≤ (p : ℝ) ^ 2 * (Real.log (p : ℝ) ^ 2) ^ 2 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) :=
                    le_mul_of_one_le_right (by positivity) hge1
                _ = (p : ℝ) ^ 3 * Real.log (p : ℝ) ^ 6 := by ring
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 60000 * (n : ℝ) ^ 2 * (p : ℝ) ≤ 60000 * ((p : ℝ) ^ 3 * Real.log (p : ℝ) ^ 6) * (p : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 (by norm_num)) (by linarith)
              _ = 960000 * Real.log (p : ℝ) ^ 6 * ((p : ℝ) ^ 4 / 16) := by ring
              _ ≤ 960000 * Real.log (p : ℝ) ^ 6 * (q : ℝ) ^ 4 :=
                  mul_le_mul_of_nonneg_left hq4_ge (by positivity)
          have hsum_bd : 256 * (n : ℝ) ^ 4 / (q : ℝ) ^ 6 + 512 * (n : ℝ) ^ 3 / (q : ℝ) ^ 4 +
              60000 * (n : ℝ) ^ 2 / (q : ℝ) ^ 4 ≤ 2000000 * Real.log (p : ℝ) ^ 6 / (p : ℝ) := by
            have : (16384 + 8192 + 960000 : ℝ) * Real.log (p : ℝ) ^ 6 / (p : ℝ) ≤
                2000000 * Real.log (p : ℝ) ^ 6 / (p : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                (by linarith)
            linarith [show 16384 * Real.log (p : ℝ) ^ 6 / (p : ℝ) +
              8192 * Real.log (p : ℝ) ^ 6 / (p : ℝ) + 960000 * Real.log (p : ℝ) ^ 6 / (p : ℝ) =
              (16384 + 8192 + 960000 : ℝ) * Real.log (p : ℝ) ^ 6 / (p : ℝ) by ring]
          have hsp_eq : Real.sqrt (p : ℝ) * (2000000 * Real.log (p : ℝ) ^ 6 / (p : ℝ)) =
              2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ) := by
            have hsp_pos : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
            rw [mul_div_assoc', div_eq_div_iff (by linarith) hsp_pos]
            calc Real.sqrt (p : ℝ) * (2000000 * Real.log (p : ℝ) ^ 6) * Real.sqrt (p : ℝ)
                = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * (2000000 * Real.log (p : ℝ) ^ 6) := by ring
              _ = (p : ℝ) * (2000000 * Real.log (p : ℝ) ^ 6) := by rw [Real.mul_self_sqrt (by linarith)]
              _ = 2000000 * Real.log (p : ℝ) ^ 6 * (p : ℝ) := by ring
          rw [← hsp_eq]
          exact mul_le_mul_of_nonneg_left hsum_bd (Real.sqrt_nonneg _)
  calc condAtomsMeasure p n F _
      ≤ condAtomsMeasure p n F (E1 ∪ E2) := measure_mono hsub
    _ ≤ condAtomsMeasure p n F E1 + condAtomsMeasure p n F E2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) +
          ENNReal.ofReal (2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) :=
          add_le_add (condAtomsMeasure_errE_sub_errETilde_tail (by omega) hq2 hqp hn1 hQ hF hpτ) hE2
    _ = ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ +
          2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end OverICARecoveryThreshold
