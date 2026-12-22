/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.InverseGramFit
public import OverICARecoveryThreshold.GaussianScoreScale
public import OverICARecoveryThreshold.TopGramConcentration

/-!
# Section 4 (Step 4.3): Gaussian bulk fit `R_bulk` and conditional slice bound

For any fixed good Gaussian objective `G ∈ GoodGaussObj p` and any fixed good top set
`(S, D_+)`, constructs the fitted bulk matrix `R_bulk` and proves:
1. Exact bulk-gap interpolation `gauss_Rbulk_fit`.
2. Deterministic `PosDef` criterion `gauss_Rbulk_posDef_det`.
3. Uniform conditional slice probability bound `gauss_bulk_slice_bound` under
   `condAtomsMeasure p n F_G`, combining Lemma 3.3, Lemma 3.4, Lemma 3.5, and Step 4.3(1)–(4).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Gaussian threshold, bulk matrix construction, and exact fit -/

/-- Step 4.2 deterministic threshold `τ_1(p) = √(log p) / 120`. -/
noncomputable def gaussTau (p : ℕ) : ℝ :=
  Real.sqrt (Real.log (p : ℝ)) / 120

/-- Step 4.2 exponent `γ_1 = 1 / 38400`. -/
noncomputable def gaussGamma : ℝ := 1 / 38400

/-- Bulk conditioning set `F_G = {d : dᵀ Ĝ d < τ_1(p)}`. -/
def gaussBulkSet (p : ℕ) (G : Matrix (Fin p) (Fin p) ℝ) : Set (Fin p → ℝ) :=
  {d : Fin p → ℝ | d ⬝ᵥ (normG G).mulVec d < gaussTau p}

lemma gaussBulkSet_measurableSet (p : ℕ) (G : Matrix (Fin p) (Fin p) ℝ) :
    MeasurableSet (gaussBulkSet p G) := by
  have hc : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ (normG G).mulVec d) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact hc.measurable measurableSet_Iio

/-- Raw bulk residual `f_b = r̂_b - 1` for the Gaussian law, where
    `r̂_b = (1 - c_b/c_* - d_bᵀ S_top d_b / c_*) / (1 - ‖P_top d_b‖₂²)`. -/
noncomputable def gaussBulkF {p m n : ℕ} (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Dneg : Fin n → Fin p → ℝ) (b : Fin n) : ℝ :=
  ((1 - (Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar -
      (Dneg b ⬝ᵥ Stop.mulVec (Dneg b)) / cStar) /
    (1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)))) - 1

/-- Residual `η_b = f_b - (-c_b / c_*)`. -/
noncomputable def gaussBulkEta {p m n : ℕ} (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Dneg : Fin n → Fin p → ℝ) (b : Fin n) : ℝ :=
  (1 - (Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar) *
    (euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) /
      (1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)))) -
    (Dneg b ⬝ᵥ Stop.mulVec (Dneg b)) /
      (cStar * (1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))))

lemma gaussBulkF_eq_sub_add_eta {p m n : ℕ} (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ}
    (hc : cStar ≠ 0) (Dpos : Fin m → Fin p → ℝ) (Dneg : Fin n → Fin p → ℝ) (b : Fin n)
    (hden : 1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≠ 0) :
    gaussBulkF Ghat Stop cStar Dpos Dneg b =
      -(Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar + gaussBulkEta Ghat Stop cStar Dpos Dneg b := by
  unfold gaussBulkF gaussBulkEta
  field_simp [hc, hden]
  ring

/-- Fitted bulk matrix `R_bulk = (1 + f̄) I_q + ∑_b β_b ŷ_b ŷ_bᵀ` with `β = G_ŷ⁻¹ (f - f̄ 1)`. -/
noncomputable def gaussRbulk {p m q n : ℕ} (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ) (Dneg : Fin n → Fin p → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  let y : Fin n → Fin q → ℝ := fun b => projUnit Q (Dneg b)
  let f : Fin n → ℝ := gaussBulkF Ghat Stop cStar Dpos Dneg
  let fbar : ℝ := (n : ℝ)⁻¹ * ∑ b : Fin n, f b
  let ξ : Fin n → ℝ := fun b => f b - fbar
  let β : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ
  (1 + fbar) • (1 : Matrix (Fin q) (Fin q) ℝ) + ∑ b : Fin n, β b • rankOneMat (y b)

lemma gaussRbulk_isHermitian {p m q n : ℕ} (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ) (Dneg : Fin n → Fin p → ℝ) :
    (gaussRbulk Ghat Stop cStar Dpos Q Dneg).IsHermitian := by
  unfold gaussRbulk
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).add (weighted_sum_rankOne_isHermitian _ _)

/-- Exact bulk interpolation for `gaussRbulk`: whenever `G_ŷ` is invertible, `m + q = p`,
    `Q = orthComplementCols p q (perpProjMat Dpos)`, `d_b ∈ S^{p-1}`, and `‖P_top d_b‖₂² < 1`,
    `(Qᵀ d_b)ᵀ (c_* R_bulk) (Qᵀ d_b) = c_* - d_bᵀ Ĝ d_b - d_bᵀ S_top d_b`. -/
lemma gaussRbulk_fit {p m q n : ℕ} (hq : 1 ≤ q) (hmq : m + q = p)
    (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (Dpos : Fin m → Fin p → ℝ) (hdet : IsUnit (gramMat Dpos).det)
    (Dneg : Fin n → Fin p → ℝ) (hDneg : ∀ b, Dneg b ∈ unitSphere p)
    (hproj_lt1 : ∀ b, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hGinvR : let Q := orthComplementCols p q (perpProjMat Dpos)
      gramSqMat (fun b => projUnit Q (Dneg b)) * (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let Rbulk := gaussRbulk Ghat Stop cStar Dpos Q Dneg
    ∀ b : Fin n,
      (Qᵀ.mulVec (Dneg b)) ⬝ᵥ (cStar • Rbulk).mulVec (Qᵀ.mulVec (Dneg b)) =
        cStar - Dneg b ⬝ᵥ Ghat.mulVec (Dneg b) - Dneg b ⬝ᵥ Stop.mulVec (Dneg b) := by
  intro Q Rbulk b
  have hq0 : 0 < q := by omega
  let y : Fin n → Fin q → ℝ := fun a => projUnit Q (Dneg a)
  let f : Fin n → ℝ := gaussBulkF Ghat Stop cStar Dpos Dneg
  let fbar : ℝ := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
  let ξ : Fin n → ℝ := fun a => f a - fbar
  let β : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ
  have hy_sph : ∀ a, y a ∈ unitSphere q := fun a => projUnit_mem_unitSphere hq0 Q (Dneg a)
  -- First compute `y b ⬝ᵥ Rbulk.mulVec (y b) = 1 + f b`
  have hquad_y : y b ⬝ᵥ Rbulk.mulVec (y b) = 1 + f b := by
    dsimp only [Rbulk, gaussRbulk]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp (hy_sph b), mul_one,
      quadForm_weighted_sum_rankOne]
    have hGβ : ∑ j : Fin n, β j * (y b ⬝ᵥ y j) ^ 2 = ξ b := by
      have h1 := congrFun (show (gramSqMat y).mulVec β = ξ by
        dsimp only [β]; rw [Matrix.mulVec_mulVec, hGinvR, Matrix.one_mulVec]) b
      simpa [Matrix.mulVec, dotProduct, gramSqMat, Matrix.of_apply, mul_comm] using h1
    rw [hGβ]; dsimp only [ξ]; ring
  -- Relate `Qᵀ d_b` to `‖Qᵀ d_b‖₂ · y b`
  have hnorm_Q : euclidNormSq (Qᵀ.mulVec (Dneg b)) =
      1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) := by
    have hpyth := euclidNormSq_perp_eq_sub_top hmq hdet (Dneg b)
    rw [mem_unitSphere_iff.mp (hDneg b)] at hpyth
    exact hpyth
  have hnorm_pos : 0 < euclidNormSq (Qᵀ.mulVec (Dneg b)) := by linarith [hproj_lt1 b]
  have hQne : Qᵀ.mulVec (Dneg b) ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt hnorm_pos)
  have hQ_eq : Qᵀ.mulVec (Dneg b) = euclidNorm (Qᵀ.mulVec (Dneg b)) • y b := by
    dsimp only [y, projUnit]
    rw [unitNormalize_of_ne_zero hQne, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (euclidNorm_pos_of_ne_zero hQne)), one_smul]
  rw [hQ_eq, Matrix.mulVec_smul, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hmul_sq : euclidNorm (Qᵀ.mulVec (Dneg b)) *
      (cStar * (euclidNorm (Qᵀ.mulVec (Dneg b)) * (y b ⬝ᵥ Rbulk.mulVec (y b)))) =
      cStar * euclidNormSq (Qᵀ.mulVec (Dneg b)) * (y b ⬝ᵥ Rbulk.mulVec (y b)) := by
    rw [← euclidNorm_sq]; ring
  rw [hmul_sq, hquad_y, hnorm_Q]
  dsimp only [f, gaussBulkF]
  have hden : 1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≠ 0 := by linarith [hproj_lt1 b]
  field_simp [ne_of_gt hcStar, hden]; ring

/-! ## 2. Deterministic PosDef criterion for `gaussRbulk` -/

/-- Deterministic Rayleigh-quotient lower bound `1/4 ≤ vᵀ R_bulk v` on `S^{q-1}` (Step 4.4). -/
lemma gaussRbulk_quadForm_ge_det {p m q n : ℕ} (hq : 64 ≤ q) (hn : 1 ≤ n)
    (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) (Dneg : Fin n → Fin p → ℝ)
    {τ : ℝ}
    (hGinvL : (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ *
      gramSqMat (fun b => projUnit Q (Dneg b)) = 1)
    (hGinvR : gramSqMat (fun b => projUnit Q (Dneg b)) *
      (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1)
    (hproj_lt1 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    -- 1. Main weighted concentration + bias for `w(d) = max(dᵀ Ĝ d, -τ) / c_*`
    (hW_op : opNorm (weightedW Q (fun d => max (d ⬝ᵥ Ghat.mulVec d) (-τ) / cStar) F Dneg) ≤ 1 / 2)
    (hMean_op : opNorm ((n : ℝ) • condMeanMat Q
      (fun d => max (d ⬝ᵥ Ghat.mulVec d) (-τ) / cStar) F) ≤ 1 / 16)
    -- 2. Scalar shift `|f̄| ≤ 1/32` and small-term `‖∑ (η_b - f̄) P_b‖_op ≤ 1/32`
    (hfbar : |(n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkF Ghat Stop cStar Dpos Dneg b| ≤ 1 / 32)
    (hη_op : opNorm (∑ b : Fin n, (gaussBulkEta Ghat Stop cStar Dpos Dneg b -
        (n : ℝ)⁻¹ * ∑ a : Fin n, gaussBulkF Ghat Stop cStar Dpos Dneg a) •
        rankOneMat (projUnit Q (Dneg b))) ≤ 1 / 32)
    -- 3. Inverse-Gram error `‖∑ δ_b P_b‖_op ≤ 1/32`
    (hδ_op :
      let y := fun b => projUnit Q (Dneg b)
      let f := gaussBulkF Ghat Stop cStar Dpos Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      let ξ := fun b => f b - fbar
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
      opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) ≤ 1 / 32) :
    ∀ v ∈ unitSphere q, (1 / 4 : ℝ) ≤ v ⬝ᵥ (gaussRbulk Ghat Stop cStar Dpos Q Dneg).mulVec v := by
  intro v hv
  have hq0 : 0 < q := by omega
  have hqR : (64 : ℝ) ≤ q := by exact_mod_cast hq
  let y : Fin n → Fin q → ℝ := fun b => projUnit Q (Dneg b)
  let f : Fin n → ℝ := gaussBulkF Ghat Stop cStar Dpos Dneg
  let fbar : ℝ := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
  let ξ : Fin n → ℝ := fun b => f b - fbar
  let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  let δ : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
  let w : (Fin p → ℝ) → ℝ := fun d => max (d ⬝ᵥ Ghat.mulVec d) (-τ) / cStar
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_le : r ≤ 64 / 63 := by dsimp only [r]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- Expand `vᵀ R_bulk v` using `β = r ξ + δ` and `ξ_b = -c_b/c_* + (η_b - f̄)`
  have hv1 : v ⬝ᵥ v = 1 := by rw [← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv]
  have hβ_eq : ∀ b : Fin n, (gramSqMat y)⁻¹.mulVec ξ b =
      r * (-(Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar) +
      r * (gaussBulkEta Ghat Stop cStar Dpos Dneg b - fbar) + δ b := fun b => by
    have hfb := gaussBulkF_eq_sub_add_eta Ghat Stop (ne_of_gt hcStar) Dpos Dneg b
      (by linarith [hproj_lt1 b])
    have h1 : (gramSqMat y)⁻¹.mulVec ξ b = r * ξ b + δ b := by
      dsimp only [δ]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]; dsimp only [ξ, f]; rw [hfb]; ring
  have hquad_R : v ⬝ᵥ (gaussRbulk Ghat Stop cStar Dpos Q Dneg).mulVec v =
      (1 + fbar) +
      r * ∑ b : Fin n, (-(Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar) * (v ⬝ᵥ y b) ^ 2 +
      r * (v ⬝ᵥ (∑ b : Fin n, (gaussBulkEta Ghat Stop cStar Dpos Dneg b - fbar) • rankOneMat (y b)).mulVec v) +
      v ⬝ᵥ (∑ b : Fin n, δ b • rankOneMat (y b)).mulVec v := by
    unfold gaussRbulk
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hv1, mul_one, quadForm_weighted_sum_rankOne, quadForm_weighted_sum_rankOne,
      quadForm_weighted_sum_rankOne]
    have hsum : ∑ b : Fin n, (gramSqMat y)⁻¹.mulVec ξ b * (v ⬝ᵥ y b) ^ 2 =
        r * ∑ b : Fin n, (-(Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar) * (v ⬝ᵥ y b) ^ 2 +
        r * ∑ b : Fin n, (gaussBulkEta Ghat Stop cStar Dpos Dneg b - fbar) * (v ⬝ᵥ y b) ^ 2 +
        ∑ b : Fin n, δ b * (v ⬝ᵥ y b) ^ 2 := by
      simp_rw [hβ_eq, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hfin := congrArg ((1 + fbar) + ·) hsum
    dsimp only [y, f, fbar, ξ] at hfin
    linarith
  rw [hquad_R]
  -- Pointwise one-sided lower bound `-c_b / c_* ≥ -w(d_b)`
  have hmain_lo : -(9 / 16 : ℝ) ≤
      ∑ b : Fin n, (-(Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar) * (v ⬝ᵥ y b) ^ 2 := by
    have hpt : ∀ b : Fin n,
        (-w (Dneg b)) * (v ⬝ᵥ y b) ^ 2 ≤
          (-(Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar) * (v ⬝ᵥ y b) ^ 2 := fun b => by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [w]
      have hmax : Dneg b ⬝ᵥ Ghat.mulVec (Dneg b) ≤ max (Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) (-τ) :=
        le_max_left _ _
      have hdiv : (Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) / cStar ≤
          max (Dneg b ⬝ᵥ Ghat.mulVec (Dneg b)) (-τ) / cStar :=
        div_le_div_of_nonneg_right hmax hcStar.le
      linarith [neg_div cStar (Dneg b ⬝ᵥ Ghat.mulVec (Dneg b))]
    have hsum_w : ∑ b : Fin n, w (Dneg b) * (v ⬝ᵥ y b) ^ 2 =
        v ⬝ᵥ (weightedW Q w F Dneg).mulVec v + v ⬝ᵥ ((n : ℝ) • condMeanMat Q w F).mulVec v := by
      have hsplit : ∑ b : Fin n, w (Dneg b) • rankOneMat (y b) =
          weightedW Q w F Dneg + (n : ℝ) • condMeanMat Q w F := by
        unfold weightedW; simp only [y]; abel
      rw [← quadForm_weighted_sum_rankOne, hsplit, Matrix.add_mulVec, dotProduct_add]
    have hw1 := (abs_le.mp (by
      have h := abs_quadForm_le_opNorm (weightedW Q w F Dneg) v
      rwa [mem_unitSphere_iff.mp hv, mul_one] at h)).2
    have hw2 := (abs_le.mp (by
      have h := abs_quadForm_le_opNorm ((n : ℝ) • condMeanMat Q w F) v
      rwa [mem_unitSphere_iff.mp hv, mul_one] at h)).2
    have hsum_le : ∑ b : Fin n, w (Dneg b) * (v ⬝ᵥ y b) ^ 2 ≤ 9 / 16 := by linarith
    have hneg_ge : -(9 / 16 : ℝ) ≤ ∑ b : Fin n, (-w (Dneg b)) * (v ⬝ᵥ y b) ^ 2 := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]; linarith
    exact hneg_ge.trans (Finset.sum_le_sum fun b _ => hpt b)
  have hη_lo : -(1 / 32 : ℝ) ≤
      v ⬝ᵥ (∑ b : Fin n, (gaussBulkEta Ghat Stop cStar Dpos Dneg b - fbar) • rankOneMat (y b)).mulVec v := by
    have h := (abs_le.mp (by
      have h' := abs_quadForm_le_opNorm
        (∑ b : Fin n, (gaussBulkEta Ghat Stop cStar Dpos Dneg b - fbar) • rankOneMat (y b)) v
      rwa [mem_unitSphere_iff.mp hv, mul_one] at h')).1
    linarith
  have hδ_lo : -(1 / 32 : ℝ) ≤ v ⬝ᵥ (∑ b : Fin n, δ b • rankOneMat (y b)).mulVec v := by
    have h := (abs_le.mp (by
      have h' := abs_quadForm_le_opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) v
      rwa [mem_unitSphere_iff.mp hv, mul_one] at h')).1
    linarith
  have hfbar_lo : -(1 / 32 : ℝ) ≤ fbar := (abs_le.mp hfbar).1
  nlinarith

/-- Deterministic `R_bulk ≻ 0` assembly for Step 4.4 (`λ_min(R_bulk) ≥ 1/4`). -/
lemma gaussRbulk_posDef_det {p m q n : ℕ} (hq : 64 ≤ q) (hn : 1 ≤ n)
    (Ghat Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (F : Set (Fin p → ℝ)) (Dneg : Fin n → Fin p → ℝ)
    {τ : ℝ}
    (hGinvL : (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ *
      gramSqMat (fun b => projUnit Q (Dneg b)) = 1)
    (hGinvR : gramSqMat (fun b => projUnit Q (Dneg b)) *
      (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1)
    (hproj_lt1 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hW_op : opNorm (weightedW Q (fun d => max (d ⬝ᵥ Ghat.mulVec d) (-τ) / cStar) F Dneg) ≤ 1 / 2)
    (hMean_op : opNorm ((n : ℝ) • condMeanMat Q
      (fun d => max (d ⬝ᵥ Ghat.mulVec d) (-τ) / cStar) F) ≤ 1 / 16)
    (hfbar : |(n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkF Ghat Stop cStar Dpos Dneg b| ≤ 1 / 32)
    (hη_op : opNorm (∑ b : Fin n, (gaussBulkEta Ghat Stop cStar Dpos Dneg b -
        (n : ℝ)⁻¹ * ∑ a : Fin n, gaussBulkF Ghat Stop cStar Dpos Dneg a) •
        rankOneMat (projUnit Q (Dneg b))) ≤ 1 / 32)
    (hδ_op :
      let y := fun b => projUnit Q (Dneg b)
      let f := gaussBulkF Ghat Stop cStar Dpos Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      let ξ := fun b => f b - fbar
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
      opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) ≤ 1 / 32) :
    (gaussRbulk Ghat Stop cStar Dpos Q Dneg).PosDef :=
  posDef_of_hermitian_quadForm_ge (gaussRbulk_isHermitian _ _ _ _ _ _) (by norm_num : (0 : ℝ) < 1 / 4)
    (gaussRbulk_quadForm_ge_det hq hn Ghat Stop hcStar Dpos Q F Dneg hGinvL hGinvR hproj_lt1
      hW_op hMean_op hfbar hη_op hδ_op)

/-! ## 3. Deterministic expectation-bias bounds for Step 4.3(2) & (4) -/

private lemma gauss_condMeanMat_term3 {p m q : ℕ} (hp : 64 ≤ p) (hq : 2 ≤ q)
    (hmq : m + q = p) {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q)
    (hc4_int : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 4) (sphereMeasure p))
    (hc4_le : (∫ d : Fin p → ℝ, (d ⬝ᵥ (normG G).mulVec d) ^ 4 ∂(sphereMeasure p)) ≤ 15)
    (hy8_int : Integrable (fun d : Fin p → ℝ => ((v ⬝ᵥ projUnit (orthComplementCols p q (perpProjMat Dpos)) d) ^ 2) ^ 4) (sphereMeasure p))
    (hy8_le : (∫ d : Fin p → ℝ, ((v ⬝ᵥ projUnit (orthComplementCols p q (perpProjMat Dpos)) d) ^ 2) ^ 4 ∂(sphereMeasure p)) ≤ 105 / (q : ℝ) ^ 4) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let F := gaussBulkSet p G
    let c : (Fin p → ℝ) → ℝ := fun d => d ⬝ᵥ (normG G).mulVec d
    let ctilde : (Fin p → ℝ) → ℝ := fun d => max (c d) (-gaussTau p)
    let pτ' := (sphereMeasure p {d : Fin p → ℝ | gaussTau p ≤ |c d|}).toReal
    Integrable (fun d => (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) ∧
    |∫ d, (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)| ≤
      16 * Real.sqrt pτ' / (q : ℝ) := by
  intro Q F c ctilde pτ'
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqp : q ≤ p := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨_, _, _, hopG, _⟩ := goodGaussObj_props (by omega) hG
  obtain ⟨hQTQ, _, _, _⟩ := orthComplementCols_props hmq hdet
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  have hQ_proj_mp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQTQ
  have hc_cont : Continuous c := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hct_meas : Measurable ctilde := hc_cont.measurable.max measurable_const
  have hc_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |c d| ≤ 10 * Real.sqrt (p : ℝ) := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
    have h1 := abs_quadForm_le_opNorm (normG G) d
    rw [mem_unitSphere_iff.mp hd, mul_one] at h1
    exact h1.trans hopG
  have hct_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |ctilde d| ≤ 10 * Real.sqrt (p : ℝ) + |gaussTau p| := by
    filter_upwards [hc_ae_bd] with d hd
    dsimp only [ctilde]
    rw [abs_le]; constructor
    · linarith [le_max_right (c d) (-gaussTau p), le_abs_self (gaussTau p), Real.sqrt_nonneg (p : ℝ)]
    · exact max_le ((abs_le.mp hd).2.trans (by linarith [abs_nonneg (gaussTau p)]))
        (by linarith [neg_abs_le (gaussTau p), Real.sqrt_nonneg (p : ℝ)])
  have hvy2_meas : Measurable (fun d : Fin p → ℝ => (v ⬝ᵥ projUnit Q d) ^ 2) :=
    (((continuous_const (y := v)).dotProduct continuous_id).measurable.comp hQ_proj_mp.measurable).pow_const 2
  have hvy2_le1 : ∀ d : Fin p → ℝ, (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 1 := fun d => by
    have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
    rw [hv, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
    rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
  have hct_int_u : Integrable (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) :=
    (integrable_const (10 * Real.sqrt (p : ℝ) + |gaussTau p|)).mono'
      (hct_meas.mul hvy2_meas).aestronglyMeasurable
      (by
        filter_upwards [hct_ae_bd] with d hd
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v ⬝ᵥ projUnit Q d))]
        exact (mul_le_mul hd (hvy2_le1 d) (sq_nonneg _) (by positivity)).trans_eq (mul_one _))
  have ht3_int : Integrable (fun d => (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2)
      (sphereMeasure p) := by
    have h1 : Integrable (fun d => F.indicator ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) := by
      have heq : (fun d => F.indicator ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) =
          F.indicator (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) := by
        funext d; by_cases hd : d ∈ F <;> simp [hd]
      rw [heq]; exact hct_int_u.indicator hF_meas
    have h2 : Integrable (fun d => c d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) :=
      (integrable_const (10 * Real.sqrt (p : ℝ))).mono'
        (hc_cont.measurable.mul hvy2_meas).aestronglyMeasurable
        (by
          filter_upwards [hc_ae_bd] with d hdc
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v ⬝ᵥ projUnit Q d))]
          exact (mul_le_mul hdc (hvy2_le1 d) (sq_nonneg _) (by positivity)).trans_eq (mul_one _))
    exact (h1.sub h2).congr (Filter.Eventually.of_forall fun d => by simp only [Pi.sub_apply]; ring)
  refine ⟨ht3_int, ?_⟩
  set Aτ : Set (Fin p → ℝ) := {d | gaussTau p ≤ |c d|}
  have hAτ_meas : MeasurableSet Aτ :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hc_cont.measurable)
  obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hAτ_meas
  have hpt3 : ∀ d, |(F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2| ≤
      |c d * (v ⬝ᵥ projUnit Q d) ^ 2 * Aτ.indicator (fun _ => (1 : ℝ)) d| := by
    intro d
    by_cases hA : d ∈ Aτ
    · rw [Set.indicator_of_mem hA, mul_one, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hdF : d ∈ F
      · rw [Set.indicator_of_mem hdF]
        dsimp only [ctilde]
        have htau_nn : 0 ≤ gaussTau p := by unfold gaussTau; positivity
        by_cases hneg : -gaussTau p ≤ c d
        · rw [max_eq_left hneg, sub_self, abs_zero]; exact abs_nonneg _
        · push Not at hneg
          rw [max_eq_right hneg.le, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
          linarith
      · rw [Set.indicator_of_notMem hdF, zero_sub, abs_neg]
    · have hlt : |c d| < gaussTau p := not_le.mp hA
      have hdF : d ∈ F := (abs_lt.mp hlt).2
      have hge : -gaussTau p ≤ c d := (abs_lt.mp hlt).1.le
      rw [Set.indicator_of_mem hdF]
      dsimp only [ctilde]
      rw [max_eq_left hge, sub_self, zero_mul, abs_zero]
      exact abs_nonneg _
  have hhold := integral_abs_mul_three_le_holder442 (μ := sphereMeasure p)
    hc_cont.aestronglyMeasurable hvy2_meas.aestronglyMeasurable
    ((measurable_const (a := (1 : ℝ))).indicator hAτ_meas).aestronglyMeasurable
    hc4_int hy8_int hind_int
  have hdom_int : Integrable (fun d => |c d * (v ⬝ᵥ projUnit Q d) ^ 2 * Aτ.indicator (fun _ => (1 : ℝ)) d|)
      (sphereMeasure p) := by
    have h1 : Integrable (fun d => |c d * (v ⬝ᵥ projUnit Q d) ^ 2| * |Aτ.indicator (fun _ => (1 : ℝ)) d|)
        (sphereMeasure p) :=
      integrable_mul_of_sq
        (continuous_abs.measurable.comp (hc_cont.measurable.mul hvy2_meas)).aestronglyMeasurable
        (continuous_abs.measurable.comp
          ((measurable_const (a := (1 : ℝ))).indicator hAτ_meas)).aestronglyMeasurable
        (by
          have hsq := integrable_mul_of_sq (hc_cont.measurable.pow_const 2).aestronglyMeasurable
            (hvy2_meas.pow_const 2).aestronglyMeasurable
            (by convert hc4_int using 1; funext d; ring)
            (by convert hy8_int using 1; funext d; ring)
          convert hsq using 1; funext d; rw [sq_abs, mul_pow])
        (by convert hind_int using 1; funext d; exact sq_abs _)
    exact h1.congr (Filter.Eventually.of_forall fun d => (abs_mul _ _).symm)
  have hA : (∫ d, c d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (∫ d, c d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ (15 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hc4_le (by norm_num)
      _ ≤ ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hB : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) := by
    have h1 : 105 / (q : ℝ) ^ 4 ≤ (4 / (q : ℝ)) ^ 4 := by
      rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc _ ≤ (105 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy8_le (by norm_num)
      _ ≤ ((4 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 4 / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc |∫ d, (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)|
      ≤ ∫ d, |(F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2| ∂(sphereMeasure p) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ d, |c d * (v ⬝ᵥ projUnit Q d) ^ 2 * Aτ.indicator (fun _ => (1 : ℝ)) d| ∂(sphereMeasure p) :=
        integral_mono ht3_int.abs hdom_int hpt3
    _ ≤ _ := hhold
    _ ≤ 2 * (4 / (q : ℝ)) * Real.sqrt pτ' := by
        rw [hind_eq, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by norm_num))
          (Real.sqrt_nonneg _)
    _ ≤ 16 * Real.sqrt pτ' / (q : ℝ) := by
        have : 0 ≤ Real.sqrt pτ' / (q : ℝ) := by positivity
        linarith only [this, show 2 * (4 / (q : ℝ)) * Real.sqrt pτ' = 8 * (Real.sqrt pτ' / (q : ℝ)) by ring,
          show 16 * Real.sqrt pτ' / (q : ℝ) = 16 * (Real.sqrt pτ' / (q : ℝ)) by ring]

/-- Step 4.3(2) unconditioned + projection + truncation bias bound for `w(d) = max(dᵀ Ĝ d, -τ) / c_*`:
    for every `v ∈ S^{q-1}`,
    `|𝔼_cond[w(d) (v · ŷ)²]| ≤ (2 / c_*) * (20 / p^{3/2} + 16 m / (p q) + 16 √p_τ' / q)`. -/
lemma gauss_condMeanMat_opNorm_le {p m q n : ℕ} (hp : 64 ≤ p) (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hmq : m + q = p) {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    {cStar : ℝ} (hcStar : 0 < cStar)
    (hpτ : 1 - (sphereMeasure p (gaussBulkSet p G)).toReal ≤ 1 / 2) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let F := gaussBulkSet p G
    let pτ' := (sphereMeasure p {d : Fin p → ℝ | gaussTau p ≤ |d ⬝ᵥ (normG G).mulVec d|}).toReal
    let w : (Fin p → ℝ) → ℝ := fun d => max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p) / cStar
    opNorm ((n : ℝ) • condMeanMat Q w F) ≤
      (2 * (n : ℝ) / cStar) *
        (20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
          16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 16 * Real.sqrt pτ' / (q : ℝ)) := by
  intro Q F pτ' w
  have hp0 : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqp : q ≤ p := by omega
  have hmp_lt : m < p := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨_, _, _, hopG, hfrobG⟩ := goodGaussObj_props (by omega) hG
  obtain ⟨hQTQ, _, _, _⟩ := orthComplementCols_props hmq hdet
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  have hQ_proj_mp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQTQ
  -- `condMeanMat` is symmetric, so bound `|vᵀ ((n : ℝ) • condMeanMat Q w F) v|` for every `v ∈ S^{q-1}`
  have hHerm : ((n : ℝ) • condMeanMat Q w F).IsHermitian := by
    refine Matrix.IsHermitian.smul ?_ (IsSelfAdjoint.all _)
    ext r c; simp only [Matrix.conjTranspose_apply, condMeanMat, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (Filter.Eventually.of_forall fun d => by ring)
  obtain ⟨v, hv, hveq⟩ := opNorm_isHermitian_attained hq0 hHerm
  rw [← hveq]
  -- Relate `vᵀ (condMeanMat Q w F) v` to `∫ d, w d * (v · ŷ)² ∂(condSphereMeasure p F)`
  set c : (Fin p → ℝ) → ℝ := fun d => d ⬝ᵥ (normG G).mulVec d
  set ctilde : (Fin p → ℝ) → ℝ := fun d => max (c d) (-gaussTau p)
  have hc_cont : Continuous c := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hct_meas : Measurable ctilde := hc_cont.measurable.max measurable_const
  have hw_meas : Measurable w := hct_meas.div_const cStar
  have hcoord_le1 : ∀ d (r : Fin q), |projUnit Q d r| ≤ 1 := fun d r => by
    have hsq : projUnit Q d r ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans_eq
        (mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d))
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (projUnit Q d r)]
  have hc_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |c d| ≤ 10 * Real.sqrt (p : ℝ) := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
    have h1 := abs_quadForm_le_opNorm (normG G) d
    rw [mem_unitSphere_iff.mp hd, mul_one] at h1
    exact h1.trans hopG
  have hw_bd_const : ∃ M : ℝ, ∀ᵐ d ∂(sphereMeasure p), |w d| ≤ M := by
    refine ⟨(10 * Real.sqrt (p : ℝ) + |gaussTau p|) / cStar, ?_⟩
    filter_upwards [hc_ae_bd] with d hd
    dsimp only [w]
    rw [abs_div, abs_of_pos hcStar]
    refine div_le_div_of_nonneg_right ?_ hcStar.le
    rw [abs_le]; constructor
    · linarith [le_max_right (c d) (-gaussTau p), le_abs_self (gaussTau p), Real.sqrt_nonneg (p : ℝ)]
    · exact max_le ((abs_le.mp hd).2.trans (by linarith [abs_nonneg (gaussTau p)]))
        (by linarith [neg_abs_le (gaussTau p), Real.sqrt_nonneg (p : ℝ)])
  obtain ⟨Mw, hMw⟩ := hw_bd_const
  have hentry_int_u : ∀ r s : Fin q,
      Integrable (fun d => w d * (projUnit Q d r * projUnit Q d s)) (sphereMeasure p) := fun r s =>
    (integrable_const Mw).mono'
      (hw_meas.mul (((measurable_pi_apply r).comp hQ_proj_mp.measurable).mul
        ((measurable_pi_apply s).comp hQ_proj_mp.measurable))).aestronglyMeasurable
      (by
        filter_upwards [hMw] with d hd
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |projUnit Q d r| * |projUnit Q d s| ≤ 1 :=
          mul_le_one₀ (hcoord_le1 d r) (abs_nonneg _) (hcoord_le1 d s)
        exact (mul_le_mul hd h1 (by positivity) (by
          have := (abs_nonneg (w d)).trans hd; exact this)).trans_eq (mul_one _))
  have hentry_int_c : ∀ r s : Fin q,
      Integrable (fun d => w d * (projUnit Q d r * projUnit Q d s)) (condSphereMeasure p F) := fun r s =>
    integrable_condSphereMeasure_of_integrable hpτ (hentry_int_u r s)
  have hquad_cm : v ⬝ᵥ ((n : ℝ) • condMeanMat Q w F).mulVec v =
      (n : ℝ) / cStar * ∫ d, ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcm : v ⬝ᵥ (condMeanMat Q w F).mulVec v =
        ∫ d, w d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F) := by
      have h1 : v ⬝ᵥ (condMeanMat Q w F).mulVec v =
          ∑ r : Fin q, ∑ s : Fin q, ∫ d, v r * (w d * (projUnit Q d r * projUnit Q d s)) * v s
            ∂(condSphereMeasure p F) := by
        simp only [dotProduct, Matrix.mulVec, condMeanMat, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
      have hinner : ∀ r : Fin q,
          ∑ s : Fin q, ∫ d, v r * (w d * (projUnit Q d r * projUnit Q d s)) * v s ∂(condSphereMeasure p F) =
            ∫ d, ∑ s : Fin q, v r * (w d * (projUnit Q d r * projUnit Q d s)) * v s ∂(condSphereMeasure p F) :=
        fun r => (integral_finset_sum _ fun s _ => ((hentry_int_c r s).const_mul (v r)).mul_const (v s)).symm
      rw [h1]
      simp_rw [hinner]
      rw [← integral_finset_sum _ fun r _ => integrable_finset_sum _ fun s _ =>
        ((hentry_int_c r s).const_mul (v r)).mul_const (v s)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hcm]
    have hrew : (fun d => w d * (v ⬝ᵥ projUnit Q d) ^ 2) =
        fun d => cStar⁻¹ * (ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) := by
      funext d; dsimp only [w, ctilde, c]; ring
    rw [hrew, integral_const_mul]; ring
  rw [hquad_cm, abs_mul, abs_of_nonneg (by positivity)]
  -- Bound `|∫_cond ctilde (v·ŷ)²|` via `(1 - p_τ) ∫_cond = ∫_unif (ctilde 1_F) (v·ŷ)²`
  -- Split `ctilde 1_F (v·ŷ)² = c (Q v · d)² + c (v·ŷ)² ‖P_top d‖² + (ctilde 1_F - c) (v·ŷ)²` a.e.
  have hhalf : (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal := by linarith
  have hmul_cond := sphereMeasure_mul_integral_cond hpτ (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2)
  have hct_int_u : Integrable (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) := by
    have h1 : (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) =
        fun d => cStar * (w d * (v ⬝ᵥ projUnit Q d) ^ 2) := by
      funext d; dsimp only [w, ctilde, c]; field_simp [ne_of_gt hcStar]
    rw [h1]
    have h2 : (fun d => cStar * (w d * (v ⬝ᵥ projUnit Q d) ^ 2)) =
        fun d => cStar * ∑ r : Fin q, ∑ s : Fin q, v r * (w d * (projUnit Q d r * projUnit Q d s)) * v s := by
      funext d; congr 1
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    exact (integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun s _ =>
      ((hentry_int_u r s).const_mul (v r)).mul_const (v s)).const_mul cStar
  -- Moment bounds under `sphereMeasure p`: `∫ c⁴ ≤ 15`, `∫ ((v·ŷ)²)⁴ ≤ 105 / q⁴`, `∫ ‖P_top d‖⁴ ≤ 3 m² / p²`
  have hc4_le : Integrable (fun d => c d ^ 4) (sphereMeasure p) ∧
      (∫ d, c d ^ 4 ∂(sphereMeasure p)) ≤ 15 := by
    have hint : Integrable (fun d => c d ^ 4) (sphereMeasure p) :=
      (integrable_const ((10 * Real.sqrt (p : ℝ)) ^ 4)).mono' (hc_cont.pow 4).aestronglyMeasurable
        (by
          filter_upwards [hc_ae_bd] with d hd
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h4 := pow_le_pow_left₀ (abs_nonneg _) hd 4
          rwa [show |c d| ^ 4 = c d ^ 4 by
            have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
            rw [this, sq_abs]; ring] at h4)
    have hmom := (spherical_traceless_quad_moments hp2 (normG_isHermitian G) (normG_trace hp0 G)
      (normG_isHermitian G) (normG_trace hp0 G)).2.2.1
    rw [hfrobG] at hmom
    refine ⟨hint, hmom.trans_eq ?_⟩
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
    ring
  obtain ⟨⟨hy8_int, hy8_le⟩, _⟩ := projUnit_moments hq1 hqp hQTQ hv
  -- `∫ ‖P_top d‖₂⁴ ≤ 3 m² / p²` via `spherical_proj_fourth_moment`
  have hPtop4 : Integrable (fun d => euclidNormSq ((topProjMat Dpos).mulVec d) ^ 2) (sphereMeasure p) ∧
      (∫ d, euclidNormSq ((topProjMat Dpos).mulVec d) ^ 2 ∂(sphereMeasure p)) ≤ 3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    let Utop := orthComplementCols p m (topProjMat Dpos)
    obtain ⟨hUTU, _, hrew'⟩ := topProjCols_props (by omega) hdet
    have hrew : ∀ d : Fin p → ℝ, euclidNormSq ((topProjMat Dpos).mulVec d) =
        euclidNormSq (Utopᵀ.mulVec d) := fun d => (hrew' d).symm
    simp_rw [hrew]
    have hcont : Continuous (fun d : Fin p → ℝ => euclidNormSq (Utopᵀ.mulVec d) ^ 2) :=
      ((euclidNormSq_continuous m).comp (continuous_const.matrix_mulVec continuous_id)).pow 2
    have hint : Integrable (fun d : Fin p → ℝ => euclidNormSq (Utopᵀ.mulVec d) ^ 2) (sphereMeasure p) :=
      (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (by
        filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := euclidNormSq_proj_le (by omega) hUTU d
        rw [mem_unitSphere_iff.mp hd] at hle
        nlinarith [euclidNormSq_nonneg (Utopᵀ.mulVec d)])
    exact ⟨hint, (spherical_proj_fourth_moment hm hmp_lt hUTU).2⟩
  -- Term 1: `|∫ c (Q v · d)²| ≤ 20 √p / (p (p + 2))`
  have hQv_sph : Q.mulVec v ∈ unitSphere p := by
    rw [mem_unitSphere_iff]
    calc euclidNormSq (Q.mulVec v) = (Q.mulVec v) ⬝ᵥ (Q.mulVec v) := euclidNormSq_eq_dotProduct _
      _ = (Q.mulVec v ᵥ* Q) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = Qᵀ.mulVec (Q.mulVec v) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (Qᵀ * Q).mulVec v ⬝ᵥ v := by rw [← Matrix.mulVec_mulVec]
      _ = 1 := by rw [hQTQ, Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv]
  have ht1_int : Integrable (fun d => c d * (Q.mulVec v ⬝ᵥ d) ^ 2) (sphereMeasure p) :=
    (integrable_const (10 * Real.sqrt (p : ℝ))).mono'
      (hc_cont.mul ((continuous_const.dotProduct continuous_id).pow 2)).aestronglyMeasurable
      (by
        filter_upwards [hc_ae_bd, sphereMeasure_ae_mem_unitSphere hp0] with d hdc hd
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Q.mulVec v ⬝ᵥ d))]
        have hcs := abs_dotProduct_le_euclidNorm_mul (Q.mulVec v) d
        rw [hQv_sph, hd, mul_one] at hcs
        have hsq : (Q.mulVec v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Q.mulVec v ⬝ᵥ d)]
        exact (mul_le_mul hdc hsq (sq_nonneg _) (by positivity)).trans_eq (mul_one _))
  have ht1_le : |∫ d, c d * (Q.mulVec v ⬝ᵥ d) ^ 2 ∂(sphereMeasure p)| ≤
      20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) := by
    let N : Matrix (Fin p) (Fin p) ℝ := rankOneMat (Q.mulVec v) - (1 / (p : ℝ)) • 1
    have hNh : N.IsHermitian := (rankOneMat_isHermitian _).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
    have hNtr : N.trace = 0 := by
      dsimp only [N]; rw [Matrix.trace_sub, rankOneMat_trace, mem_unitSphere_iff.mp hQv_sph,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; ring
    have hae : (fun d => c d * (Q.mulVec v ⬝ᵥ d) ^ 2) =ᵐ[sphereMeasure p]
        fun d => c d * (d ⬝ᵥ N.mulVec d) + (1 / (p : ℝ)) * c d := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
      dsimp only [N]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, quadForm_rankOneMat, dotProduct_comm d (Q.mulVec v), ← euclidNormSq_eq_dotProduct,
        mem_unitSphere_iff.mp hd, mul_one]
      ring
    have hmom := spherical_traceless_quad_moments hp2 (normG_isHermitian G) (normG_trace hp0 G) hNh hNtr
    have hcN_int : Integrable (fun d => c d * (d ⬝ᵥ N.mulVec d)) (sphereMeasure p) :=
      sphereMeasure_integrable_quadForm_mul hp0 (normG G) N
    have hc_int : Integrable c (sphereMeasure p) := sphereMeasure_integrable_quadForm hp0 (normG G)
    rw [integral_congr_ae hae, integral_add hcN_int (hc_int.const_mul _), integral_const_mul,
      hmom.1, mul_zero, add_zero, hmom.2.2.2]
    have hfrN : frobInner (normG G) N = Q.mulVec v ⬝ᵥ (normG G).mulVec (Q.mulVec v) := by
      dsimp only [N]
      rw [frobInner_sub_right, frobInner_smul_right, frobInner_rankOneMat,
        frobInner_comm (normG G) 1, frobInner_one_left, normG_trace hp0 G, mul_zero, sub_zero]
    rw [hfrN, abs_mul, abs_of_nonneg (by positivity)]
    have hq_le : |Q.mulVec v ⬝ᵥ (normG G).mulVec (Q.mulVec v)| ≤ 10 * Real.sqrt (p : ℝ) := by
      have h1 := abs_quadForm_le_opNorm (normG G) (Q.mulVec v)
      rw [mem_unitSphere_iff.mp hQv_sph, mul_one] at h1
      exact h1.trans hopG
    calc 2 / ((p : ℝ) * ((p : ℝ) + 2)) * |Q.mulVec v ⬝ᵥ (normG G).mulVec (Q.mulVec v)|
        ≤ 2 / ((p : ℝ) * ((p : ℝ) + 2)) * (10 * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = 20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) := by ring
  -- Term 2: `∫ |c| (v·ŷ)² ‖P_top d‖² ≤ 16 m / (p q)` via Hölder (4,4,2)
  have ht2_int : Integrable (fun d => c d * (v ⬝ᵥ projUnit Q d) ^ 2 *
      euclidNormSq ((topProjMat Dpos).mulVec d)) (sphereMeasure p) :=
    (integrable_const (10 * Real.sqrt (p : ℝ))).mono'
      ((hc_cont.measurable.mul (((continuous_const.dotProduct continuous_id).measurable.comp
        hQ_proj_mp.measurable).pow_const 2)).mul
        ((euclidNormSq_continuous p).measurable.comp
          (continuous_const.matrix_mulVec continuous_id).measurable)).aestronglyMeasurable
      (by
        filter_upwards [hc_ae_bd, sphereMeasure_ae_mem_unitSphere hp0] with d hdc hd
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v ⬝ᵥ projUnit Q d)),
          abs_of_nonneg (euclidNormSq_nonneg _)]
        have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
        rw [hv, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
        have hy2 : (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
        have hp2_le : euclidNormSq ((topProjMat Dpos).mulVec d) ≤ 1 := by
          have hpy := euclidNormSq_perp_eq_sub_top hmq hdet d
          rw [mem_unitSphere_iff.mp hd] at hpy; linarith [euclidNormSq_nonneg (Qᵀ.mulVec d)]
        have h12 : (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d) ≤ 1 :=
          mul_le_one₀ hy2 (euclidNormSq_nonneg _) hp2_le
        rw [mul_assoc]
        exact (mul_le_mul hdc h12 (mul_nonneg (sq_nonneg _) (euclidNormSq_nonneg _))
          (by positivity)).trans_eq (mul_one _))
  have ht2_le : |∫ d, c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d)
      ∂(sphereMeasure p)| ≤ 16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) := by
    have hhold := integral_abs_mul_three_le_holder442 (μ := sphereMeasure p)
      hc_cont.aestronglyMeasurable
      (((continuous_const.dotProduct continuous_id).measurable.comp hQ_proj_mp.measurable).pow_const 2).aestronglyMeasurable
      ((euclidNormSq_continuous p).measurable.comp
        (continuous_const.matrix_mulVec continuous_id).measurable).aestronglyMeasurable
      hc4_le.1 hy8_int hPtop4.1
    have hA : (∫ d, c d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (∫ d, c d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ (15 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hc4_le.2 (by norm_num)
        _ ≤ ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hB : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) := by
      have h1 : 105 / (q : ℝ) ^ 4 ≤ (4 / (q : ℝ)) ^ 4 := by
        rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc _ ≤ (105 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy8_le (by norm_num)
        _ ≤ ((4 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 4 / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hC : (∫ d, euclidNormSq ((topProjMat Dpos).mulVec d) ^ 2 ∂(sphereMeasure p)) ^ (1 / 2 : ℝ) ≤
        2 * (m : ℝ) / (p : ℝ) := by
      have h1 : 3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ (2 * (m : ℝ) / (p : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      calc _ ≤ (3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hPtop4.2 (by norm_num)
        _ ≤ ((2 * (m : ℝ) / (p : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 2 * (m : ℝ) / (p : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc |∫ d, c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d) ∂(sphereMeasure p)|
        ≤ ∫ d, |c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d)| ∂(sphereMeasure p) :=
          abs_integral_le_integral_abs
      _ ≤ _ := hhold
      _ ≤ 2 * (4 / (q : ℝ)) * (2 * (m : ℝ) / (p : ℝ)) :=
          mul_le_mul (mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by norm_num))
            hC (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
      _ = 16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) := by ring
  -- Term 3: `|∫ (ctilde 1_F - c) (v·ŷ)²| ≤ 16 √p_τ' / q` via `gauss_condMeanMat_term3`
  obtain ⟨ht3_int, ht3_le⟩ :=
    gauss_condMeanMat_term3 hp hq hmq hG hdet hv hc4_le.1 hc4_le.2 hy8_int hy8_le
  -- Combine the 3 terms using `(sphereMeasure p F).toReal ≥ 1/2`
  have hae_split : F.indicator (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) =ᵐ[sphereMeasure p]
      fun d => (c d * (Q.mulVec v ⬝ᵥ d) ^ 2 +
        c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d)) +
        (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2 := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0, sphereMeasure_ae_proj_ne_zero hq1 hqp hQTQ]
      with d hd hQd
    have hpy := projUnit_sq_sub_dot_sq_eq hmq hdet v hd hQd
    have hind : F.indicator (fun d => ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2) d =
        F.indicator ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 := by
      by_cases h : d ∈ F <;> simp [h]
    rw [hind]
    have hpy' : c d * (v ⬝ᵥ projUnit Q d) ^ 2 = c d * (Q.mulVec v ⬝ᵥ d) ^ 2 +
        c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d) := by
      linear_combination c d * hpy
    linarith [show F.indicator ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 =
      c d * (v ⬝ᵥ projUnit Q d) ^ 2 + (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2 by ring]
  have h12_int : Integrable (fun d => c d * (Q.mulVec v ⬝ᵥ d) ^ 2 +
      c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d)) (sphereMeasure p) :=
    ht1_int.add ht2_int
  have hcond_le : |∫ d, ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)| ≤
      2 * (20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 16 * Real.sqrt pτ' / (q : ℝ)) := by
    have hset : (sphereMeasure p F).toReal *
        |∫ d, ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)| ≤
        20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 16 * Real.sqrt pτ' / (q : ℝ) := by
      rw [← abs_of_nonneg (show 0 ≤ (sphereMeasure p F).toReal by linarith), ← abs_mul, hmul_cond,
        ← integral_indicator hF_meas, integral_congr_ae hae_split,
        integral_add h12_int ht3_int, integral_add ht1_int ht2_int]
      calc |(∫ d, c d * (Q.mulVec v ⬝ᵥ d) ^ 2 ∂(sphereMeasure p)) +
              (∫ d, c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d) ∂(sphereMeasure p)) +
              (∫ d, (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p))|
          ≤ |∫ d, c d * (Q.mulVec v ⬝ᵥ d) ^ 2 ∂(sphereMeasure p)| +
              |∫ d, c d * (v ⬝ᵥ projUnit Q d) ^ 2 * euclidNormSq ((topProjMat Dpos).mulVec d) ∂(sphereMeasure p)| +
              |∫ d, (F.indicator ctilde d - c d) * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := add_le_add (add_le_add ht1_le ht2_le) ht3_le
    nlinarith [abs_nonneg (∫ d, ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F))]
  calc (n : ℝ) / cStar * |∫ d, ctilde d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)|
      ≤ (n : ℝ) / cStar * (2 * (20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
          16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 16 * Real.sqrt pτ' / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hcond_le (by positivity)
    _ = (2 * (n : ℝ) / cStar) *
          (20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
            16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 16 * Real.sqrt pτ' / (q : ℝ)) := by ring

/-- Step 4.3(4) mean condition `|𝔼_cond[e_v(d) * (-c(d)/c_*)]|` for any `v ∈ S^{q-1}`. -/
lemma gauss_eh_mean_le {p m q : ℕ} (hp : 64 ≤ p) (hq : 2 ≤ q) (hm : 1 ≤ m) (hmq : m + q = p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    {cStar : ℝ} (hcStar : 0 < cStar)
    (hpτ : 1 - (sphereMeasure p (gaussBulkSet p G)).toReal ≤ 1 / 2)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let F := gaussBulkSet p G
    let pτ := 1 - (sphereMeasure p F).toReal
    |∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * (-(d ⬝ᵥ (normG G).mulVec d) / cStar)
        ∂(condSphereMeasure p F)| ≤
      (2 / cStar) * (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 8 * Real.sqrt pτ / (q : ℝ)) := by
  intro Q F pτ
  have hp0 : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqp : q ≤ p := by omega
  have hmp_lt : m < p := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨_, _, _, hopG, hfrobG⟩ := goodGaussObj_props (by omega) hG
  obtain ⟨hQTQ, _, _, _⟩ := orthComplementCols_props hmq hdet
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  have hhalf : (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal := by linarith
  have hQ_proj_mp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQTQ
  set c : (Fin p → ℝ) → ℝ := fun d => d ⬝ᵥ (normG G).mulVec d
  set ev : (Fin p → ℝ) → ℝ := fun d => (v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)
  have hc_cont : Continuous c := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hev_meas : Measurable ev :=
    (((continuous_const.dotProduct continuous_id).measurable.comp hQ_proj_mp.measurable).pow_const 2).sub
      measurable_const
  have hc_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |c d| ≤ 10 * Real.sqrt (p : ℝ) := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
    have h1 := abs_quadForm_le_opNorm (normG G) d
    rw [mem_unitSphere_iff.mp hd, mul_one] at h1
    exact h1.trans hopG
  have hc4_le : Integrable (fun d => c d ^ 4) (sphereMeasure p) ∧
      (∫ d, c d ^ 4 ∂(sphereMeasure p)) ≤ 15 := by
    have hint : Integrable (fun d => c d ^ 4) (sphereMeasure p) :=
      (integrable_const ((10 * Real.sqrt (p : ℝ)) ^ 4)).mono' (hc_cont.pow 4).aestronglyMeasurable
        (by
          filter_upwards [hc_ae_bd] with d hd
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h4 := pow_le_pow_left₀ (abs_nonneg _) hd 4
          rwa [show |c d| ^ 4 = c d ^ 4 by
            have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
            rw [this, sq_abs]; ring] at h4)
    have hmom := (spherical_traceless_quad_moments hp2 (normG_isHermitian G) (normG_trace hp0 G)
      (normG_isHermitian G) (normG_trace hp0 G)).2.2.1
    rw [hfrobG] at hmom
    refine ⟨hint, hmom.trans_eq ?_⟩
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
    ring
  obtain ⟨hev4_int, hev4_le⟩ := projUnit_centered_fourth_moment hq hqp hQTQ hv
  have hPtop4 : Integrable (fun d => euclidNormSq ((topProjMat Dpos).mulVec d) ^ 2) (sphereMeasure p) ∧
      (∫ d, euclidNormSq ((topProjMat Dpos).mulVec d) ^ 2 ∂(sphereMeasure p)) ≤ 3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    let Utop := orthComplementCols p m (topProjMat Dpos)
    obtain ⟨hUTU, _, hrew'⟩ := topProjCols_props (by omega) hdet
    have hrew : ∀ d : Fin p → ℝ, euclidNormSq ((topProjMat Dpos).mulVec d) =
        euclidNormSq (Utopᵀ.mulVec d) := fun d => (hrew' d).symm
    simp_rw [hrew]
    have hcont : Continuous (fun d : Fin p → ℝ => euclidNormSq (Utopᵀ.mulVec d) ^ 2) :=
      ((euclidNormSq_continuous m).comp (continuous_const.matrix_mulVec continuous_id)).pow 2
    have hint : Integrable (fun d : Fin p → ℝ => euclidNormSq (Utopᵀ.mulVec d) ^ 2) (sphereMeasure p) :=
      (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (by
        filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := euclidNormSq_proj_le (by omega) hUTU d
        rw [mem_unitSphere_iff.mp hd] at hle
        nlinarith [euclidNormSq_nonneg (Utopᵀ.mulVec d)])
    exact ⟨hint, (spherical_proj_fourth_moment hm hmp_lt hUTU).2⟩
  -- Pull `-1/c_*` out of the integral
  have hpull : (∫ d, ev d * (-c d / cStar) ∂(condSphereMeasure p F)) =
      (-cStar⁻¹) * ∫ d, ev d * c d ∂(condSphereMeasure p F) := by
    have h1 : (fun d => ev d * (-c d / cStar)) = fun d => (-cStar⁻¹) * (ev d * c d) := by
      funext d; ring
    rw [h1, integral_const_mul]
  rw [hpull, abs_mul, abs_neg, abs_inv, abs_of_pos hcStar]
  -- Use `ℙ(F) ∫_cond (ev * c) = ∫_unif (ev * c) - ∫_{Fᶜ} (ev * c)`
  -- and `ev * (1 - ‖P_top d‖²) = dᵀ N d` where `N = Q (v vᵀ - (1/q) I_q) Qᵀ`
  let N : Matrix (Fin p) (Fin p) ℝ := Q * (rankOneMat v - (1 / (q : ℝ)) • 1) * Qᵀ
  have hNh : N.IsHermitian := by
    have hinner : (rankOneMat v - (1 / (q : ℝ)) • (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian :=
      (rankOneMat_isHermitian v).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
    dsimp only [N]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    have hi : (rankOneMat v - (1 / (q : ℝ)) • (1 : Matrix (Fin q) (Fin q) ℝ))ᵀ =
        rankOneMat v - (1 / (q : ℝ)) • 1 := by simpa [Matrix.IsHermitian] using hinner
    rw [hi, Matrix.mul_assoc]
  have hNtr : N.trace = 0 := by
    dsimp only [N]
    rw [Matrix.trace_mul_cycle, hQTQ, Matrix.one_mul, Matrix.trace_sub, rankOneMat_trace,
      mem_unitSphere_iff.mp hv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < q)]; ring
  -- `|⟨N, Ĝ⟩| ≤ 2 ‖Ĝ‖_op ≤ 20 √p`
  have hfrob_NG : |frobInner (normG G) N| ≤ 20 * Real.sqrt (p : ℝ) := by
    have h1 : frobInner (normG G) N =
        (Q.mulVec v) ⬝ᵥ (normG G).mulVec (Q.mulVec v) -
          (1 / (q : ℝ)) * ∑ r : Fin q, (Q.mulVec (Pi.single r 1)) ⬝ᵥ (normG G).mulVec (Q.mulVec (Pi.single r 1)) := by
      have hdecomp : N = rankOneMat (Q.mulVec v) -
          (1 / (q : ℝ)) • ∑ r : Fin q, rankOneMat (Q.mulVec (Pi.single r 1)) := by
        dsimp only [N]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        congr 1
        · ext a b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, rankOneMat, Matrix.of_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        · congr 1
          ext a b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, rankOneMat,
            Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hdecomp, frobInner_sub_right, frobInner_smul_right, frobInner_rankOneMat,
        frobInner_sum_right]
      congr 2; exact Finset.sum_congr rfl fun r _ => frobInner_rankOneMat _ _
    have hQv_u : ∀ w : Fin q → ℝ, w ∈ unitSphere q → Q.mulVec w ∈ unitSphere p := fun w hw => by
      rw [mem_unitSphere_iff]
      calc euclidNormSq (Q.mulVec w) = (Q.mulVec w) ⬝ᵥ (Q.mulVec w) := euclidNormSq_eq_dotProduct _
        _ = (Q.mulVec w ᵥ* Q) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = Qᵀ.mulVec (Q.mulVec w) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
        _ = (Qᵀ * Q).mulVec w ⬝ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 1 := by rw [hQTQ, Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hw]
    have hq_bd : ∀ w : Fin q → ℝ, w ∈ unitSphere q →
        |Q.mulVec w ⬝ᵥ (normG G).mulVec (Q.mulVec w)| ≤ 10 * Real.sqrt (p : ℝ) := fun w hw => by
      have h := abs_quadForm_le_opNorm (normG G) (Q.mulVec w)
      rw [mem_unitSphere_iff.mp (hQv_u w hw), mul_one] at h; exact h.trans hopG
    rw [h1]
    have hsum_bd : |(1 / (q : ℝ)) * ∑ r : Fin q,
        Q.mulVec (Pi.single r 1) ⬝ᵥ (normG G).mulVec (Q.mulVec (Pi.single r 1))| ≤ 10 * Real.sqrt (p : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (q : ℝ)) * |∑ r : Fin q, Q.mulVec (Pi.single r 1) ⬝ᵥ (normG G).mulVec (Q.mulVec (Pi.single r 1))|
          ≤ (1 / (q : ℝ)) * ∑ r : Fin q, |Q.mulVec (Pi.single r 1) ⬝ᵥ (normG G).mulVec (Q.mulVec (Pi.single r 1))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (q : ℝ)) * ∑ _r : Fin q, (10 * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hq_bd _ (piSingle_one_mem_unitSphere r)) (by positivity)
        _ = 10 * Real.sqrt (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt (by linarith : (0 : ℝ) < q)]
    exact (abs_sub _ _).trans (by linarith [hq_bd v hv, hsum_bd])
  -- Now bound `|∫_unif ev * c|` by `40 √p / (p (p+2)) + 16 m / (p q)`
  have h1_eq : (∫ d, (d ⬝ᵥ N.mulVec d) * c d ∂(sphereMeasure p)) =
      2 / ((p : ℝ) * ((p : ℝ) + 2)) * frobInner (normG G) N := by
    have hmom := (spherical_traceless_quad_moments hp2 (normG_isHermitian G) (normG_trace hp0 G) hNh hNtr).2.2.2
    rw [← hmom]; exact integral_congr_ae (Filter.Eventually.of_forall fun d => mul_comm _ _)
  have hae_ev : (fun d => ev d * c d) =ᵐ[sphereMeasure p]
      fun d => (d ⬝ᵥ N.mulVec d) * c d + ev d * c d * euclidNormSq ((topProjMat Dpos).mulVec d) := by
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp0, sphereMeasure_ae_proj_ne_zero hq1 hqp hQTQ]
      with d hd hQd
    have hpy := projUnit_sq_sub_dot_sq_eq hmq hdet v hd hQd
    have hpy_norm : euclidNormSq (Qᵀ.mulVec d) = 1 - euclidNormSq ((topProjMat Dpos).mulVec d) := by
      have := euclidNormSq_perp_eq_sub_top hmq hdet d
      rwa [mem_unitSphere_iff.mp hd] at this
    have hdNd : d ⬝ᵥ N.mulVec d = ev d * (1 - euclidNormSq ((topProjMat Dpos).mulVec d)) := by
      have h1 : d ⬝ᵥ N.mulVec d = (Qᵀ.mulVec d) ⬝ᵥ (rankOneMat v - (1 / (q : ℝ)) • 1).mulVec (Qᵀ.mulVec d) := by
        dsimp only [N]
        calc d ⬝ᵥ (Q * (rankOneMat v - (1 / (q : ℝ)) • 1) * Qᵀ).mulVec d
            = (d ᵥ* Q) ⬝ᵥ ((rankOneMat v - (1 / (q : ℝ)) • 1) * Qᵀ).mulVec d := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = Qᵀ.mulVec d ⬝ᵥ (rankOneMat v - (1 / (q : ℝ)) • 1).mulVec (Qᵀ.mulVec d) := by
                rw [← Matrix.mulVec_transpose Q d, Matrix.mulVec_mulVec]
      rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, quadForm_rankOneMat, ← euclidNormSq_eq_dotProduct, hpy_norm]
      have hdot_v : Qᵀ.mulVec d ⬝ᵥ v = Q.mulVec v ⬝ᵥ d := by
        calc Qᵀ.mulVec d ⬝ᵥ v = (d ᵥ* Q) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
          _ = d ⬝ᵥ Q.mulVec v := (Matrix.dotProduct_mulVec d Q v).symm
          _ = Q.mulVec v ⬝ᵥ d := dotProduct_comm _ _
      rw [hdot_v]
      dsimp only [ev]; linarith
    rw [hdNd]; ring
  have hev_c_int : Integrable (fun d => ev d * c d) (sphereMeasure p) :=
    integrable_mul_of_sq hev_meas.aestronglyMeasurable hc_cont.aestronglyMeasurable
      (integrable_sq_of_pow_four hev_meas.aestronglyMeasurable hev4_int)
      (integrable_sq_of_pow_four hc_cont.aestronglyMeasurable hc4_le.1)
  have hdNc_int : Integrable (fun d => (d ⬝ᵥ N.mulVec d) * c d) (sphereMeasure p) :=
    (sphereMeasure_integrable_quadForm_mul hp0 (normG G) N).congr (Filter.Eventually.of_forall fun d => mul_comm _ _)
  have hevcP_int : Integrable (fun d => ev d * c d * euclidNormSq ((topProjMat Dpos).mulVec d)) (sphereMeasure p) :=
    (hev_c_int.sub hdNc_int).congr (by filter_upwards [hae_ev] with d hd; simp only [Pi.sub_apply]; linarith)
  have hA4 : (∫ d, ev d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) := by
    have h1 : 60 / (q : ℝ) ^ 4 ≤ (4 / (q : ℝ)) ^ 4 := by
      rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc _ ≤ (60 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hev4_le (by norm_num)
      _ ≤ ((4 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 4 / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hB4 : (∫ d, c d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc _ ≤ (15 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hc4_le.2 (by norm_num)
      _ ≤ ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hC2 : (∫ d, euclidNormSq ((topProjMat Dpos).mulVec d) ^ 2 ∂(sphereMeasure p)) ^ (1 / 2 : ℝ) ≤
      2 * (m : ℝ) / (p : ℝ) := by
    have h1 : 3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ (2 * (m : ℝ) / (p : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    calc _ ≤ (3 * (m : ℝ) ^ 2 / (p : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hPtop4.2 (by norm_num)
      _ ≤ ((2 * (m : ℝ) / (p : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 2 * (m : ℝ) / (p : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hunif_bd : |∫ d, ev d * c d ∂(sphereMeasure p)| ≤
      40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) + 16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) := by
    rw [integral_congr_ae hae_ev, integral_add hdNc_int hevcP_int, h1_eq]
    have hterm1 : |2 / ((p : ℝ) * ((p : ℝ) + 2)) * frobInner (normG G) N| ≤
        40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 / ((p : ℝ) * ((p : ℝ) + 2)) * |frobInner (normG G) N|
          ≤ 2 / ((p : ℝ) * ((p : ℝ) + 2)) * (20 * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrob_NG (by positivity)
        _ = 40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) := by ring
    have hterm2 : |∫ d, ev d * c d * euclidNormSq ((topProjMat Dpos).mulVec d) ∂(sphereMeasure p)| ≤
        16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) := by
      have hhold := integral_abs_mul_three_le_holder442 (μ := sphereMeasure p)
        hev_meas.aestronglyMeasurable hc_cont.aestronglyMeasurable
        ((euclidNormSq_continuous p).measurable.comp
          (continuous_const.matrix_mulVec continuous_id).measurable).aestronglyMeasurable
        hev4_int hc4_le.1 hPtop4.1
      calc _ ≤ ∫ d, |ev d * c d * euclidNormSq ((topProjMat Dpos).mulVec d)| ∂(sphereMeasure p) :=
            abs_integral_le_integral_abs
        _ ≤ _ := hhold
        _ ≤ (4 / (q : ℝ)) * 2 * (2 * (m : ℝ) / (p : ℝ)) :=
            mul_le_mul (mul_le_mul hA4 hB4 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
              (by positivity)) hC2 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
        _ = 16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) := by ring
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  -- Conditioning difference via `ℙ(F) * ∫_cond (ev * c) = ∫_unif (ev * c) - ∫_{Fᶜ} (ev * c)`
  obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hF_meas.compl
  have hcompl_bd : |∫ d in Fᶜ, ev d * c d ∂(sphereMeasure p)| ≤ 8 * Real.sqrt pτ / (q : ℝ) := by
    have h1 := abs_setIntegral_le_integral_abs_indicator (μ := sphereMeasure p) hF_meas.compl (fun d => ev d * c d)
    have hhold := integral_abs_mul_three_le_holder442 (μ := sphereMeasure p)
      hev_meas.aestronglyMeasurable hc_cont.aestronglyMeasurable
      (measurable_const.indicator hF_meas.compl).aestronglyMeasurable
      hev4_int hc4_le.1 hind_int
    have hrew : (fun d => |ev d * c d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d) =
        fun d => |ev d * c d * (Fᶜ).indicator (fun _ => (1 : ℝ)) d| := by
      funext d; rw [abs_mul (ev d * c d), abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) d)]
    rw [hrew] at h1
    calc |∫ d in Fᶜ, ev d * c d ∂(sphereMeasure p)|
        ≤ _ := h1.trans hhold
      _ ≤ (4 / (q : ℝ)) * 2 * Real.sqrt pτ := by
          rw [hind_eq, sphereMeasure_compl_toReal hF_meas, ← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hA4 hB4 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity))
            (Real.sqrt_nonneg _)
      _ = 8 * Real.sqrt pτ / (q : ℝ) := by ring
  have hcond_bd : |∫ d, ev d * c d ∂(condSphereMeasure p F)| ≤
      2 * (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 8 * Real.sqrt pτ / (q : ℝ)) := by
    have hsplit : (sphereMeasure p F).toReal * (∫ d, ev d * c d ∂(condSphereMeasure p F)) =
        (∫ d, ev d * c d ∂(sphereMeasure p)) - ∫ d in Fᶜ, ev d * c d ∂(sphereMeasure p) := by
      rw [sphereMeasure_mul_integral_cond hpτ]
      linarith [integral_add_compl hF_meas hev_c_int]
    have hmul : (sphereMeasure p F).toReal * |∫ d, ev d * c d ∂(condSphereMeasure p F)| ≤
        40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 8 * Real.sqrt pτ / (q : ℝ) := by
      rw [← abs_of_nonneg (show 0 ≤ (sphereMeasure p F).toReal by linarith), ← abs_mul, hsplit]
      exact (abs_sub _ _).trans (add_le_add hunif_bd hcompl_bd)
    nlinarith [abs_nonneg (∫ d, ev d * c d ∂(condSphereMeasure p F))]
  calc cStar⁻¹ * |∫ d, ev d * c d ∂(condSphereMeasure p F)|
      ≤ cStar⁻¹ * (2 * (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
          16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 8 * Real.sqrt pτ / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hcond_bd (inv_nonneg.mpr hcStar.le)
    _ = (2 / cStar) * (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
          16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) + 8 * Real.sqrt pτ / (q : ℝ)) := by ring

end OverICARecoveryThreshold
