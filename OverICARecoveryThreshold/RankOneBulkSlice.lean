/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.InverseGramFit
public import OverICARecoveryThreshold.RankOneScoreScale

/-!
# Section 5.2–5.3: Rank-One Bulk Matrix, Spike Cancellation, and Expectation Bounds

Implements the rank-one two-stage bulk matrix `rankOneRbulk` (`R_bulk = R(α)`) with the
leading-order spike-cancellation baseline `R_0 = I_q + α û_⊥ û_⊥ᵀ`:
1. Threshold `τ₂(p) = (log p) / 100`, exponent `γ₂ = 1 / 250`, bulk set `F_u = {d : p (u·d)² < τ₂}`.
2. Assume `m + q = p`, `q ≥ 1`, an invertible top Gram matrix, the constructed complementary
   frame `Q`, `c_* > 0` and unit bulk directions with squared top projections below one.
   If `Qᵀ u ≠ 0` the bulk residual splits as `f_b = w_raw(d_b) + η_b`. When the projected
   squared Gram matrix is invertible, `rankOneRbulk_fit` gives exact interpolation.
3. Under the conditions in item 2 with `Qᵀ u ≠ 0`, `q ≥ 2` and no clipping on the sample,
   `rankOneRbulk_quadForm_decomp` expands the Rayleigh quotient for unit `v`.
   For `q ≥ 64` the two estimates use separate error bounds.
   - `rankOneRbulk_quadForm_ge_det` gives `1/4 ≤ vᵀ R_bulk v` under its five error bounds.
   - For `δ > 0`, `rankOneRbulk_uPerp_sub_one_le_det` gives `|û_⊥ᵀ R_bulk û_⊥ - 1| ≤ δ`
     when its five errors are each at most `δ/8`.
4. Exact unconditioned mean and mixed moments, upper bounds for the second and fourth moments,
   and leading-order spike cancellation (`rankOne_cancel_opNorm_le`)
   plus the Lemma 3.5 mean condition (`rankOne_eh_mean_le`).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Rank-one bulk parameters, definitions, and exact interpolation -/

/-- Rank-one scaled-score threshold `τ₂(p) = (log p) / 100`. -/
noncomputable def rankOneTau (p : ℕ) : ℝ :=
  Real.log (p : ℝ) / 100

/-- Rank-one tail exponent `γ₂ = 1 / 250`. -/
noncomputable def rankOneGamma : ℝ :=
  1 / 250

/-- Rank-one bulk set `F_u = {d : p (u · d)² < τ₂(p)}`. -/
def rankOneBulkSet (p : ℕ) (u : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {d : Fin p → ℝ | (p : ℝ) * (u ⬝ᵥ d) ^ 2 < rankOneTau p}

lemma rankOneBulkSet_measurableSet (p : ℕ) (u : Fin p → ℝ) :
    MeasurableSet (rankOneBulkSet p u) :=
  measurableSet_lt (measurable_const.mul ((continuous_const.dotProduct continuous_id).pow 2).measurable)
    measurable_const

lemma quadForm_rankOneMat_comm {p : ℕ} (u d : Fin p → ℝ) :
    d ⬝ᵥ (rankOneMat u).mulVec d = (u ⬝ᵥ d) ^ 2 := by
  rw [quadForm_rankOneMat, dotProduct_comm]

/-- Spike-cancellation coefficient `α = 2 n ‖Qᵀ u‖₂² / (q (q + 2) c_*)`. -/
noncomputable def rankOneAlpha {p q : ℕ} (n : ℕ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin p → ℝ) (cStar : ℝ) : ℝ :=
  2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2) * cStar)

/-- Combined rank-one weight scale `κ = ‖Qᵀ u‖₂² / c_* + α`. -/
noncomputable def rankOneKappa {p q : ℕ} (n : ℕ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin p → ℝ) (cStar : ℝ) : ℝ :=
  euclidNormSq (Qᵀ.mulVec u) / cStar + rankOneAlpha n Q u cStar

/-- Unclipped rank-one bulk weight `w_raw(d) = -κ ((û_⊥ · ŷ)² - 1/q)`. -/
noncomputable def rankOneWraw {p q : ℕ} (n : ℕ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin p → ℝ) (cStar : ℝ) (d : Fin p → ℝ) : ℝ :=
  -rankOneKappa n Q u cStar * ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ))

/-- Clipped rank-one bulk weight `w(d) = max(-θ_*, min(θ_*, w_raw(d)))`. -/
noncomputable def rankOneW {p q : ℕ} (n : ℕ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin p → ℝ) (cStar : ℝ) (d : Fin p → ℝ) : ℝ :=
  max (-thetaStar) (min thetaStar (rankOneWraw n Q u cStar d))

/-- Rank-one bulk residual `f_b` in `(5.2)`:
    `r̂_b - ŷ_bᵀ R_0 ŷ_b = -κ / q + f_b`. -/
noncomputable def rankOneBulkF {p m q n : ℕ} (u : Fin p → ℝ)
    (Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (Dneg : Fin n → Fin p → ℝ) (b : Fin n) : ℝ :=
  let db := Dneg b
  let pt := euclidNormSq ((topProjMat Dpos).mulVec db)
  let rhat := (1 - (u ⬝ᵥ db) ^ 2 / cStar - db ⬝ᵥ Stop.mulVec db / cStar) / (1 - pt)
  let α := rankOneAlpha n Q u cStar
  let κ := rankOneKappa n Q u cStar
  rhat - (1 + α * (projUnit Q u ⬝ᵥ projUnit Q db) ^ 2) + κ / (q : ℝ)

/-- Rank-one small residual `η_b` in `(5.2)`. -/
noncomputable def rankOneBulkEta {p m q n : ℕ} (u : Fin p → ℝ)
    (Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (Dneg : Fin n → Fin p → ℝ) (b : Fin n) : ℝ :=
  let db := Dneg b
  let pt := euclidNormSq ((topProjMat Dpos).mulVec db)
  let upar := (topProjMat Dpos).mulVec u
  let uperp := Qᵀ.mulVec u
  let yb := Qᵀ.mulVec db
  pt / (1 - pt) - (2 * (upar ⬝ᵥ db) * (uperp ⬝ᵥ yb) + (upar ⬝ᵥ db) ^ 2 + db ⬝ᵥ Stop.mulVec db) /
    (cStar * (1 - pt))

/-- Splits the bulk residual into the raw weight and the geometric correction. -/
lemma rankOneBulkF_eq_wraw_add_eta {p m q n : ℕ} (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    (u : Fin p → ℝ) (Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : cStar ≠ 0)
    (Dneg : Fin n → Fin p → ℝ) (b : Fin n)
    (hd : Dneg b ∈ unitSphere p)
    (hpt : euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hu_perp : 0 < euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec u)) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    rankOneBulkF u Stop cStar Dpos Q Dneg b =
      rankOneWraw n Q u cStar (Dneg b) + rankOneBulkEta u Stop cStar Dpos Q Dneg b := by
  intro Q
  obtain ⟨_, hQQT, _, _⟩ := orthComplementCols_props hmq hdet
  set db := Dneg b
  set pt := euclidNormSq ((topProjMat Dpos).mulVec db)
  set upar := (topProjMat Dpos).mulVec u
  set uperp := Qᵀ.mulVec u
  set yb := Qᵀ.mulVec db
  have h1_pt_pos : 0 < 1 - pt := by linarith
  have hyb_norm_sq : euclidNormSq yb = 1 - pt := by
    have := euclidNormSq_perp_eq_sub_top hmq hdet db
    rwa [mem_unitSphere_iff.mp hd] at this
  have hyb_ne : yb ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt (by linarith))
  have hup_ne : uperp ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt hu_perp)
  -- Orthogonal decomposition `u · d_b = u_∥ · d_b + u_⊥ · y_b`
  have hdecomp_u : u = upar + Q.mulVec uperp := by
    have hP : topProjMat Dpos + Q * Qᵀ = 1 := by
      rw [hQQT]; unfold perpProjMat; abel
    calc u = (1 : Matrix (Fin p) (Fin p) ℝ).mulVec u := (Matrix.one_mulVec u).symm
      _ = (topProjMat Dpos + Q * Qᵀ).mulVec u := by rw [hP]
      _ = (topProjMat Dpos).mulVec u + (Q * Qᵀ).mulVec u := Matrix.add_mulVec _ _ _
      _ = upar + Q.mulVec uperp := by rw [Matrix.mulVec_mulVec]
  have hdot_split : u ⬝ᵥ db = upar ⬝ᵥ db + uperp ⬝ᵥ yb := by
    conv_lhs => rw [hdecomp_u]
    rw [add_dotProduct]
    congr 1
    calc Q.mulVec uperp ⬝ᵥ db = db ⬝ᵥ Q.mulVec uperp := dotProduct_comm _ _
      _ = (db ᵥ* Q) ⬝ᵥ uperp := Matrix.dotProduct_mulVec db Q uperp
      _ = Qᵀ.mulVec db ⬝ᵥ uperp := by rw [← Matrix.mulVec_transpose]
      _ = uperp ⬝ᵥ yb := dotProduct_comm _ _
  -- `(u_⊥ · y_b)² = ‖u_⊥‖² (1 - pt) (û_⊥ · ŷ_b)²`
  have hdot_hat : (uperp ⬝ᵥ yb) ^ 2 =
      euclidNormSq uperp * (1 - pt) * (projUnit Q u ⬝ᵥ projUnit Q db) ^ 2 := by
    have hproj_u : projUnit Q u = (euclidNorm uperp)⁻¹ • uperp := by
      unfold projUnit; exact unitNormalize_of_ne_zero hup_ne
    have hproj_d : projUnit Q db = (euclidNorm yb)⁻¹ • yb := by
      unfold projUnit; exact unitNormalize_of_ne_zero hyb_ne
    rw [hproj_u, hproj_d, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      mul_pow, mul_pow, inv_pow, inv_pow, euclidNorm_sq, euclidNorm_sq, hyb_norm_sq]
    have h1 : euclidNormSq uperp ≠ 0 := ne_of_gt hu_perp
    have h2 : 1 - pt ≠ 0 := ne_of_gt h1_pt_pos
    field_simp [h1, h2]
  have hud_sq : (u ⬝ᵥ db) ^ 2 =
      euclidNormSq uperp * (1 - pt) * (projUnit Q u ⬝ᵥ projUnit Q db) ^ 2 +
        2 * (upar ⬝ᵥ db) * (uperp ⬝ᵥ yb) + (upar ⬝ᵥ db) ^ 2 := by
    rw [hdot_split, ← hdot_hat]; ring
  unfold rankOneBulkF rankOneWraw rankOneBulkEta rankOneKappa
  dsimp only
  change (1 - (u ⬝ᵥ db) ^ 2 / cStar - db ⬝ᵥ Stop.mulVec db / cStar) / (1 - pt) -
      (1 + rankOneAlpha n Q u cStar * (projUnit Q u ⬝ᵥ projUnit Q db) ^ 2) +
      (euclidNormSq uperp / cStar + rankOneAlpha n Q u cStar) / (q : ℝ) =
    -(euclidNormSq uperp / cStar + rankOneAlpha n Q u cStar) *
        ((projUnit Q u ⬝ᵥ projUnit Q db) ^ 2 - 1 / (q : ℝ)) +
      (pt / (1 - pt) -
        (2 * (upar ⬝ᵥ db) * (uperp ⬝ᵥ yb) + (upar ⬝ᵥ db) ^ 2 + db ⬝ᵥ Stop.mulVec db) /
          (cStar * (1 - pt)))
  rw [hud_sq]
  have h1_pt_ne : 1 - pt ≠ 0 := ne_of_gt h1_pt_pos
  field_simp [hcStar, h1_pt_ne]
  ring

/-- Rank-one two-stage bulk matrix `R_bulk = (1 + s) I_q + α û_⊥ û_⊥ᵀ + ∑ β_b ŷ_b ŷ_bᵀ`. -/
noncomputable def rankOneRbulk {p m q n : ℕ} (u : Fin p → ℝ)
    (Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (Dneg : Fin n → Fin p → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  let y : Fin n → Fin q → ℝ := fun b => projUnit Q (Dneg b)
  let f : Fin n → ℝ := rankOneBulkF u Stop cStar Dpos Q Dneg
  let fbar : ℝ := (n : ℝ)⁻¹ * ∑ b : Fin n, f b
  let s : ℝ := -rankOneKappa n Q u cStar / (q : ℝ) + fbar
  let ξ : Fin n → ℝ := fun b => f b - fbar
  let β : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ
  (1 + s) • (1 : Matrix (Fin q) (Fin q) ℝ) +
    rankOneAlpha n Q u cStar • rankOneMat (projUnit Q u) +
    ∑ b : Fin n, β b • rankOneMat (y b)

lemma rankOneRbulk_isHermitian {p m q n : ℕ} (u : Fin p → ℝ)
    (Stop : Matrix (Fin p) (Fin p) ℝ) (cStar : ℝ)
    (Dpos : Fin m → Fin p → ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
    (Dneg : Fin n → Fin p → ℝ) :
    (rankOneRbulk u Stop cStar Dpos Q Dneg).IsHermitian := by
  unfold rankOneRbulk
  refine ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((rankOneMat_isHermitian _).smul (IsSelfAdjoint.all _))).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.transpose_smul]
  congr 1
  simpa [Matrix.IsHermitian] using rankOneMat_isHermitian (projUnit Q (Dneg b))

/-- Exact bulk-atom interpolation of `rankOneRbulk`. -/
lemma rankOneRbulk_fit {p m q n : ℕ} (hq : 0 < q) (hmq : m + q = p)
    (u : Fin p → ℝ) (Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (Dpos : Fin m → Fin p → ℝ) (hdet : IsUnit (gramMat Dpos).det)
    (Dneg : Fin n → Fin p → ℝ)
    (hDneg_unit : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hproj_lt1 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hGinv :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      gramSqMat (fun b => projUnit Q (Dneg b)) * (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1)
    (b : Fin n) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    (Qᵀ.mulVec (Dneg b)) ⬝ᵥ
        (cStar • rankOneRbulk u Stop cStar Dpos Q Dneg).mulVec (Qᵀ.mulVec (Dneg b)) =
      cStar - (u ⬝ᵥ Dneg b) ^ 2 - Dneg b ⬝ᵥ Stop.mulVec (Dneg b) := by
  intro Q
  let y : Fin n → Fin q → ℝ := fun a => projUnit Q (Dneg a)
  let f : Fin n → ℝ := rankOneBulkF u Stop cStar Dpos Q Dneg
  let fbar : ℝ := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
  let s : ℝ := -rankOneKappa n Q u cStar / (q : ℝ) + fbar
  let ξ : Fin n → ℝ := fun a => f a - fbar
  let β : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ
  let Rbulk := rankOneRbulk u Stop cStar Dpos Q Dneg
  have hy_unit : ∀ a : Fin n, y a ∈ unitSphere q := fun a => projUnit_mem_unitSphere hq Q (Dneg a)
  have hnorm_Q : euclidNormSq (Qᵀ.mulVec (Dneg b)) =
      1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) := by
    have h1 := euclidNormSq_perp_eq_sub_top hmq hdet (Dneg b)
    rwa [mem_unitSphere_iff.mp (hDneg_unit b)] at h1
  have hQ_ne : Qᵀ.mulVec (Dneg b) ≠ 0 :=
    mt euclidNormSq_eq_zero.mpr (ne_of_gt (by linarith [hproj_lt1 b]))
  have hQb_eq : Qᵀ.mulVec (Dneg b) = euclidNorm (Qᵀ.mulVec (Dneg b)) • y b := by
    dsimp only [y, projUnit]
    rw [unitNormalize_of_ne_zero hQ_ne, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (euclidNorm_pos_of_ne_zero hQ_ne)), one_smul]
  have hquad_y : y b ⬝ᵥ Rbulk.mulVec (y b) =
      (1 + s) + rankOneAlpha n Q u cStar * (projUnit Q u ⬝ᵥ y b) ^ 2 + ξ b := by
    dsimp only [Rbulk, rankOneRbulk]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp (hy_unit b),
      mul_one, quadForm_rankOneMat, dotProduct_comm (y b) (projUnit Q u),
      quadForm_weighted_sum_rankOne]
    have hfit_b : ∑ a : Fin n, β a * (y b ⬝ᵥ y a) ^ 2 = ξ b := by
      have h1 : (gramSqMat y).mulVec β b = ξ b := by
        dsimp only [β]; rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, gramSqMat, Matrix.of_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    dsimp only [y, f, fbar, s, ξ, β] at hfit_b ⊢
    rw [hfit_b]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  conv_lhs => rw [hQb_eq]
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hmul_sq : cStar * (euclidNorm (Qᵀ.mulVec (Dneg b)) *
        (euclidNorm (Qᵀ.mulVec (Dneg b)) * (y b ⬝ᵥ Rbulk.mulVec (y b)))) =
      cStar * euclidNormSq (Qᵀ.mulVec (Dneg b)) * (y b ⬝ᵥ Rbulk.mulVec (y b)) := by
    rw [← euclidNorm_sq]; ring
  rw [hmul_sq, hquad_y, hnorm_Q]
  dsimp only [s, ξ, f, rankOneBulkF]
  have hden : 1 - euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≠ 0 := by linarith [hproj_lt1 b]
  field_simp [ne_of_gt hcStar, hden]
  ring

/-! ## 2. Deterministic Rayleigh-quotient decomposition & spectral bounds -/

/-- Exact expansion of `vᵀ R_bulk v` for any `v ∈ S^{q-1}` when `w_raw(d_b) = w(d_b)` on `Dneg`. -/
lemma rankOneRbulk_quadForm_decomp {p m q n : ℕ} (hq : 2 ≤ q) (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    (u : Fin p → ℝ) (Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (F : Set (Fin p → ℝ)) (Dneg : Fin n → Fin p → ℝ)
    (hd : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hpt : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hu_perp : 0 < euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec u))
    (hw_eq : ∀ b : Fin n,
      rankOneWraw n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b) =
        rankOneW n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b))
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let y := fun b : Fin n => projUnit Q (Dneg b)
    let f := rankOneBulkF u Stop cStar Dpos Q Dneg
    let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
    let s := -rankOneKappa n Q u cStar / (q : ℝ) + fbar
    let ξ := fun b : Fin n => f b - fbar
    let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
    let α := rankOneAlpha n Q u cStar
    let w := rankOneW n Q u cStar
    v ⬝ᵥ (rankOneRbulk u Stop cStar Dpos Q Dneg).mulVec v =
      (1 + s) +
      v ⬝ᵥ (α • rankOneMat (projUnit Q u) + (r * (n : ℝ)) • condMeanMat Q w F).mulVec v +
      r * (v ⬝ᵥ (weightedW Q w F Dneg).mulVec v) +
      r * (v ⬝ᵥ (∑ b : Fin n, (rankOneBulkEta u Stop cStar Dpos Q Dneg b - fbar) • rankOneMat (y b)).mulVec v) +
      v ⬝ᵥ (∑ b : Fin n, δ b • rankOneMat (y b)).mulVec v := by
  intro Q y f fbar s ξ r δ α w
  have hv1 : v ⬝ᵥ v = 1 := by rw [← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv]
  have hβ_eq : ∀ b : Fin n, (gramSqMat y)⁻¹.mulVec ξ b =
      r * w (Dneg b) + r * (rankOneBulkEta u Stop cStar Dpos Q Dneg b - fbar) + δ b := fun b => by
    have hfb := rankOneBulkF_eq_wraw_add_eta hmq hdet u Stop (ne_of_gt hcStar) Dneg b (hd b) (hpt b) hu_perp
    have h1 : (gramSqMat y)⁻¹.mulVec ξ b = r * ξ b + δ b := by
      dsimp only [δ]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]; dsimp only [ξ, f]; rw [hfb, hw_eq b]; ring
  have hw_split : ∑ b : Fin n, w (Dneg b) * (v ⬝ᵥ y b) ^ 2 =
      v ⬝ᵥ (weightedW Q w F Dneg).mulVec v + (n : ℝ) * (v ⬝ᵥ (condMeanMat Q w F).mulVec v) := by
    have hs : ∑ b : Fin n, w (Dneg b) • rankOneMat (y b) =
        weightedW Q w F Dneg + (n : ℝ) • condMeanMat Q w F := by
      unfold weightedW; simp only [y]; abel
    rw [← quadForm_weighted_sum_rankOne, hs, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  unfold rankOneRbulk
  dsimp only
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hv1, mul_one, quadForm_weighted_sum_rankOne]
  have hsum : ∑ b : Fin n, (gramSqMat y)⁻¹.mulVec ξ b * (v ⬝ᵥ y b) ^ 2 =
      r * (∑ b : Fin n, w (Dneg b) * (v ⬝ᵥ y b) ^ 2) +
      r * (v ⬝ᵥ (∑ b : Fin n, (rankOneBulkEta u Stop cStar Dpos Q Dneg b - fbar) • rankOneMat (y b)).mulVec v) +
      v ⬝ᵥ (∑ b : Fin n, δ b • rankOneMat (y b)).mulVec v := by
    rw [quadForm_weighted_sum_rankOne, quadForm_weighted_sum_rankOne]
    simp_rw [hβ_eq, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ b : Fin n, (gramSqMat y)⁻¹.mulVec ξ b * (v ⬝ᵥ y b) ^ 2) = _ from hsum, hw_split]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  dsimp only [s, α, y, f, fbar, ξ, r]
  ring

/-- Deterministic `1/4 ≤ vᵀ R_bulk v` lower bound on `S^{q-1}` for Step 5.4. -/
lemma rankOneRbulk_quadForm_ge_det {p m q n : ℕ} (hq : 64 ≤ q) (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    (u : Fin p → ℝ) (Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (F : Set (Fin p → ℝ)) (Dneg : Fin n → Fin p → ℝ)
    (hd : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hpt : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hu_perp : 0 < euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec u))
    (hw_eq : ∀ b : Fin n,
      rankOneWraw n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b) =
        rankOneW n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b))
    (hs_bd :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      |-rankOneKappa n Q u cStar / (q : ℝ) + (n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b| ≤ 1 / 32)
    (hCancel_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      opNorm (rankOneAlpha n Q u cStar • rankOneMat (projUnit Q u) +
        (r * (n : ℝ)) • condMeanMat Q (rankOneW n Q u cStar) F) ≤ 1 / 16)
    (hW_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      opNorm (weightedW Q (rankOneW n Q u cStar) F Dneg) ≤ 1 / 2)
    (hη_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let f := rankOneBulkF u Stop cStar Dpos Q Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      opNorm (∑ b : Fin n, (rankOneBulkEta u Stop cStar Dpos Q Dneg b - fbar) •
        rankOneMat (projUnit Q (Dneg b))) ≤ 1 / 32)
    (hδ_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let y := fun b => projUnit Q (Dneg b)
      let f := rankOneBulkF u Stop cStar Dpos Q Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      let ξ := fun b => f b - fbar
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
      opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) ≤ 1 / 32) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    ∀ v ∈ unitSphere q, (1 / 4 : ℝ) ≤ v ⬝ᵥ (rankOneRbulk u Stop cStar Dpos Q Dneg).mulVec v := by
  intro Q v hv
  have hqR : (64 : ℝ) ≤ q := by exact_mod_cast hq
  let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_le : r ≤ 64 / 63 := by dsimp only [r]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [rankOneRbulk_quadForm_decomp (by omega) hmq hdet u Stop hcStar F Dneg hd hpt hu_perp hw_eq hv]
  have hq_bd : ∀ M : Matrix (Fin q) (Fin q) ℝ, |v ⬝ᵥ M.mulVec v| ≤ opNorm M := fun M => by
    have h := abs_quadForm_le_opNorm M v; rwa [mem_unitSphere_iff.mp hv, mul_one] at h
  have h1 := (abs_le.mp hs_bd).1
  have h2 := (abs_le.mp ((hq_bd _).trans hCancel_op)).1
  have h3 := (abs_le.mp ((hq_bd _).trans hW_op)).1
  have h4 := (abs_le.mp ((hq_bd _).trans hη_op)).1
  have h5 := (abs_le.mp ((hq_bd _).trans hδ_op)).1
  nlinarith

/-- Deterministic `|û_⊥ᵀ R_bulk û_⊥ - 1| ≤ δ` bound for Lemma 5.1 / **C12**. -/
lemma rankOneRbulk_uPerp_sub_one_le_det {p m q n : ℕ} (hq : 64 ≤ q) (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    (u : Fin p → ℝ) (Stop : Matrix (Fin p) (Fin p) ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    (F : Set (Fin p → ℝ)) (Dneg : Fin n → Fin p → ℝ)
    (hd : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hpt : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (hu_perp : 0 < euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec u))
    (hw_eq : ∀ b : Fin n,
      rankOneWraw n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b) =
        rankOneW n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b))
    {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hs_bd :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      |-rankOneKappa n Q u cStar / (q : ℝ) + (n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b| ≤ δ0 / 8)
    (hCancel_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      opNorm (rankOneAlpha n Q u cStar • rankOneMat (projUnit Q u) +
        (r * (n : ℝ)) • condMeanMat Q (rankOneW n Q u cStar) F) ≤ δ0 / 8)
    (hW_u :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      |projUnit Q u ⬝ᵥ (weightedW Q (rankOneW n Q u cStar) F Dneg).mulVec (projUnit Q u)| ≤ δ0 / 8)
    (hη_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let f := rankOneBulkF u Stop cStar Dpos Q Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      opNorm (∑ b : Fin n, (rankOneBulkEta u Stop cStar Dpos Q Dneg b - fbar) •
        rankOneMat (projUnit Q (Dneg b))) ≤ δ0 / 8)
    (hδ_op :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let y := fun b => projUnit Q (Dneg b)
      let f := rankOneBulkF u Stop cStar Dpos Q Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      let ξ := fun b => f b - fbar
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
      opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) ≤ δ0 / 8) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    |projUnit Q u ⬝ᵥ (rankOneRbulk u Stop cStar Dpos Q Dneg).mulVec (projUnit Q u) - 1| ≤ δ0 := by
  intro Q
  have hq0 : 0 < q := by omega
  have hqR : (64 : ℝ) ≤ q := by exact_mod_cast hq
  let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_le : r ≤ 2 := by dsimp only [r]; rw [div_le_iff₀ (by linarith)]; linarith
  have hv : projUnit Q u ∈ unitSphere q := projUnit_mem_unitSphere hq0 Q u
  rw [rankOneRbulk_quadForm_decomp (by omega) hmq hdet u Stop hcStar F Dneg hd hpt hu_perp hw_eq hv]
  have hq_bd : ∀ M : Matrix (Fin q) (Fin q) ℝ, |projUnit Q u ⬝ᵥ M.mulVec (projUnit Q u)| ≤ opNorm M := fun M => by
    have h := abs_quadForm_le_opNorm M (projUnit Q u); rwa [mem_unitSphere_iff.mp hv, mul_one] at h
  have h2 := (hq_bd _).trans hCancel_op
  have h4 := (hq_bd _).trans hη_op
  have h5 := (hq_bd _).trans hδ_op
  set t1 : ℝ := -rankOneKappa n Q u cStar / (q : ℝ) + (n : ℝ)⁻¹ * ∑ a : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg a
  set t2 : ℝ := projUnit Q u ⬝ᵥ (rankOneAlpha n Q u cStar • rankOneMat (projUnit Q u) +
    (r * (n : ℝ)) • condMeanMat Q (rankOneW n Q u cStar) F).mulVec (projUnit Q u)
  set t3 : ℝ := projUnit Q u ⬝ᵥ (weightedW Q (rankOneW n Q u cStar) F Dneg).mulVec (projUnit Q u)
  set t4 : ℝ := projUnit Q u ⬝ᵥ (∑ b : Fin n, (rankOneBulkEta u Stop cStar Dpos Q Dneg b -
    (n : ℝ)⁻¹ * ∑ a : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg a) •
    rankOneMat (projUnit Q (Dneg b))).mulVec (projUnit Q u)
  set t5 : ℝ := projUnit Q u ⬝ᵥ (∑ b : Fin n, (((gramSqMat (fun a => projUnit Q (Dneg a)))⁻¹.mulVec
    (fun a => rankOneBulkF u Stop cStar Dpos Q Dneg a -
      (n : ℝ)⁻¹ * ∑ c : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg c) -
    r • (fun a => rankOneBulkF u Stop cStar Dpos Q Dneg a -
      (n : ℝ)⁻¹ * ∑ c : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg c)) b) •
    rankOneMat (projUnit Q (Dneg b))).mulVec (projUnit Q u)
  change |(1 + t1) + t2 + r * t3 + r * t4 + t5 - 1| ≤ δ0
  rw [show (1 + t1) + t2 + r * t3 + r * t4 + t5 - 1 = ((t1 + t2) + (r * t3 + r * t4)) + t5 by ring]
  have htri : |((t1 + t2) + (r * t3 + r * t4)) + t5| ≤ |t1| + |t2| + (|r * t3| + |r * t4|) + |t5| :=
    (abs_add_le ((t1 + t2) + (r * t3 + r * t4)) t5).trans
      (add_le_add ((abs_add_le (t1 + t2) (r * t3 + r * t4)).trans
        (add_le_add (abs_add_le t1 t2) (abs_add_le (r * t3) (r * t4)))) le_rfl)
  rw [abs_mul, abs_mul, abs_of_pos hr_pos] at htri
  have h1 : |t1| ≤ δ0 / 8 := hs_bd
  have hrW : r * |t3| ≤ 2 * (δ0 / 8) := mul_le_mul hr_le hW_u (abs_nonneg _) (by norm_num)
  have hrη : r * |t4| ≤ 2 * (δ0 / 8) := mul_le_mul hr_le h4 (abs_nonneg _) (by norm_num)
  linarith only [htri, h1, h2, hrW, hrη, h5, hδ0]

/-! ## 3. Unconditioned moments, spike cancellation, and Lemma 3.5 mean bound -/

/-- Unconditioned moments of `w_raw` for the spike calculation. The mean and mixed moment
    are exact, with upper bounds for the second and fourth moments. -/
lemma rankOneWraw_unif_moments {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    (u : Fin p → ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    let wraw := rankOneWraw n Q u cStar
    let κ := rankOneKappa n Q u cStar
    Integrable wraw (sphereMeasure p) ∧
    (∫ d, wraw d ∂(sphereMeasure p)) = 0 ∧
    Integrable (fun d => wraw d ^ 2) (sphereMeasure p) ∧
    (∫ d, wraw d ^ 2 ∂(sphereMeasure p)) ≤ 2 * κ ^ 2 / (q : ℝ) ^ 2 ∧
    Integrable (fun d => wraw d ^ 4) (sphereMeasure p) ∧
    (∫ d, wraw d ^ 4 ∂(sphereMeasure p)) ≤ 60 * κ ^ 4 / (q : ℝ) ^ 4 ∧
    (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)) =
      -(2 * κ / ((q : ℝ) * ((q : ℝ) + 2))) * ((v ⬝ᵥ projUnit Q u) ^ 2 - 1 / (q : ℝ)) ∧
    (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d ∂(sphereMeasure p)) =
      -(2 * κ / ((q : ℝ) * ((q : ℝ) + 2))) * ((v ⬝ᵥ projUnit Q u) ^ 2 - 1 / (q : ℝ)) := by
  intro wraw κ
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hmp : MeasurePreserving (projUnit Q) (sphereMeasure p) (sphereMeasure q) :=
    sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  set uhat : Fin q → ℝ := projUnit Q u
  have huhat : uhat ∈ unitSphere q := projUnit_mem_unitSphere hq0 Q u
  set Mu : Matrix (Fin q) (Fin q) ℝ := rankOneMat uhat - (1 / (q : ℝ)) • 1
  set Mv : Matrix (Fin q) (Fin q) ℝ := rankOneMat v - (1 / (q : ℝ)) • 1
  have hMu_h : Mu.IsHermitian :=
    (rankOneMat_isHermitian uhat).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have hMv_h : Mv.IsHermitian :=
    (rankOneMat_isHermitian v).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have hMu_tr : Mu.trace = 0 := by
    dsimp only [Mu]; rw [Matrix.trace_sub, rankOneMat_trace, mem_unitSphere_iff.mp huhat,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < q)]; ring
  have hMv_tr : Mv.trace = 0 := by
    dsimp only [Mv]; rw [Matrix.trace_sub, rankOneMat_trace, mem_unitSphere_iff.mp hv,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < q)]; ring
  have hMu_quad : ∀ y ∈ unitSphere q, y ⬝ᵥ Mu.mulVec y = (uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ) := fun y hy => by
    dsimp only [Mu]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, quadForm_rankOneMat_comm, ← euclidNormSq_eq_dotProduct,
      mem_unitSphere_iff.mp hy, mul_one]
  have hMv_quad : ∀ y ∈ unitSphere q, y ⬝ᵥ Mv.mulVec y = (v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ) := fun y hy => by
    dsimp only [Mv]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, quadForm_rankOneMat_comm, ← euclidNormSq_eq_dotProduct,
      mem_unitSphere_iff.mp hy, mul_one]
  have hfrob_one_r : ∀ A : Matrix (Fin q) (Fin q) ℝ, frobInner A 1 = A.trace := fun A => by
    unfold frobInner; simp [Matrix.trace_transpose]
  have hfrob_one_l : ∀ A : Matrix (Fin q) (Fin q) ℝ, frobInner 1 A = A.trace := fun A => by
    unfold frobInner; simp
  have hfrob_u : frobNormSq Mu = 1 - 1 / (q : ℝ) := by
    unfold frobNormSq; dsimp only [Mu]
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_smul_left,
      frobInner_smul_right, frobInner_smul_left, frobInner_smul_right, frobInner_rankOneMat,
      quadForm_rankOneMat, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp huhat,
      hfrob_one_r (rankOneMat uhat), hfrob_one_l (rankOneMat uhat), hfrob_one_r 1,
      rankOneMat_trace, mem_unitSphere_iff.mp huhat, Matrix.trace_one, Fintype.card_fin]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < q)]; ring
  have hfrob_uv : frobInner Mu Mv = (v ⬝ᵥ uhat) ^ 2 - 1 / (q : ℝ) := by
    dsimp only [Mu, Mv]
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_smul_left,
      frobInner_smul_right, frobInner_smul_left, frobInner_smul_right, frobInner_rankOneMat,
      quadForm_rankOneMat_comm, hfrob_one_r (rankOneMat uhat), hfrob_one_l (rankOneMat v),
      hfrob_one_r 1, rankOneMat_trace, rankOneMat_trace, mem_unitSphere_iff.mp huhat,
      mem_unitSphere_iff.mp hv, Matrix.trace_one, Fintype.card_fin, dotProduct_comm uhat v]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < q)]; ring
  have hmom := spherical_traceless_quad_moments hq hMu_h hMu_tr hMv_h hMv_tr
  -- Transfer integrals from `sphereMeasure p` to `sphereMeasure q` via `hmp`
  have hwraw_eq : wraw = (fun y : Fin q → ℝ => -κ * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ))) ∘ projUnit Q := rfl
  have hcont_f1 : Continuous (fun y : Fin q → ℝ => -κ * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ))) :=
    continuous_const.mul (((continuous_const.dotProduct continuous_id).pow 2).sub continuous_const)
  have hbd_u : ∀ y ∈ unitSphere q, |(uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)| ≤ 2 := fun y hy => by
    have hcs := abs_dotProduct_le_euclidNorm_mul uhat y
    rw [huhat, hy, mul_one] at hcs
    have hsq : (uhat ⬝ᵥ y) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (uhat ⬝ᵥ y)]
    have h1q : (1 / (q : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith [sq_nonneg (uhat ⬝ᵥ y), show (0 : ℝ) ≤ 1 / q by positivity]
  have hf1_int_q : Integrable (fun y : Fin q → ℝ => -κ * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ))) (sphereMeasure q) :=
    (integrable_const (|κ| * 2)).mono' hcont_f1.aestronglyMeasurable (by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hq0] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hbd_u y hy) (abs_nonneg _))
  have hwraw_int : Integrable wraw (sphereMeasure p) := by
    have h1 : Integrable (fun y : Fin q → ℝ => -κ * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)))
        ((sphereMeasure p).map (projUnit Q)) := by rwa [hmp.map_eq]
    exact (integrable_map_measure hcont_f1.aestronglyMeasurable hmp.measurable.aemeasurable).mp h1
  have hwraw_mean : (∫ d, wraw d ∂(sphereMeasure p)) = 0 := by
    have hcomp : (∫ d, wraw d ∂(sphereMeasure p)) =
        ∫ y, -κ * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ∂(sphereMeasure q) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont_f1.aestronglyMeasurable]; rfl
    rw [hcomp, integral_const_mul]
    have hae : (fun y => (uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) =ᵐ[sphereMeasure q] fun y => y ⬝ᵥ Mu.mulVec y := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hq0] with y hy; exact (hMu_quad y hy).symm
    rw [integral_congr_ae hae, hmom.1, mul_zero]
  obtain ⟨hev4_int, hev4_le⟩ := projUnit_centered_fourth_moment hq hqp hQ huhat
  have hw4_eq : (fun d => wraw d ^ 4) = fun d => κ ^ 4 * ((uhat ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 := by
    funext d; dsimp only [wraw, rankOneWraw, κ, uhat]; ring
  have hw4_int : Integrable (fun d => wraw d ^ 4) (sphereMeasure p) := by
    rw [hw4_eq]; exact hev4_int.const_mul _
  have hw4_le : (∫ d, wraw d ^ 4 ∂(sphereMeasure p)) ≤ 60 * κ ^ 4 / (q : ℝ) ^ 4 := by
    rw [hw4_eq, integral_const_mul]
    calc κ ^ 4 * ∫ d, ((uhat ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 ∂(sphereMeasure p)
        ≤ κ ^ 4 * (60 / (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hev4_le (by positivity)
      _ = 60 * κ ^ 4 / (q : ℝ) ^ 4 := by ring
  have hw2_int : Integrable (fun d => wraw d ^ 2) (sphereMeasure p) :=
    integrable_sq_of_pow_four (hcont_f1.measurable.comp hmp.measurable).aestronglyMeasurable hw4_int
  have hw2_le : (∫ d, wraw d ^ 2 ∂(sphereMeasure p)) ≤ 2 * κ ^ 2 / (q : ℝ) ^ 2 := by
    have hcont2 : Continuous (fun y : Fin q → ℝ => κ ^ 2 * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 2) :=
      continuous_const.mul ((((continuous_const.dotProduct continuous_id).pow 2).sub continuous_const).pow 2)
    have hcomp : (∫ d, wraw d ^ 2 ∂(sphereMeasure p)) =
        ∫ y, κ ^ 2 * ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 2 ∂(sphereMeasure q) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont2.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
      dsimp only [wraw, rankOneWraw, κ, uhat]; ring
    rw [hcomp, integral_const_mul]
    have hae : (fun y => ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 2) =ᵐ[sphereMeasure q]
        fun y => (y ⬝ᵥ Mu.mulVec y) ^ 2 := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hq0] with y hy; rw [hMu_quad y hy]
    rw [integral_congr_ae hae, hmom.2.1, hfrob_u]
    have h1 : 2 / ((q : ℝ) * ((q : ℝ) + 2)) * (1 - 1 / (q : ℝ)) ≤ 2 / (q : ℝ) ^ 2 := by
      have h1' : 1 - 1 / (q : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / q by positivity]
      have h2' : 2 / ((q : ℝ) * ((q : ℝ) + 2)) ≤ 2 / (q : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      calc 2 / ((q : ℝ) * ((q : ℝ) + 2)) * (1 - 1 / (q : ℝ))
          ≤ 2 / ((q : ℝ) * ((q : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = 2 / ((q : ℝ) * ((q : ℝ) + 2)) := mul_one _
        _ ≤ 2 / (q : ℝ) ^ 2 := h2'
    calc κ ^ 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * (1 - 1 / (q : ℝ)))
        ≤ κ ^ 2 * (2 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 2 * κ ^ 2 / (q : ℝ) ^ 2 := by ring
  -- Exact covariance `∫ ((v · ŷ)² - 1/q) * w_raw` and `∫ w_raw * (v · ŷ)²`
  have hcov_cen : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d ∂(sphereMeasure p)) =
      -(2 * κ / ((q : ℝ) * ((q : ℝ) + 2))) * ((v ⬝ᵥ uhat) ^ 2 - 1 / (q : ℝ)) := by
    have hcontc : Continuous (fun y : Fin q → ℝ =>
        (-κ) * (((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) * ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)))) :=
      continuous_const.mul (((((continuous_const.dotProduct continuous_id).pow 2).sub continuous_const).mul
        (((continuous_const.dotProduct continuous_id).pow 2).sub continuous_const)))
    have hcomp : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d ∂(sphereMeasure p)) =
        ∫ y, (-κ) * (((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) * ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ))) ∂(sphereMeasure q) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcontc.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
      dsimp only [wraw, rankOneWraw, κ, uhat]; ring
    rw [hcomp, integral_const_mul]
    have hae : (fun y => ((uhat ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) * ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ))) =ᵐ[sphereMeasure q]
        fun y => (y ⬝ᵥ Mu.mulVec y) * (y ⬝ᵥ Mv.mulVec y) := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hq0] with y hy
      rw [hMu_quad y hy, hMv_quad y hy]
    rw [integral_congr_ae hae, hmom.2.2.2, hfrob_uv]; ring
  have hcov_raw : (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)) =
      -(2 * κ / ((q : ℝ) * ((q : ℝ) + 2))) * ((v ⬝ᵥ uhat) ^ 2 - 1 / (q : ℝ)) := by
    have hsplit : (fun d => wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) =
        fun d => ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d + (1 / (q : ℝ)) * wraw d := by
      funext d; ring
    have hint1 : Integrable (fun d => ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d) (sphereMeasure p) := by
      obtain ⟨hv4_int, _⟩ := projUnit_centered_fourth_moment hq hqp hQ hv
      exact integrable_mul_of_sq
        ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub
          measurable_const).aestronglyMeasurable
        (hcont_f1.measurable.comp hmp.measurable).aestronglyMeasurable
        (integrable_sq_of_pow_four
          ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub
            measurable_const).aestronglyMeasurable hv4_int)
        hw2_int
    rw [hsplit, integral_add hint1 (hwraw_int.const_mul _), integral_const_mul, hwraw_mean,
      mul_zero, add_zero, hcov_cen]
  exact ⟨hwraw_int, hwraw_mean, hw2_int, hw2_le, hw4_int, hw4_le, hcov_raw, hcov_cen⟩

private lemma rankOne_cancel_shift_le {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    (u : Fin p → ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    let wraw := rankOneWraw n Q u cStar
    let κ := rankOneKappa n Q u cStar
    let pτ := 1 - (sphereMeasure p F).toReal
    |(∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)) -
      (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p))| ≤
      28 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by
  intro wraw κ pτ
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hκ_nn : 0 ≤ κ := by
    dsimp only [κ, rankOneKappa, rankOneAlpha]
    have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hpτ_nn : 0 ≤ pτ := by
    dsimp only [pτ]
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; linarith
  have hmp : MeasurePreserving (projUnit Q) (sphereMeasure p) (sphereMeasure q) :=
    sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  have hwraw_m : Measurable wraw :=
    measurable_const.mul ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub measurable_const)
  have hvy2_m : Measurable (fun d : Fin p → ℝ => (v ⬝ᵥ projUnit Q d) ^ 2) :=
    ((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2
  obtain ⟨_, _, _, _, hw4_int, hw4_le, hcov_raw, _⟩ :=
    rankOneWraw_unif_moments hq hqp hQ u hcStar hv
  obtain ⟨⟨hy8_int, hy8_le⟩, _⟩ := projUnit_moments hq1 hqp hQ hv
  have hwraw_vy2_int_u : Integrable (fun d => wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) :=
    integrable_mul_of_sq hwraw_m.aestronglyMeasurable hvy2_m.aestronglyMeasurable
      (integrable_sq_of_pow_four hwraw_m.aestronglyMeasurable hw4_int)
      (integrable_sq_of_pow_four hvy2_m.aestronglyMeasurable hy8_int)
  have hsh := abs_integral_cond_sub_unif_le hF hpτ hwraw_vy2_int_u
  have ht1 : 2 * pτ * |∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)| ≤
      4 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by
    rw [hcov_raw, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hdiff1 : |(v ⬝ᵥ projUnit Q u) ^ 2 - 1 / (q : ℝ)| ≤ 1 := by
      have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q u)
      rw [hv, projUnit_mem_unitSphere hq0 Q u, mul_one] at hcs
      have hsq : (v ⬝ᵥ projUnit Q u) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q u)]
      have h1q : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith [sq_nonneg (v ⬝ᵥ projUnit Q u), show (0 : ℝ) ≤ 1 / q by positivity]
    have hq2_le : 2 * κ / ((q : ℝ) * ((q : ℝ) + 2)) ≤ 2 * κ / (q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hpτ_sq : pτ ≤ Real.sqrt pτ := by
      have hpτ1 : pτ ≤ 1 := by linarith
      calc pτ = Real.sqrt pτ * Real.sqrt pτ := (Real.mul_self_sqrt hpτ_nn).symm
        _ ≤ Real.sqrt pτ * 1 := mul_le_mul_of_nonneg_left
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpτ1) (Real.sqrt_nonneg _)
        _ = Real.sqrt pτ := mul_one _
    calc 2 * pτ * (2 * κ / ((q : ℝ) * ((q : ℝ) + 2)) * |(v ⬝ᵥ projUnit Q u) ^ 2 - 1 / (q : ℝ)|)
        ≤ 2 * Real.sqrt pτ * (2 * κ / (q : ℝ) ^ 2 * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpτ_sq (by norm_num))
            (mul_le_mul hq2_le hdiff1 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = 4 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by ring
  have ht2 : 2 * ∫ d, |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d
      ∂(sphereMeasure p) ≤ 24 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by
    obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hF.compl
    have hhold := integral_abs_mul_three_le_holder442 (μ := sphereMeasure p)
      hwraw_m.aestronglyMeasurable hvy2_m.aestronglyMeasurable
      ((measurable_const (a := (1 : ℝ))).indicator hF.compl).aestronglyMeasurable
      hw4_int hy8_int hind_int
    have hrew_abs : ∀ d, |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d =
        |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 * (Fᶜ).indicator (fun _ => (1 : ℝ)) d| := fun d => by
      rw [abs_mul (wraw d * (v ⬝ᵥ projUnit Q d) ^ 2),
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) d)]
    simp_rw [hrew_abs]
    have hA : (∫ d, wraw d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 3 * κ / (q : ℝ) := by
      have h1 : 60 * κ ^ 4 / (q : ℝ) ^ 4 ≤ (3 * κ / (q : ℝ)) ^ 4 := by
        rw [div_pow, mul_pow, show (3 : ℝ) ^ 4 = 81 by norm_num]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hκ_nn 4]) (by positivity)
      calc _ ≤ (60 * κ ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hw4_le (by norm_num)
        _ ≤ ((3 * κ / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 3 * κ / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hB : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) := by
      have h1 : 105 / (q : ℝ) ^ 4 ≤ (4 / (q : ℝ)) ^ 4 := by
        rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc _ ≤ (105 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy8_le (by norm_num)
        _ ≤ ((4 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 4 / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hC : (∫ d, ((Fᶜ).indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(sphereMeasure p)) ^ (1 / 2 : ℝ) =
        Real.sqrt pτ := by
      rw [hind_eq, sphereMeasure_compl_toReal hF, Real.sqrt_eq_rpow]
    rw [hC] at hhold
    calc 2 * ∫ d, |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 * (Fᶜ).indicator (fun _ => (1 : ℝ)) d| ∂(sphereMeasure p)
        ≤ 2 * ((3 * κ / (q : ℝ)) * (4 / (q : ℝ)) * Real.sqrt pτ) :=
          mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity))
            (Real.sqrt_nonneg _))) (by norm_num)
      _ = 24 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by ring
  have hsum28 : 4 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ + 24 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ =
      28 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by ring
  exact hsh.trans ((add_le_add ht1 ht2).trans_eq hsum28)

private lemma rankOne_cancel_trunc_le {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    (u : Fin p → ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    {p_trunc : ℝ} (hptr_nn : 0 ≤ p_trunc)
    (hptr : condSphereMeasure p F {d : Fin p → ℝ | thetaStar < |rankOneWraw n Q u cStar d|} ≤
      ENNReal.ofReal p_trunc)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) :
    let w := rankOneW n Q u cStar
    let wraw := rankOneWraw n Q u cStar
    let κ := rankOneKappa n Q u cStar
    |(∫ d, w d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)) -
      (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F))| ≤
      16 * κ / (q : ℝ) ^ 2 * Real.sqrt p_trunc := by
  intro w wraw κ
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hκ_nn : 0 ≤ κ := by
    dsimp only [κ, rankOneKappa, rankOneAlpha]
    have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hmp : MeasurePreserving (projUnit Q) (sphereMeasure p) (sphereMeasure q) :=
    sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hwraw_m : Measurable wraw :=
    measurable_const.mul ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub measurable_const)
  have hw_m : Measurable w := measurable_const.max (measurable_const.min hwraw_m)
  have hvy2_m : Measurable (fun d : Fin p → ℝ => (v ⬝ᵥ projUnit Q d) ^ 2) :=
    ((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2
  obtain ⟨_, _, _, _, hw4_int, hw4_le, _, _⟩ :=
    rankOneWraw_unif_moments hq hqp hQ u hcStar hv
  obtain ⟨⟨hy8_int, hy8_le⟩, _⟩ := projUnit_moments hq1 hqp hQ hv
  have hwraw_vy2_int_u : Integrable (fun d => wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) :=
    integrable_mul_of_sq hwraw_m.aestronglyMeasurable hvy2_m.aestronglyMeasurable
      (integrable_sq_of_pow_four hwraw_m.aestronglyMeasurable hw4_int)
      (integrable_sq_of_pow_four hvy2_m.aestronglyMeasurable hy8_int)
  have hwraw_vy2_int_c : Integrable (fun d => wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) (condSphereMeasure p F) :=
    integrable_condSphereMeasure_of_integrable hpτ hwraw_vy2_int_u
  have hw_vy2_int_c : Integrable (fun d => w d * (v ⬝ᵥ projUnit Q d) ^ 2) (condSphereMeasure p F) := by
    refine (integrable_const thetaStar).mono' (hw_m.mul hvy2_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hw_b : |w d| ≤ thetaStar := by
      dsimp only [w, rankOneW]; rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by unfold thetaStar; norm_num) (min_le_left _ _)⟩
    have hv_b : |(v ⬝ᵥ projUnit Q d) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
      rw [hv, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
      rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
    exact (mul_le_mul hw_b hv_b (abs_nonneg _) (by unfold thetaStar; norm_num)).trans_eq (mul_one _)
  rw [← integral_sub hw_vy2_int_c hwraw_vy2_int_c]
  let A : Set (Fin p → ℝ) := {d | thetaStar < |wraw d|}
  have hA_m : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hwraw_m)
  have hpt_le : ∀ d, |w d * (v ⬝ᵥ projUnit Q d) ^ 2 - wraw d * (v ⬝ᵥ projUnit Q d) ^ 2| ≤
      |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 * A.indicator (fun _ => (1 : ℝ)) d| := fun d => by
    rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) d)]
    by_cases hd : d ∈ A
    · simp only [Set.indicator_of_mem hd, mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hθ : (0 : ℝ) ≤ thetaStar := by unfold thetaStar; norm_num
      dsimp only [w, rankOneW]
      rcases le_total (wraw d) (-thetaStar) with h1 | h1
      · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1]
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (wraw d) thetaStar with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left h2, max_eq_right (by linarith)]
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [Set.indicator_of_notMem hd, mul_zero]
      have hle : |wraw d| ≤ thetaStar := not_lt.mp hd
      have hw_eq_d : w d = wraw d := by
        dsimp only [w, rankOneW]; rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
      rw [hw_eq_d, sub_self, abs_zero, zero_mul]
  have hw4_c_int : Integrable (fun d => wraw d ^ 4) (condSphereMeasure p F) :=
    integrable_condSphereMeasure_of_integrable hpτ hw4_int
  have hw4_c_le : (∫ d, wraw d ^ 4 ∂(condSphereMeasure p F)) ≤ 120 * κ ^ 4 / (q : ℝ) ^ 4 := by
    calc ∫ d, wraw d ^ 4 ∂(condSphereMeasure p F)
        ≤ 2 * ∫ d, wraw d ^ 4 ∂(sphereMeasure p) :=
          integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => by positivity)
            (fun _ _ => le_rfl) (fun _ => by positivity) hw4_int
      _ ≤ 2 * (60 * κ ^ 4 / (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hw4_le (by norm_num)
      _ = 120 * κ ^ 4 / (q : ℝ) ^ 4 := by ring
  have hy8_c_int : Integrable (fun d => ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4) (condSphereMeasure p F) :=
    integrable_condSphereMeasure_of_integrable hpτ hy8_int
  have hy8_c_le : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(condSphereMeasure p F)) ≤ 210 / (q : ℝ) ^ 4 := by
    calc ∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(condSphereMeasure p F)
        ≤ 2 * ∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(sphereMeasure p) :=
          integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => by positivity)
            (fun _ _ => le_rfl) (fun _ => by positivity) hy8_int
      _ ≤ 2 * (105 / (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hy8_le (by norm_num)
      _ = 210 / (q : ℝ) ^ 4 := by ring
  have hind_c_int : Integrable (fun d => (A.indicator (fun _ => (1 : ℝ)) d) ^ 2) (condSphereMeasure p F) := by
    have heq : (fun d => (A.indicator (fun _ => (1 : ℝ)) d) ^ 2) = A.indicator (fun _ => (1 : ℝ)) := by
      funext d; by_cases hd : d ∈ A <;> simp [hd]
    rw [heq]; exact (integrable_const (1 : ℝ)).indicator hA_m
  have hind_c_le : (∫ d, (A.indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(condSphereMeasure p F)) ≤ p_trunc := by
    have heq : (fun d => (A.indicator (fun _ => (1 : ℝ)) d) ^ 2) = A.indicator (fun _ => (1 : ℝ)) := by
      funext d; by_cases hd : d ∈ A <;> simp [hd]
    rw [heq, integral_indicator_const _ hA_m, smul_eq_mul, mul_one, Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hptr).trans_eq (ENNReal.toReal_ofReal hptr_nn)
  have hhold := integral_abs_mul_three_le_holder442 (μ := condSphereMeasure p F)
    hwraw_m.aestronglyMeasurable hvy2_m.aestronglyMeasurable
    ((measurable_const (a := (1 : ℝ))).indicator hA_m).aestronglyMeasurable
    hw4_c_int hy8_c_int hind_c_int
  have hA4 : (∫ d, wraw d ^ 4 ∂(condSphereMeasure p F)) ^ (1 / 4 : ℝ) ≤ 4 * κ / (q : ℝ) := by
    have h1 : 120 * κ ^ 4 / (q : ℝ) ^ 4 ≤ (4 * κ / (q : ℝ)) ^ 4 := by
      rw [div_pow, mul_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
      exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hκ_nn 4]) (by positivity)
    calc _ ≤ (120 * κ ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hw4_c_le (by norm_num)
      _ ≤ ((4 * κ / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 4 * κ / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hB4 : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2) ^ 4 ∂(condSphereMeasure p F)) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) := by
    have h1 : 210 / (q : ℝ) ^ 4 ≤ (4 / (q : ℝ)) ^ 4 := by
      rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc _ ≤ (210 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy8_c_le (by norm_num)
      _ ≤ ((4 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 4 / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hC2 : (∫ d, (A.indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(condSphereMeasure p F)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt p_trunc := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hind_c_le (by norm_num)
  have hrhs_int : Integrable (fun d => |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 * A.indicator (fun _ => (1 : ℝ)) d|)
      (condSphereMeasure p F) := by
    have h4a : Integrable (fun d => (wraw d ^ 2) ^ 2) (condSphereMeasure p F) :=
      hw4_c_int.congr (Filter.Eventually.of_forall fun d => by ring)
    have h4b : Integrable (fun d => (((v ⬝ᵥ projUnit Q d) ^ 2) ^ 2) ^ 2) (condSphereMeasure p F) :=
      hy8_c_int.congr (Filter.Eventually.of_forall fun d => by ring)
    have hsq : Integrable (fun d => (wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) ^ 2) (condSphereMeasure p F) :=
      (integrable_mul_of_sq (hwraw_m.pow_const 2).aestronglyMeasurable
        (hvy2_m.pow_const 2).aestronglyMeasurable h4a h4b).congr
        (Filter.Eventually.of_forall fun d => by ring)
    exact (integrable_mul_of_sq (hwraw_m.mul hvy2_m).aestronglyMeasurable
      ((measurable_const (a := (1 : ℝ))).indicator hA_m).aestronglyMeasurable hsq hind_c_int).abs
  calc |∫ d, (w d * (v ⬝ᵥ projUnit Q d) ^ 2 - wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) ∂(condSphereMeasure p F)|
      ≤ ∫ d, |w d * (v ⬝ᵥ projUnit Q d) ^ 2 - wraw d * (v ⬝ᵥ projUnit Q d) ^ 2| ∂(condSphereMeasure p F) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ d, |wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 * A.indicator (fun _ => (1 : ℝ)) d| ∂(condSphereMeasure p F) :=
        integral_mono (hw_vy2_int_c.sub hwraw_vy2_int_c).abs hrhs_int hpt_le
    _ ≤ _ := hhold
    _ ≤ (4 * κ / (q : ℝ)) * (4 / (q : ℝ)) * Real.sqrt p_trunc :=
        mul_le_mul (mul_le_mul hA4 hB4 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity))
          hC2 (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _) (by positivity)
    _ = 16 * κ / (q : ℝ) ^ 2 * Real.sqrt p_trunc := by ring

/-- Step 5.3(2): Leading-order cancellation of `α û_⊥ û_⊥ᵀ` against
    `(q / (q - 1)) * n • condMeanMat Q w F`, with explicit truncation and conditioning errors. -/
lemma rankOne_cancel_opNorm_le {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    (u : Fin p → ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    {p_trunc : ℝ} (hptr_nn : 0 ≤ p_trunc)
    (hptr : condSphereMeasure p F {d : Fin p → ℝ | thetaStar < |rankOneWraw n Q u cStar d|} ≤
      ENNReal.ofReal p_trunc) :
    let α := rankOneAlpha n Q u cStar
    let κ := rankOneKappa n Q u cStar
    let w := rankOneW n Q u cStar
    let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    let pτ := 1 - (sphereMeasure p F).toReal
    opNorm (α • rankOneMat (projUnit Q u) + (r * (n : ℝ)) • condMeanMat Q w F) ≤
      (α / ((q : ℝ) - 1) + 2 * (n : ℝ) * α / (((q : ℝ) - 1) * ((q : ℝ) + 2)) +
        2 * (n : ℝ) * κ / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) + 2))) +
      r * (n : ℝ) * (28 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ + 16 * κ / (q : ℝ) ^ 2 * Real.sqrt p_trunc) := by
  intro α κ w r pτ
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hr_pos : 0 < r := div_pos (by linarith) hq1_pos
  have hα_nn : 0 ≤ α := by dsimp only [α, rankOneAlpha]; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hκ_nn : 0 ≤ κ := by dsimp only [κ, rankOneKappa]; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hpτ_nn : 0 ≤ pτ := by
    dsimp only [pτ]
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; linarith
  have hmp : MeasurePreserving (projUnit Q) (sphereMeasure p) (sphereMeasure q) :=
    sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  set wraw := rankOneWraw n Q u cStar
  have hwraw_m : Measurable wraw :=
    measurable_const.mul ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub measurable_const)
  have hw_m : Measurable w := measurable_const.max (measurable_const.min hwraw_m)
  have hcond_sym : (condMeanMat Q w F).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b; simp [condMeanMat, Matrix.transpose_apply]; congr 1; ext d; ring
  have hM_sym : (α • rankOneMat (projUnit Q u) + (r * (n : ℝ)) • condMeanMat Q w F).IsHermitian :=
    ((rankOneMat_isHermitian _).smul (IsSelfAdjoint.all _)).add (hcond_sym.smul (IsSelfAdjoint.all _))
  obtain ⟨v, hv, hveq⟩ := opNorm_isHermitian_attained hq0 hM_sym
  rw [← hveq]
  have hquad_cm : v ⬝ᵥ (condMeanMat Q w F).mulVec v =
      ∫ d, w d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F) := by
    have hw_bd : ∀ d, |w d| ≤ thetaStar := fun d => by
      dsimp only [w, rankOneW]
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by unfold thetaStar; norm_num) (min_le_left _ _)⟩
    have hcoord_le1 : ∀ d (r : Fin q), |projUnit Q d r| ≤ 1 := fun d r => by
      have hsq : projUnit Q d r ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans_eq
          (mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d))
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg (projUnit Q d r)]
    have hentry_int_c : ∀ r s : Fin q,
        Integrable (fun d => w d * (projUnit Q d r * projUnit Q d s)) (condSphereMeasure p F) := fun r s =>
      (integrable_const thetaStar).mono'
        (hw_m.mul (((measurable_pi_apply r).comp hmp.measurable).mul
          ((measurable_pi_apply s).comp hmp.measurable))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |projUnit Q d r| * |projUnit Q d s| ≤ 1 :=
            (mul_le_mul (hcoord_le1 d r) (hcoord_le1 d s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact (mul_le_mul (hw_bd d) h1 (by positivity) (by unfold thetaStar; norm_num)).trans_eq (mul_one _))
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
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, quadForm_rankOneMat_comm, hquad_cm]
  -- With `h = (v · ŷ)²`, split `𝔼_cond[w h]` into `𝔼_unif[w_raw h]`,
  -- `𝔼_cond[w_raw h] − 𝔼_unif[w_raw h]` and `𝔼_cond[(w − w_raw) h]`.
  obtain ⟨_, _, _, _, hw4_int, hw4_le, hcov_raw, _⟩ :=
    rankOneWraw_unif_moments hq hqp hQ u hcStar hv
  obtain ⟨⟨hy8_int, hy8_le⟩, _⟩ := projUnit_moments hq1 hqp hQ hv
  have hvy2_m : Measurable (fun d : Fin p → ℝ => (v ⬝ᵥ projUnit Q d) ^ 2) :=
    ((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2
  have hwraw_vy2_int_u : Integrable (fun d => wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) (sphereMeasure p) :=
    integrable_mul_of_sq hwraw_m.aestronglyMeasurable hvy2_m.aestronglyMeasurable
      (integrable_sq_of_pow_four hwraw_m.aestronglyMeasurable hw4_int)
      (integrable_sq_of_pow_four hvy2_m.aestronglyMeasurable hy8_int)
  have hwraw_vy2_int_c : Integrable (fun d => wraw d * (v ⬝ᵥ projUnit Q d) ^ 2) (condSphereMeasure p F) :=
    integrable_condSphereMeasure_of_integrable hpτ hwraw_vy2_int_u
  have hw_vy2_int_c : Integrable (fun d => w d * (v ⬝ᵥ projUnit Q d) ^ 2) (condSphereMeasure p F) := by
    refine (integrable_const thetaStar).mono' (hw_m.mul hvy2_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hw_b : |w d| ≤ thetaStar := by
      dsimp only [w, rankOneW]; rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by unfold thetaStar; norm_num) (min_le_left _ _)⟩
    have hv_b : |(v ⬝ᵥ projUnit Q d) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
      rw [hv, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
      rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
    exact (mul_le_mul hw_b hv_b (abs_nonneg _) (by unfold thetaStar; norm_num)).trans_eq (mul_one _)
  -- (A) Bound the residual after leading-order cancellation in `α (û_⊥ · v)² + r n ∫_unif wraw (v · ŷ)²`
  have hcancel_exact : |α * (projUnit Q u ⬝ᵥ v) ^ 2 +
      (r * (n : ℝ)) * ∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)| ≤
      α / ((q : ℝ) - 1) + 2 * (n : ℝ) * α / (((q : ℝ) - 1) * ((q : ℝ) + 2)) +
        2 * (n : ℝ) * κ / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) + 2)) := by
    rw [hcov_raw, dotProduct_comm (projUnit Q u) v]
    have hident : α * (v ⬝ᵥ projUnit Q u) ^ 2 +
        (r * (n : ℝ)) * (-(2 * κ / ((q : ℝ) * ((q : ℝ) + 2))) * ((v ⬝ᵥ projUnit Q u) ^ 2 - 1 / (q : ℝ))) =
        -(α / ((q : ℝ) - 1) + 2 * (n : ℝ) * α / (((q : ℝ) - 1) * ((q : ℝ) + 2))) *
          (v ⬝ᵥ projUnit Q u) ^ 2 +
          2 * (n : ℝ) * κ / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) + 2)) := by
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
      have hq2_ne : (q : ℝ) + 2 ≠ 0 := by linarith
      have hc_ne : cStar ≠ 0 := ne_of_gt hcStar
      dsimp only [r, κ, rankOneKappa, α, rankOneAlpha]
      field_simp [hq_ne, hq1_ne, hq2_ne, hc_ne]; ring
    rw [hident]
    have hvu2 : (v ⬝ᵥ projUnit Q u) ^ 2 ≤ 1 := by
      have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q u)
      rw [hv, projUnit_mem_unitSphere hq0 Q u, mul_one] at hcs
      rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q u)]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg (by positivity)]))
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hvu2 (by positivity)).trans_eq (mul_one _)
  -- (B) Conditioning shift & (C) Truncation difference
  have hshift_bd := rankOne_cancel_shift_le (n := n) hq hqp hQ u hcStar hF hpτ hv
  have htrunc_bd := rankOne_cancel_trunc_le (n := n) hq hqp hQ u hcStar hF hpτ hptr_nn hptr hv
  -- Combine (A), (B), (C)
  set A1 : ℝ := α * (projUnit Q u ⬝ᵥ v) ^ 2 + (r * (n : ℝ)) * ∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p)
  set A2 : ℝ := (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)) -
    (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(sphereMeasure p))
  set A3 : ℝ := (∫ d, w d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F)) -
    (∫ d, wraw d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F))
  have hsplit_tot : α * (projUnit Q u ⬝ᵥ v) ^ 2 +
      (r * (n : ℝ)) * ∫ d, w d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F) =
      A1 + (r * (n : ℝ)) * A2 + (r * (n : ℝ)) * A3 := by dsimp only [A1, A2, A3]; ring
  rw [hsplit_tot]
  have htri : |A1 + (r * (n : ℝ)) * A2 + (r * (n : ℝ)) * A3| ≤
      |A1| + |(r * (n : ℝ)) * A2| + |(r * (n : ℝ)) * A3| :=
    (abs_add_le (A1 + (r * (n : ℝ)) * A2) ((r * (n : ℝ)) * A3)).trans
      (add_le_add (abs_add_le A1 ((r * (n : ℝ)) * A2)) le_rfl)
  rw [abs_mul (r * (n : ℝ)) A2, abs_mul (r * (n : ℝ)) A3, abs_of_nonneg (by positivity : 0 ≤ r * (n : ℝ))] at htri
  have hm1 := mul_le_mul_of_nonneg_left hshift_bd (by positivity : 0 ≤ r * (n : ℝ))
  have hm2 := mul_le_mul_of_nonneg_left htrunc_bd (by positivity : 0 ≤ r * (n : ℝ))
  linarith only [htri, hcancel_exact, hm1, hm2,
    show r * (n : ℝ) * (28 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ) +
        r * (n : ℝ) * (16 * κ / (q : ℝ) ^ 2 * Real.sqrt p_trunc) =
      r * (n : ℝ) * (28 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ + 16 * κ / (q : ℝ) ^ 2 * Real.sqrt p_trunc) by ring]

/-- Step 5.3(3) Lemma 3.5 mean condition for `h = rankOneWraw` on any `v ∈ S^{q-1}` with
    `(v · û_⊥)² ≤ B_v`:
    `|𝔼_cond[((v · ŷ)² - 1/q) * w_raw(d)]| ≤ 4 κ / q² * (B_v + 1/q) + 18 κ / q² * √p_τ`. -/
lemma rankOne_eh_mean_le {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    (u : Fin p → ℝ) {cStar : ℝ} (hcStar : 0 < cStar)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    {v : Fin q → ℝ} (hv : v ∈ unitSphere q) {Bv : ℝ} (hBv : (v ⬝ᵥ projUnit Q u) ^ 2 ≤ Bv) :
    let wraw := rankOneWraw n Q u cStar
    let κ := rankOneKappa n Q u cStar
    let pτ := 1 - (sphereMeasure p F).toReal
    |∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d ∂(condSphereMeasure p F)| ≤
      4 * κ / (q : ℝ) ^ 2 * (Bv + 1 / (q : ℝ)) + 18 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by
  intro wraw κ pτ
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ_nn : 0 ≤ κ := by dsimp only [κ, rankOneKappa, rankOneAlpha]; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hpτ_nn : 0 ≤ pτ := by
    dsimp only [pτ]
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; linarith
  have hmp : MeasurePreserving (projUnit Q) (sphereMeasure p) (sphereMeasure q) :=
    sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
  obtain ⟨_, _, hw2_int, _, hw4_int, hw4_le, _, hcov_cen⟩ :=
    rankOneWraw_unif_moments hq hqp hQ u hcStar hv
  obtain ⟨hev4_int, hev4_le⟩ := projUnit_centered_fourth_moment hq hqp hQ hv
  set ev : (Fin p → ℝ) → ℝ := fun d => (v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)
  have hev_m : Measurable ev :=
    (((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub measurable_const
  have hwraw_m : Measurable wraw :=
    measurable_const.mul ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub measurable_const)
  have hevw_int : Integrable (fun d => ev d * wraw d) (sphereMeasure p) :=
    integrable_mul_of_sq hev_m.aestronglyMeasurable hwraw_m.aestronglyMeasurable
      (integrable_sq_of_pow_four hev_m.aestronglyMeasurable hev4_int) hw2_int
  have hsh := abs_integral_cond_sub_unif_le hF hpτ hevw_int
  have hunif_bd : |∫ d, ev d * wraw d ∂(sphereMeasure p)| ≤ 2 * κ / (q : ℝ) ^ 2 * (Bv + 1 / (q : ℝ)) := by
    rw [hcov_cen, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hq2_le : 2 * κ / ((q : ℝ) * ((q : ℝ) + 2)) ≤ 2 * κ / (q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hdiff : |(v ⬝ᵥ projUnit Q u) ^ 2 - 1 / (q : ℝ)| ≤ Bv + 1 / (q : ℝ) := by
      have hnn : 0 ≤ (v ⬝ᵥ projUnit Q u) ^ 2 := sq_nonneg _
      have h1q : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hq2_le hdiff (abs_nonneg _) (by positivity)
  have hind_bd : 2 * ∫ d, |ev d * wraw d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) ≤
      18 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by
    obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hF.compl
    have hhold := integral_abs_mul_three_le_holder442 (μ := sphereMeasure p)
      hev_m.aestronglyMeasurable hwraw_m.aestronglyMeasurable
      ((measurable_const (a := (1 : ℝ))).indicator hF.compl).aestronglyMeasurable
      hev4_int hw4_int hind_int
    have hrew : ∀ d, |ev d * wraw d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d =
        |ev d * wraw d * (Fᶜ).indicator (fun _ => (1 : ℝ)) d| := fun d => by
      rw [abs_mul (ev d * wraw d), abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) d)]
    simp_rw [hrew]
    have hA : (∫ d, ev d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 3 / (q : ℝ) := by
      have h1 : 60 / (q : ℝ) ^ 4 ≤ (3 / (q : ℝ)) ^ 4 := by
        rw [div_pow, show (3 : ℝ) ^ 4 = 81 by norm_num]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc _ ≤ (60 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hev4_le (by norm_num)
        _ ≤ ((3 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 3 / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hB : (∫ d, wraw d ^ 4 ∂(sphereMeasure p)) ^ (1 / 4 : ℝ) ≤ 3 * κ / (q : ℝ) := by
      have h1 : 60 * κ ^ 4 / (q : ℝ) ^ 4 ≤ (3 * κ / (q : ℝ)) ^ 4 := by
        rw [div_pow, mul_pow, show (3 : ℝ) ^ 4 = 81 by norm_num]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hκ_nn 4]) (by positivity)
      calc _ ≤ (60 * κ ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hw4_le (by norm_num)
        _ ≤ ((3 * κ / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 3 * κ / (q : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hC : (∫ d, ((Fᶜ).indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(sphereMeasure p)) ^ (1 / 2 : ℝ) =
        Real.sqrt pτ := by
      rw [hind_eq, sphereMeasure_compl_toReal hF, Real.sqrt_eq_rpow]
    rw [hC] at hhold
    calc 2 * ∫ d, |ev d * wraw d * (Fᶜ).indicator (fun _ => (1 : ℝ)) d| ∂(sphereMeasure p)
        ≤ 2 * ((3 / (q : ℝ)) * (3 * κ / (q : ℝ)) * Real.sqrt pτ) :=
          mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity))
            (Real.sqrt_nonneg _))) (by norm_num)
      _ = 18 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ := by ring
  have htri : |∫ d, ev d * wraw d ∂(condSphereMeasure p F)| ≤
      |∫ d, ev d * wraw d ∂(sphereMeasure p)| +
        |(∫ d, ev d * wraw d ∂(condSphereMeasure p F)) - ∫ d, ev d * wraw d ∂(sphereMeasure p)| := by
    have := abs_add_le (∫ d, ev d * wraw d ∂(sphereMeasure p))
      ((∫ d, ev d * wraw d ∂(condSphereMeasure p F)) - ∫ d, ev d * wraw d ∂(sphereMeasure p))
    simpa [add_sub_cancel] using this
  have h1pτ : (1 + 2 * pτ) * |∫ d, ev d * wraw d ∂(sphereMeasure p)| ≤
      4 * κ / (q : ℝ) ^ 2 * (Bv + 1 / (q : ℝ)) := by
    have hBv_nn : 0 ≤ Bv + 1 / (q : ℝ) := by linarith [sq_nonneg (v ⬝ᵥ projUnit Q u), show (0 : ℝ) ≤ 1 / q by positivity]
    calc (1 + 2 * pτ) * |∫ d, ev d * wraw d ∂(sphereMeasure p)|
        ≤ 2 * (2 * κ / (q : ℝ) ^ 2 * (Bv + 1 / (q : ℝ))) :=
          mul_le_mul (by linarith) hunif_bd (abs_nonneg _) (by norm_num)
      _ = 4 * κ / (q : ℝ) ^ 2 * (Bv + 1 / (q : ℝ)) := by ring
  linarith only [htri, hsh, h1pτ, hind_bd]

end OverICARecoveryThreshold
