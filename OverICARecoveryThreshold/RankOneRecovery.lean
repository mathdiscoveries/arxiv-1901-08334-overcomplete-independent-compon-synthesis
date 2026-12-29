/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.RankOneBulkSlice
public import OverICARecoveryThreshold.RankOneProjection
public import OverICARecoveryThreshold.GaussianRecovery

/-!
# Section 5 & Lemma 5.1: Uniform Recovery, Measurable Dual Certificate, and C12 for Rank-One

Completes Section 5 and Lemma 5.1 of `evidence/proof.md`:
1. Top-projection norm bound `topProjMat_u_normSq_le`, `u_∥` regularity tail, and deterministic
   regularity bounds (`rankOne_reg_det`) establishing `w(d) = w_raw(d)`, `|η(d)| ≤ 4 p^{-γ₂/4} √L`,
   and `(û_⊥ · ŷ)² ≤ 2 τ₂ / p` on `E_reg`.
2. Conditional bulk slice bound (`rankOne_bulk_slice_bound`) proving BOTH `1/4 ≤ λ_min(R_bulk)`
   AND `|û_⊥ᵀ R_bulk û_⊥ - 1| ≤ δ₀ / 10` simultaneously.
3. Explicit measurable dual certificate `rankOneDualCert` and `rankOneDualCert_measurable`.
4. Uniform joint recovery and dual-certificate theorem `jointRankOneMeasure_recovery_and_cert_uniform`,
   yielding Part 1 (**C3**), dual certificate existence (**C10**), and **C12** (`dual_rankOne_estimates`).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Top-projection norm bound and Step 5.3(1) regularity -/

/-- If `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`, then `‖P_top u‖₂² ≤ (4/3) ∑ a, (Dpos a · u)²`. -/
lemma topProjMat_u_normSq_le {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4) (u : Fin p → ℝ) :
    euclidNormSq ((topProjMat Dpos).mulVec u) ≤ (4 / 3 : ℝ) * ∑ a : Fin m, (Dpos a ⬝ᵥ u) ^ 2 := by
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  let R := rowsMat Dpos
  let G := gramMat Dpos
  let b : Fin m → ℝ := R.mulVec u
  let w : Fin m → ℝ := G⁻¹.mulVec b
  have hb_norm : euclidNormSq b = ∑ a : Fin m, (Dpos a ⬝ᵥ u) ^ 2 := by
    unfold euclidNormSq b R rowsMat
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.mulVec, dotProduct]
  have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  have hG_invL : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  have hP_sym : (topProjMat Dpos)ᵀ = topProjMat Dpos := topProjMat_transpose Dpos
  have hP_idem : topProjMat Dpos * topProjMat Dpos = topProjMat Dpos := topProjMat_mul_self hdet
  have hnorm_eq : euclidNormSq ((topProjMat Dpos).mulVec u) = b ⬝ᵥ w := by
    calc euclidNormSq ((topProjMat Dpos).mulVec u)
        = ((topProjMat Dpos).mulVec u) ⬝ᵥ ((topProjMat Dpos).mulVec u) := euclidNormSq_eq_dotProduct _
      _ = (u ᵥ* (topProjMat Dpos)ᵀ) ⬝ᵥ ((topProjMat Dpos).mulVec u) := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = u ⬝ᵥ ((topProjMat Dpos)ᵀ * topProjMat Dpos).mulVec u := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ (topProjMat Dpos).mulVec u := by rw [hP_sym, hP_idem]
      _ = u ⬝ᵥ (Rᵀ * (G⁻¹ * R)).mulVec u := by
            unfold topProjMat; rw [Matrix.mul_assoc]
      _ = (u ᵥ* Rᵀ) ⬝ᵥ (G⁻¹ * R).mulVec u := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = b ⬝ᵥ w := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  have hGw : G.mulVec w = b := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, hG_inv, Matrix.one_mulVec]
  have hquad_lo : (3 / 4 : ℝ) * euclidNormSq w ≤ w ⬝ᵥ G.mulVec w := by
    have hsplit : G = 1 + (G - 1) := by abel
    rw [hsplit, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← euclidNormSq_eq_dotProduct]
    have h1 := (abs_le.mp (abs_quadForm_le_opNorm (G - 1) w)).1
    nlinarith [euclidNormSq_nonneg w]
  have hbw_eq : w ⬝ᵥ G.mulVec w = b ⬝ᵥ w := by rw [hGw, dotProduct_comm]
  have hcs : b ⬝ᵥ w ≤ euclidNorm b * euclidNorm w :=
    (le_abs_self _).trans (abs_dotProduct_le_euclidNorm_mul b w)
  rw [hnorm_eq, ← hb_norm]
  have hnn_b : 0 ≤ euclidNorm b := Real.sqrt_nonneg _
  have hnn_w : 0 ≤ euclidNorm w := Real.sqrt_nonneg _
  have hsq_b : euclidNorm b ^ 2 = euclidNormSq b := euclidNorm_sq b
  have hsq_w : euclidNorm w ^ 2 = euclidNormSq w := euclidNorm_sq w
  have h1 : (3 / 4 : ℝ) * euclidNorm w ^ 2 ≤ euclidNorm b * euclidNorm w := by linarith
  have hw_le : (3 / 4 : ℝ) * euclidNorm w ≤ euclidNorm b := by
    rcases eq_or_lt_of_le hnn_w with h0 | hpos
    · rw [← h0, mul_zero]; exact hnn_b
    · nlinarith
  nlinarith

/-- Single-draw conditional tail for `(u_∥ · d)² > (10 log p / p) ‖u_∥‖₂²`. -/
lemma condSphereMeasure_uPar_tail {p : ℕ} (hp : 2 ≤ p)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    (uPar : Fin p → ℝ) :
    condSphereMeasure p F
        {d : Fin p → ℝ | 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq uPar < (uPar ⬝ᵥ d) ^ 2} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  by_cases hu0 : uPar = 0
  · have hempty : {d : Fin p → ℝ | 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq uPar < (uPar ⬝ᵥ d) ^ 2} = ∅ := by
      ext d; simp [hu0, euclidNormSq]
    rw [hempty, measure_empty]; exact bot_le
  · let v : Fin p → ℝ := unitNormalize uPar
    have hv : v ∈ unitSphere p := unitNormalize_mem_unitSphere hp0 uPar
    have hu_eq : uPar = euclidNorm uPar • v := by
      dsimp only [v]
      rw [unitNormalize_of_ne_zero hu0, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (euclidNorm_pos_of_ne_zero hu0)), one_smul]
    have hnorm_pos : 0 < euclidNormSq uPar := lt_of_le_of_ne (euclidNormSq_nonneg _)
      (Ne.symm (mt euclidNormSq_eq_zero.mp hu0))
    have hsub : {d : Fin p → ℝ | 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq uPar < (uPar ⬝ᵥ d) ^ 2} ⊆
        {d : Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (v ⬝ᵥ d) ^ 2} := by
      intro d hd
      have hdot : (uPar ⬝ᵥ d) ^ 2 = euclidNormSq uPar * (v ⬝ᵥ d) ^ 2 := by
        conv_lhs => rw [hu_eq]
        rw [smul_dotProduct, smul_eq_mul, mul_pow, euclidNorm_sq]
      rw [Set.mem_ofPred_eq, hdot] at hd
      have h1 : 10 * Real.log (p : ℝ) / (p : ℝ) < (v ⬝ᵥ d) ^ 2 :=
        lt_of_mul_lt_mul_right (by linarith) hnorm_pos.le
      have h2 := (div_lt_iff₀ hpR).mp h1
      show 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (v ⬝ᵥ d) ^ 2
      linarith
    have h1 := condSphereMeasure_le_two_mul hF hpτ
      {d : Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (v ⬝ᵥ d) ^ 2}
    have ht := spherical_coord_sq_tail hp0 hv (t := 10 * Real.log (p : ℝ)) (by positivity)
    have hexp : Real.exp (-2 * (10 * Real.log (p : ℝ)) / 5) = ((p : ℝ) ^ 4)⁻¹ := by
      rw [show -2 * (10 * Real.log (p : ℝ)) / 5 = -((4 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpR]
    rw [hexp] at ht
    calc condSphereMeasure p F _
        ≤ condSphereMeasure p F {d | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (v ⬝ᵥ d) ^ 2} := measure_mono hsub
      _ ≤ 2 * sphereMeasure p {d | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (v ⬝ᵥ d) ^ 2} := h1
      _ ≤ 2 * ENNReal.ofReal (Real.sqrt 5 * ((p : ℝ) ^ 4)⁻¹) := mul_le_mul_right ht 2
      _ = ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Multi-draw union bound for `(u_∥ · d_b)² > (10 log p / p) ‖u_∥‖₂²`. -/
lemma condAtomsMeasure_uPar_tail {p n : ℕ} (hp : 2 ≤ p)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    (uPar : Fin p → ℝ) :
    condAtomsMeasure p n F
        {Dneg : Fin n → Fin p → ℝ |
          ∃ b : Fin n, 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq uPar < (uPar ⬝ᵥ Dneg b) ^ 2} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) / (p : ℝ) ^ 4) := by
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  let A : Set (Fin p → ℝ) :=
    {d : Fin p → ℝ | 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq uPar < (uPar ⬝ᵥ d) ^ 2}
  have hA_m : MeasurableSet A :=
    measurableSet_lt measurable_const ((continuous_const.dotProduct continuous_id).pow 2).measurable
  have heq : {Dneg : Fin n → Fin p → ℝ |
        ∃ b : Fin n, 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq uPar < (uPar ⬝ᵥ Dneg b) ^ 2} =
      ⋃ b : Fin n, Function.eval b ⁻¹' A := by ext D; simp [A]
  rw [heq]
  have hsingle : ∀ b : Fin n, condAtomsMeasure p n F (Function.eval b ⁻¹' A) ≤
      ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := fun b => by
    have hev := measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) b
    unfold condAtomsMeasure; rw [hev.measure_preimage hA_m.nullMeasurableSet]
    exact condSphereMeasure_uPar_tail hp hF hpτ uPar
  calc condAtomsMeasure p n F (⋃ b : Fin n, Function.eval b ⁻¹' A)
      ≤ ∑ b : Fin n, condAtomsMeasure p n F (Function.eval b ⁻¹' A) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _b : Fin n, ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := Finset.sum_le_sum fun b _ => hsingle b
    _ = ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) / (p : ℝ) ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; ring

private lemma rankOne_reg_det_eta {p : ℕ} {cStar pt upar_d uperp_yd stop_d : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hL : 1000 ≤ Real.log (p : ℝ))
    (hupar_sm : 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) ≤ 1)
    (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar)
    (hpt_nn : 0 ≤ pt) (hpt_le_pow : pt ≤ 10 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ))
    (hpt_le100 : pt ≤ 1 / 100)
    (hstop_lo : 0 ≤ stop_d) (hstop_hi : stop_d ≤ (4 / 3 : ℝ) * cStar * pt)
    (hupar_d_abs : |upar_d| ≤ 9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) / Real.sqrt (p : ℝ))
    (hupar_d_small : |upar_d| ≤ 0.01 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ))
    (huperp_yd_abs : |uperp_yd| ≤ 0.11 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) :
    |pt / (1 - pt) - (2 * upar_d * uperp_yd + upar_d ^ 2 + stop_d) / (cStar * (1 - pt))| ≤
      4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) := by
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have h1pt : (0.99 : ℝ) ≤ 1 - pt := by linarith only [hpt_le100]
  have ht1 : |pt / (1 - pt)| ≤ 20 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by
    rw [abs_of_nonneg (div_nonneg hpt_nn (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith only [hpt_le_pow, h1pt, hpt_nn]
  have ht2 : |stop_d / (cStar * (1 - pt))| ≤
      20 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by
    have hden_pos : 0 < cStar * (1 - pt) := mul_pos hcStar_pos (by linarith)
    rw [abs_of_nonneg (div_nonneg hstop_lo hden_pos.le), div_le_iff₀ hden_pos]
    have h1 : (4 / 3 : ℝ) * cStar * pt ≤ 2 * pt * (cStar * (1 - pt)) := by
      have h2 : (4 / 3 : ℝ) ≤ 2 * (1 - pt) := by linarith only [h1pt]
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hcStar_pos.le hpt_nn)
      linarith only [h3,
        show (4 / 3 : ℝ) * (cStar * pt) = (4 / 3 : ℝ) * cStar * pt by ring,
        show 2 * (1 - pt) * (cStar * pt) = 2 * pt * (cStar * (1 - pt)) by ring]
    have h4 : 2 * pt ≤ 20 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by linarith only [hpt_le_pow]
    exact hstop_hi.trans (h1.trans (mul_le_mul_of_nonneg_right h4 hden_pos.le))
  have ht3 : |(2 * upar_d * uperp_yd + upar_d ^ 2) / (cStar * (1 - pt))| ≤
      3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) := by
    have hden_pos : 0 < cStar * (1 - pt) := mul_pos hcStar_pos (by linarith)
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum_le : |2 * upar_d * uperp_yd + upar_d ^ 2| ≤
        3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by
      have h1 : |2 * upar_d * uperp_yd + upar_d ^ 2| ≤ |upar_d| * (2 * |uperp_yd| + |upar_d|) := by
        have htri := abs_add_le (2 * upar_d * uperp_yd) (upar_d ^ 2)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow] at htri
        linarith only [htri,
          show |upar_d| * (2 * |uperp_yd| + |upar_d|) = 2 * |upar_d| * |uperp_yd| + |upar_d| ^ 2 by ring]
      have h2 : 2 * |uperp_yd| + |upar_d| ≤ 0.25 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
        have hnn : 0 ≤ Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by positivity
        linarith only [huperp_yd_abs, hupar_d_small, hnn,
          show 2 * (0.11 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) +
              0.01 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) =
            0.23 * (Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) by ring,
          show 0.25 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) =
            0.25 * (Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) by ring]
      calc _ ≤ (9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
              (0.25 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) :=
            h1.trans (mul_le_mul hupar_d_abs h2 (by positivity) (by positivity))
        _ = 2.25 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by
            rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith)]; ring
        _ ≤ 3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by
            have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by positivity
            linarith only [hnn,
              show 2.25 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) =
                2.25 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) by ring,
              show 3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) =
                3 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) by ring]
    have hden_lo : 1.4 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar * (1 - pt) := by
      have hm := mul_le_mul hc_lo h1pt (by norm_num) hcStar_pos.le
      have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by positivity
      linarith only [hm, hnn,
        show 1.5 * Real.log (p : ℝ) / (p : ℝ) * 0.99 = 1.485 * (Real.log (p : ℝ) / (p : ℝ)) by ring,
        show 1.4 * Real.log (p : ℝ) / (p : ℝ) = 1.4 * (Real.log (p : ℝ) / (p : ℝ)) by ring]
    have hrhs_ge := mul_le_mul_of_nonneg_left hden_lo
      (show 0 ≤ 3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) by positivity)
    have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by positivity
    linarith only [hnum_le, hrhs_ge, hnn,
      show 3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) * (1.4 * Real.log (p : ℝ) / (p : ℝ)) =
        4.2 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) by ring,
      show 3 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) =
        3 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) * Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) by ring]
  have h40_le : 40 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ≤
      (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) := by
    have hpow : (p : ℝ) ^ (-(rankOneGamma / 2)) = (p : ℝ) ^ (-(rankOneGamma / 4)) * (p : ℝ) ^ (-(rankOneGamma / 4)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hsqL : Real.log (p : ℝ) = Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ)) :=
      (Real.mul_self_sqrt hL_pos.le).symm
    conv_lhs => rw [hpow, hsqL]
    have hm := mul_le_mul_of_nonneg_right hupar_sm
      (show 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) by positivity)
    have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * (p : ℝ) ^ (-(rankOneGamma / 4)) *
        (Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ))) := by positivity
    linarith only [hm, hnn,
      show 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) *
          ((p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ))) =
        900 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * (p : ℝ) ^ (-(rankOneGamma / 4)) *
          (Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ)))) by ring,
      show 40 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * (p : ℝ) ^ (-(rankOneGamma / 4))) *
          (Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ))) =
        40 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * (p : ℝ) ^ (-(rankOneGamma / 4)) *
          (Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ)))) by ring]
  have hsplit_η : pt / (1 - pt) - (2 * upar_d * uperp_yd + upar_d ^ 2 + stop_d) / (cStar * (1 - pt)) =
      (pt / (1 - pt) - stop_d / (cStar * (1 - pt))) - (2 * upar_d * uperp_yd + upar_d ^ 2) / (cStar * (1 - pt)) := by ring
  rw [hsplit_η]
  have htri : |(pt / (1 - pt) - stop_d / (cStar * (1 - pt))) - (2 * upar_d * uperp_yd + upar_d ^ 2) / (cStar * (1 - pt))| ≤
      |pt / (1 - pt)| + |stop_d / (cStar * (1 - pt))| + |(2 * upar_d * uperp_yd + upar_d ^ 2) / (cStar * (1 - pt))| :=
    (abs_sub (pt / (1 - pt) - stop_d / (cStar * (1 - pt))) _).trans (add_le_add (abs_sub (pt / (1 - pt)) _) le_rfl)
  linarith only [htri, ht1, ht2, ht3, h40_le]

private lemma rankOne_reg_det_wraw {p q n : ℕ} {Q : Matrix (Fin p) (Fin q) ℝ}
    {u d : Fin p → ℝ} {cStar : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hL : 1000 ≤ Real.log (p : ℝ))
    (hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ))
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2)
    (hαc_sm : 2 * recConst * Real.log (p : ℝ) ^ 2 / (0.99 ^ 2 * (p : ℝ)) ≤ 1 / 100)
    (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar)
    (huperp_le1 : euclidNormSq (Qᵀ.mulVec u) ≤ 1)
    (huhat_y_sq : (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 ≤ 0.013 * Real.log (p : ℝ) / (p : ℝ)) :
    |rankOneWraw n Q u cStar d| ≤ thetaStar := by
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hrc_pos : 0 < recConst := by unfold recConst; norm_num
  have hκ_le : rankOneKappa n Q u cStar ≤ 0.68 * (p : ℝ) / Real.log (p : ℝ) := by
    have hαc : rankOneAlpha n Q u cStar * cStar ≤ 1 / 100 := by
      unfold rankOneAlpha
      have h1 : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2) * cStar) * cStar =
          2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2)) := by
        field_simp [ne_of_gt hcStar_pos]
      rw [h1]
      have hnum : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) ≤ 2 * recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hn_hi (by norm_num : (0 : ℝ) ≤ 2)) huperp_le1
          (euclidNormSq_nonneg _) (by positivity)
        linarith only [h2,
          show 2 * (recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) * 1 = 2 * recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 by ring]
      have hden : (0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) + 2) := by
        have hq2 : (0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hq_lo 2; rwa [mul_pow] at this
        nlinarith [show (0 : ℝ) ≤ q by positivity]
      calc 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2))
          ≤ 2 * recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 / ((0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * recConst * Real.log (p : ℝ) ^ 2 / (0.99 ^ 2 * (p : ℝ)) := by
            field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]
        _ ≤ 1 / 100 := hαc_sm
    unfold rankOneKappa
    have hα_le : rankOneAlpha n Q u cStar ≤ (1 / 100 : ℝ) / cStar := (le_div_iff₀ hcStar_pos).mpr hαc
    have h1 : euclidNormSq (Qᵀ.mulVec u) / cStar + rankOneAlpha n Q u cStar ≤ 1.01 / cStar := by
      have hu_d : euclidNormSq (Qᵀ.mulVec u) / cStar ≤ 1 / cStar := div_le_div_of_nonneg_right huperp_le1 hcStar_pos.le
      linarith only [hu_d, hα_le, show 1 / cStar + (1 / 100 : ℝ) / cStar = 1.01 / cStar by ring]
    have h2 : 1.01 / cStar ≤ 1.01 / (1.5 * Real.log (p : ℝ) / (p : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hc_lo
    have h3 : 1.01 / (1.5 * Real.log (p : ℝ) / (p : ℝ)) = (1.01 / 1.5 : ℝ) * ((p : ℝ) / Real.log (p : ℝ)) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]
    have h4 : (1.01 / 1.5 : ℝ) * ((p : ℝ) / Real.log (p : ℝ)) ≤ 0.68 * (p : ℝ) / Real.log (p : ℝ) := by
      have hnn : 0 ≤ (p : ℝ) / Real.log (p : ℝ) := by positivity
      linarith only [hnn, show 0.68 * (p : ℝ) / Real.log (p : ℝ) = 0.68 * ((p : ℝ) / Real.log (p : ℝ)) by ring]
    exact h1.trans (h2.trans (h3 ▸ h4))
  unfold rankOneWraw
  rw [abs_mul, abs_neg, abs_of_nonneg (by unfold rankOneKappa rankOneAlpha; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity)]
  have h1q : 1 / (q : ℝ) ≤ 0.013 * Real.log (p : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hq_lo, hL, hpR]
  have hdiff : |(projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)| ≤ 0.013 * Real.log (p : ℝ) / (p : ℝ) := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (projUnit Q u ⬝ᵥ projUnit Q d), show (0 : ℝ) ≤ 1 / q by positivity]
  calc rankOneKappa n Q u cStar * |(projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)|
      ≤ (0.68 * (p : ℝ) / Real.log (p : ℝ)) * (0.013 * Real.log (p : ℝ) / (p : ℝ)) :=
        mul_le_mul hκ_le hdiff (abs_nonneg _) (by positivity)
    _ = 0.68 * 0.013 := by field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]
    _ ≤ thetaStar := by unfold thetaStar; norm_num

/-- Deterministic Step 5.3(1) regularity consequences for any bulk atom `d ∈ F_u ∩ S^{p-1}`
    satisfying `‖P_top d‖₂² ≤ 10 m log p / p` and `(u_∥ · d)² ≤ (10 log p / p) ‖u_∥‖₂²`. -/
lemma rankOne_reg_det {p m q n : ℕ} (hp : 256 ≤ p) (hm : 1 ≤ m) (hmq : m + q = p)
    (hm_hi : (m : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2))
    (hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ))
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2)
    (hpar_sm : 10 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ≤ 1 / 100)
    (hupar_sm : 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) ≤ 1)
    (hαc_sm : 2 * recConst * Real.log (p : ℝ) ^ 2 / (0.99 ^ 2 * (p : ℝ)) ≤ 1 / 100)
    (hL_big : 1000 ≤ Real.log (p : ℝ))
    {Dpos : Fin m → Fin p → ℝ} (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4)
    {u : Fin p → ℝ} (hu : u ∈ unitSphere p)
    {Stop : Matrix (Fin p) (Fin p) ℝ} {cStar : ℝ}
    (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar)
    (hc_hi : cStar ≤ 5 * Real.log (p : ℝ) / (p : ℝ))
    (hDpos_sc : ∀ a : Fin m, (u ⬝ᵥ Dpos a) ^ 2 ≤ cStar)
    (hStop : ∀ d : Fin p → ℝ,
      0 ≤ d ⬝ᵥ Stop.mulVec d ∧
      d ⬝ᵥ Stop.mulVec d ≤ (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec d))
    {d : Fin p → ℝ} (hd : d ∈ unitSphere p) (hdF : d ∈ rankOneBulkSet p u)
    (hpt : euclidNormSq ((topProjMat Dpos).mulVec d) ≤ 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ))
    (hupar_d : ((topProjMat Dpos).mulVec u ⬝ᵥ d) ^ 2 ≤
      10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec u)) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let pt := euclidNormSq ((topProjMat Dpos).mulVec d)
    let upar := (topProjMat Dpos).mulVec u
    let uperp := Qᵀ.mulVec u
    let yd := Qᵀ.mulVec d
    0.99 ≤ euclidNormSq uperp ∧
    pt ≤ 1 / 100 ∧
    (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 ≤ 2 * rankOneTau p / (p : ℝ) ∧
    |rankOneWraw n Q u cStar d| ≤ thetaStar ∧
    |pt / (1 - pt) - (2 * (upar ⬝ᵥ d) * (uperp ⬝ᵥ yd) + (upar ⬝ᵥ d) ^ 2 + d ⬝ᵥ Stop.mulVec d) /
      (cStar * (1 - pt))| ≤ 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) := by
  intro Q pt upar uperp yd
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : (1000 : ℝ) ≤ Real.log (p : ℝ) := hL_big
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  obtain ⟨_, hQQT, _, _⟩ := orthComplementCols_props hmq hdet
  have hmp_pow : (m : ℝ) / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 2)) := by
    have h1 : (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(rankOneGamma / 2)) := by
      calc (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ)
          = (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ (1 - rankOneGamma / 2 - 1) := (Real.rpow_sub (by linarith) _ _).symm
        _ = (p : ℝ) ^ (-(rankOneGamma / 2)) := by congr 1; ring
    rw [← h1]; exact div_le_div_of_nonneg_right hm_hi (by linarith)
  have hupar_norm : euclidNormSq upar ≤ 7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by
    have h1 := topProjMat_u_normSq_le hgram u
    have hsum : ∑ a : Fin m, (Dpos a ⬝ᵥ u) ^ 2 ≤ (m : ℝ) * cStar := by
      calc ∑ a : Fin m, (Dpos a ⬝ᵥ u) ^ 2
          ≤ ∑ _a : Fin m, cStar := Finset.sum_le_sum fun a _ => by rw [dotProduct_comm]; exact hDpos_sc a
        _ = (m : ℝ) * cStar := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc euclidNormSq upar ≤ (4 / 3 : ℝ) * ((m : ℝ) * cStar) := h1.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ ≤ (4 / 3 : ℝ) * ((m : ℝ) * (5 * Real.log (p : ℝ) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_hi (Nat.cast_nonneg m)) (by norm_num)
      _ = (20 / 3 : ℝ) * ((m : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ 7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by
          have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by positivity
          have hm1 : (20 / 3 : ℝ) * ((m : ℝ) / (p : ℝ)) * Real.log (p : ℝ) ≤
              (20 / 3 : ℝ) * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmp_pow (by norm_num : (0 : ℝ) ≤ 20 / 3)) hL_pos.le
            linarith only [this,
              show (20 / 3 : ℝ) * ((m : ℝ) / (p : ℝ)) * Real.log (p : ℝ) = (20 / 3 : ℝ) * ((m : ℝ) / (p : ℝ)) * Real.log (p : ℝ) by rfl]
          linarith only [hm1, hnn]
  have huperp_eq : euclidNormSq uperp = 1 - euclidNormSq upar := by
    have := euclidNormSq_perp_eq_sub_top hmq hdet u
    rwa [mem_unitSphere_iff.mp hu] at this
  have huperp_lo : 0.99 ≤ euclidNormSq uperp := by
    have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by positivity
    linarith only [huperp_eq, hupar_norm, hpar_sm, hnn]
  have huperp_le1 : euclidNormSq uperp ≤ 1 := by linarith [euclidNormSq_nonneg upar]
  have hpt_le_pow : pt ≤ 10 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) := by
    have h1 : 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) = 10 * ((m : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
    rw [h1] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmp_pow (by norm_num)) hL_pos.le)
  have hpt_le100 : pt ≤ 1 / 100 := hpt_le_pow.trans hpar_sm
  have hyd_eq : euclidNormSq yd = 1 - pt := by
    have := euclidNormSq_perp_eq_sub_top hmq hdet d
    rwa [mem_unitSphere_iff.mp hd] at this
  have hyd_lo : 0.99 ≤ euclidNormSq yd := by linarith only [hyd_eq, hpt_le100]
  -- Bound `|u_∥ · d|` and `|u_⊥ · y_d|`
  have hupar_d_abs : |upar ⬝ᵥ d| ≤ 9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
    have hsq : (upar ⬝ᵥ d) ^ 2 ≤ (9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ^ 2 := by
      have hr : (9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ^ 2 =
          81 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ^ 2 / (p : ℝ) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
          ← Real.rpow_natCast ((p : ℝ) ^ (-(rankOneGamma / 4))) 2, ← Real.rpow_mul (by linarith)]
        have hexp : -(rankOneGamma / 4) * (2 : ℕ) = -(rankOneGamma / 2) := by push_cast; ring
        rw [hexp]; ring
      rw [hr]
      have h1 := hupar_d.trans (mul_le_mul_of_nonneg_left hupar_norm (by positivity))
      have h2 : 10 * Real.log (p : ℝ) / (p : ℝ) * (7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ)) =
          70 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ^ 2 / (p : ℝ) := by ring
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _))
        (by linarith))
    rw [← sq_abs] at hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hupar_d_small : |upar ⬝ᵥ d| ≤ 0.01 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
    have h1 : 9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ≤ 0.01 * Real.sqrt (Real.log (p : ℝ)) := by
      have hsqL : Real.log (p : ℝ) = Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ)) :=
        (Real.mul_self_sqrt hL_pos.le).symm
      have hm := mul_le_mul_of_nonneg_right hupar_sm (show 0 ≤ 0.01 * Real.sqrt (Real.log (p : ℝ)) by positivity)
      conv_lhs => rw [hsqL]
      linarith only [hm,
        show 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) * (0.01 * Real.sqrt (Real.log (p : ℝ))) =
          9 * (p : ℝ) ^ (-(rankOneGamma / 4)) * (Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ))) by ring]
    exact hupar_d_abs.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _))
  have hud_abs : |u ⬝ᵥ d| ≤ 0.1 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
    have hF : (p : ℝ) * (u ⬝ᵥ d) ^ 2 < Real.log (p : ℝ) / 100 := hdF
    have hsq : |u ⬝ᵥ d| ^ 2 ≤ (0.1 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 := by
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt (by linarith)]
      rw [le_div_iff₀ (by linarith)]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hdot_split : u ⬝ᵥ d = upar ⬝ᵥ d + uperp ⬝ᵥ yd := by
    have hP : topProjMat Dpos + Q * Qᵀ = 1 := by rw [hQQT]; unfold perpProjMat; abel
    have hu_dec : u = upar + Q.mulVec uperp := by
      calc u = (1 : Matrix (Fin p) (Fin p) ℝ).mulVec u := (Matrix.one_mulVec u).symm
        _ = (topProjMat Dpos + Q * Qᵀ).mulVec u := by rw [hP]
        _ = upar + Q.mulVec uperp := by rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    conv_lhs => rw [hu_dec]
    rw [add_dotProduct]; congr 1
    calc Q.mulVec uperp ⬝ᵥ d = d ⬝ᵥ Q.mulVec uperp := dotProduct_comm _ _
      _ = (d ᵥ* Q) ⬝ᵥ uperp := Matrix.dotProduct_mulVec d Q uperp
      _ = yd ⬝ᵥ uperp := by rw [← Matrix.mulVec_transpose]
      _ = uperp ⬝ᵥ yd := dotProduct_comm _ _
  have huperp_yd_abs : |uperp ⬝ᵥ yd| ≤ 0.11 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
    have hsub : uperp ⬝ᵥ yd = u ⬝ᵥ d - upar ⬝ᵥ d := by linarith
    rw [hsub]
    refine (abs_sub _ _).trans ?_
    linarith only [hud_abs, hupar_d_small,
      show 0.1 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) +
          0.01 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) =
        0.11 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by ring]
  -- Bound `(û_⊥ · ŷ)² ≤ 0.013 L / p ≤ 2 τ / p`
  have huhat_y_sq : (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 ≤ 0.013 * Real.log (p : ℝ) / (p : ℝ) := by
    have hup_ne : uperp ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt (by linarith))
    have hyd_ne : yd ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt (by linarith))
    have heq : (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 = (uperp ⬝ᵥ yd) ^ 2 / (euclidNormSq uperp * euclidNormSq yd) := by
      unfold projUnit
      rw [unitNormalize_of_ne_zero hup_ne, unitNormalize_of_ne_zero hyd_ne, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow, inv_pow, inv_pow,
        euclidNorm_sq, euclidNorm_sq]
      field_simp [ne_of_gt (by linarith : 0 < euclidNormSq uperp), ne_of_gt (by linarith : 0 < euclidNormSq yd)]
    rw [heq, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have hsq : (uperp ⬝ᵥ yd) ^ 2 ≤ 0.0121 * Real.log (p : ℝ) / (p : ℝ) := by
      rw [← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) huperp_yd_abs 2
      rw [div_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt (by linarith)] at h1
      linarith only [h1,
        show (0.11 : ℝ) ^ 2 * Real.log (p : ℝ) / (p : ℝ) = 0.0121 * Real.log (p : ℝ) / (p : ℝ) by ring]
    have hden : (0.98 : ℝ) ≤ euclidNormSq uperp * euclidNormSq yd := by nlinarith only [huperp_lo, hyd_lo]
    have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by positivity
    have h0 : 0.0121 * (Real.log (p : ℝ) / (p : ℝ)) ≤
        0.013 * (Real.log (p : ℝ) / (p : ℝ)) * (euclidNormSq uperp * euclidNormSq yd) := by
      nlinarith only [hden, hnn]
    linarith only [hsq, h0,
      show 0.0121 * Real.log (p : ℝ) / (p : ℝ) = 0.0121 * (Real.log (p : ℝ) / (p : ℝ)) by ring,
      show 0.013 * Real.log (p : ℝ) / (p : ℝ) * (euclidNormSq uperp * euclidNormSq yd) =
        0.013 * (Real.log (p : ℝ) / (p : ℝ)) * (euclidNormSq uperp * euclidNormSq yd) by ring]
  have huhat_y_2tau : (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 ≤ 2 * rankOneTau p / (p : ℝ) := by
    unfold rankOneTau
    have hnn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by positivity
    linarith only [huhat_y_sq, hnn, show 2 * (Real.log (p : ℝ) / 100) / (p : ℝ) = 0.02 * (Real.log (p : ℝ) / (p : ℝ)) by ring,
      show 0.013 * Real.log (p : ℝ) / (p : ℝ) = 0.013 * (Real.log (p : ℝ) / (p : ℝ)) by ring]
  -- Bound `|w_raw(d)| ≤ thetaStar`
  have hwraw_bd : |rankOneWraw n Q u cStar d| ≤ thetaStar :=
    rankOne_reg_det_wraw hpR hL hq_lo hn_hi hαc_sm hc_lo huperp_le1 huhat_y_sq
  have hη_bd := rankOne_reg_det_eta hpR hL hupar_sm hc_lo (euclidNormSq_nonneg _) hpt_le_pow hpt_le100
    (hStop d).1 (hStop d).2 hupar_d_abs hupar_d_small huperp_yd_abs
  exact ⟨huperp_lo, hpt_le100, huhat_y_2tau, hwraw_bd, hη_bd⟩

/-- Single-draw conditional tail `Pr_cond(θ_* < |w_raw(d)|) ≤ 4 √5 / p³`. -/
lemma condSphereMeasure_rankOneWraw_trunc_tail {p m q n : ℕ} (hp : 256 ≤ p) (hm : 1 ≤ m) (hmq : m + q = p)
    (hm_hi : (m : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2))
    (hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ))
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2)
    (hpar_sm : 10 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ≤ 1 / 100)
    (hupar_sm : 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) ≤ 1)
    (hαc_sm : 2 * recConst * Real.log (p : ℝ) ^ 2 / (0.99 ^ 2 * (p : ℝ)) ≤ 1 / 100)
    (hL_big : 1000 ≤ Real.log (p : ℝ))
    {Dpos : Fin m → Fin p → ℝ} (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4)
    {u : Fin p → ℝ} (hu : u ∈ unitSphere p)
    {cStar : ℝ} (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar)
    (hc_hi : cStar ≤ 5 * Real.log (p : ℝ) / (p : ℝ))
    (hDpos_sc : ∀ a : Fin m, (u ⬝ᵥ Dpos a) ^ 2 ≤ cStar)
    (hpτ : 1 - (sphereMeasure p (rankOneBulkSet p u)).toReal ≤ 1 / 2) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    condSphereMeasure p (rankOneBulkSet p u)
        {d : Fin p → ℝ | thetaStar < |rankOneWraw n Q u cStar d|} ≤
      ENNReal.ofReal (4 * Real.sqrt 5 / (p : ℝ) ^ 3) := by
  intro Q
  have hp0 : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hp
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  let F := rankOneBulkSet p u
  have hF_m : MeasurableSet F := rankOneBulkSet_measurableSet p u
  let E1 : Set (Fin p → ℝ) := {d | d ∉ unitSphere p}
  let E2 : Set (Fin p → ℝ) := {d | d ∉ F}
  let E3 : Set (Fin p → ℝ) := {d | 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) < euclidNormSq ((topProjMat Dpos).mulVec d)}
  let E4 : Set (Fin p → ℝ) := {d | 10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec u) <
    ((topProjMat Dpos).mulVec u ⬝ᵥ d) ^ 2}
  have hsub : {d : Fin p → ℝ | thetaStar < |rankOneWraw n Q u cStar d|} ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro d hd
    by_contra hnot
    simp only [Set.mem_union, E1, E2, E3, E4, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
    obtain ⟨⟨⟨hd_u, hd_F⟩, hpt⟩, hupar⟩ := hnot
    have hreg := rankOne_reg_det hp hm hmq hm_hi hq_lo hn_hi hpar_sm hupar_sm hαc_sm hL_big
      hgram hu hc_lo hc_hi hDpos_sc (Stop := 0) (fun x => by
        simp only [Matrix.zero_mulVec, dotProduct_zero, le_refl, true_and]
        have := euclidNormSq_nonneg ((topProjMat Dpos).mulVec x)
        have hc_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
        positivity) hd_u hd_F hpt hupar
    exact not_le_of_gt hd hreg.2.2.2.1
  have hE1 : condSphereMeasure p F E1 = 0 := by
    have h1 := condSphereMeasure_le_two_mul hF_m hpτ E1
    have h0 : sphereMeasure p E1 = 0 := ae_iff.mp (sphereMeasure_ae_mem_unitSphere hp0)
    rw [h0, mul_zero] at h1; exact le_antisymm h1 bot_le
  have hE2 : condSphereMeasure p F E2 = 0 := by
    unfold condSphereMeasure ProbabilityTheory.cond
    have hrew : E2 = Fᶜ := rfl
    rw [hrew]; simp [Measure.restrict_apply hF_m.compl]
  have hE3 : condSphereMeasure p F E3 ≤ ENNReal.ofReal (2 * Real.sqrt 5 * (m : ℝ) / (p : ℝ) ^ 4) := by
    have : IsProbabilityMeasure (condSphereMeasure p F) := condSphereMeasure_isProbabilityMeasure hpτ
    have h1 := condAtomsMeasure_topProj_tail (n := 1) hp2 hm (by omega) hdet hF_m hpτ
    have hev := measurePreserving_eval (fun _ : Fin 1 => condSphereMeasure p F) ⟨0, Nat.zero_lt_one⟩
    have hE3_m : MeasurableSet E3 := measurableSet_lt measurable_const
      ((euclidNormSq_continuous p).comp (continuous_const.matrix_mulVec continuous_id)).measurable
    have hpre : {Dneg : Fin 1 → Fin p → ℝ |
        ∃ b : Fin 1, 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) < euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))} =
        Function.eval ⟨0, Nat.zero_lt_one⟩ ⁻¹' E3 := by
      ext D; simp [E3]
    rw [hpre] at h1
    unfold condAtomsMeasure at h1
    rw [hev.measure_preimage hE3_m.nullMeasurableSet] at h1
    simpa using h1
  have hE4 : condSphereMeasure p F E4 ≤ ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) :=
    condSphereMeasure_uPar_tail hp2 hF_m hpτ _
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (p : ℝ) := by
    have : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : m ≤ p)
    linarith
  calc condSphereMeasure p F _
      ≤ condSphereMeasure p F (E1 ∪ E2 ∪ E3 ∪ E4) := measure_mono hsub
    _ ≤ condSphereMeasure p F E1 + condSphereMeasure p F E2 + condSphereMeasure p F E3 +
          condSphereMeasure p F E4 := by
        have h1 := measure_union_le (μ := condSphereMeasure p F) (E1 ∪ E2 ∪ E3) E4
        have h2 := measure_union_le (μ := condSphereMeasure p F) (E1 ∪ E2) E3
        have h3 := measure_union_le (μ := condSphereMeasure p F) E1 E2
        exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    _ ≤ 0 + 0 + ENNReal.ofReal (2 * Real.sqrt 5 * (m : ℝ) / (p : ℝ) ^ 4) +
          ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
        rw [hE1, hE2]; exact add_le_add (add_le_add le_rfl hE3) hE4
    _ = ENNReal.ofReal (2 * Real.sqrt 5 * ((m : ℝ) + 1) / (p : ℝ) ^ 4) := by
        rw [zero_add, zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (4 * Real.sqrt 5 / (p : ℝ) ^ 3) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 2 * Real.sqrt 5 * ((m : ℝ) + 1) / (p : ℝ) ^ 4 ≤ 2 * Real.sqrt 5 * (2 * (p : ℝ)) / (p : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1_le (by positivity)) (by positivity)
        refine h1.trans_eq ?_
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; ring

/-! ## 2. Parameter bundle `RankOneSliceParams p ε δ0` -/

/-- Parameter bundle capturing the explicit large-`p` inequalities needed for Section 5's
    uniform bulk slice bound and C12 (`uᵀ T u = o_Pr((log p)/p)`). -/
structure RankOneSliceParams (p : ℕ) (ε δ0 : ℝ) : Prop where
  hp : 256 ≤ p
  hδ0_pos : 0 < δ0
  hδ0_le : δ0 ≤ 1 / 4
  hL_big : 1000 ≤ Real.log (p : ℝ)
  hpτ_half : Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma) ≤ 1 / 2
  hM_pos : (1 : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2)
  hM_le_gram : (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ))
  hM_le_100 : (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ (p : ℝ) / 100
  hpar_sm : 10 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ≤ 1 / 100
  hupar_sm : 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) ≤ 1
  hαc_sm : 2 * recConst * Real.log (p : ℝ) ^ 2 / (0.99 ^ 2 * (p : ℝ)) ≤ 1 / 100
  hbig_E : 132 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ)
  hE_small : 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 4
  hlog_p_sq : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ)
  -- `u_∥` smallness for C12 (`7 p^(-γ₂/2) L ≤ δ0 / 100`)
  hupar_c12 : 7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * Real.log (p : ℝ) ≤ δ0 / 100
  -- All 4 deterministic bulk error terms `≤ δ0 / 80` (which is also `≤ 1/32` since `δ0 ≤ 1/4`!)
  hs_small :
    let L := Real.log (p : ℝ)
    let ηmax := 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L
    let fbarMax := ηmax + 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4))
    (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) + fbarMax ≤ δ0 / 80 ∧
    (ηmax + fbarMax) * (32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ))) ≤ δ0 / 80
  hcancel_small :
    let L := Real.log (p : ℝ)
    let qLo := 0.99 * (p : ℝ)
    let nHi := (p : ℝ) * L ^ 2
    let αHi := L
    let κHi := 0.68 * (p : ℝ) / L
    let pτHi := Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)
    (αHi / (qLo - 1) + 2 * nHi * αHi / ((qLo - 1) * (qLo + 2)) +
      2 * nHi * κHi / (qLo * (qLo - 1) * (qLo + 2))) +
    2 * nHi * (28 * κHi / qLo ^ 2 * Real.sqrt pτHi + 16 * κHi / qLo ^ 2 * Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3)) ≤
      δ0 / 80
  hδ_small :
    let L := Real.log (p : ℝ)
    let qLo := 0.99 * (p : ℝ)
    let nHi := (p : ℝ) * L ^ 2
    let κHi := 0.68 * (p : ℝ) / L
    let pτHi := Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)
    let ηmax := 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L
    let fbarMax := ηmax + 4 * Real.sqrt pτHi / L + (p : ℝ) ^ (-(rankOneGamma / 4))
    let μeh := 4 * κHi / qLo ^ 2 * (2 * (L / 100) / (p : ℝ) + 1 / qLo) + 18 * κHi / qLo ^ 2 * Real.sqrt pτHi
    let BEh := nHi * (μeh + (4 / qLo) * (120 * κHi ^ 4 / qLo ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt (nHi * L) / qLo
    (32 * nHi / qLo) *
      (8 * BEh + 32 * (nHi / qLo) * (ηmax + fbarMax) +
        768 * (nHi / qLo) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))) ≤ δ0 / 80
  hprob_slice :
    let L := Real.log (p : ℝ)
    let qLo := 0.99 * (p : ℝ)
    let nHi := (p : ℝ) * L ^ 2
    2 * Real.exp (-qLo / 4) +
    2 * Real.sqrt 5 * nHi * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4 +
    2 * Real.sqrt 5 * nHi / (p : ℝ) ^ 4 +
    (4 / L ^ 2) / (qLo * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2) +
    ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ) +
    4 * Real.sqrt 5 * nHi ^ 2 / (p : ℝ) ^ 4 +
    nHi * Real.exp (-min (qLo / 4) (3 * qLo / (50 * L ^ 2))) +
    Real.exp (-0.7 * qLo) +
    2 * nHi * Real.exp (-min (16 * L) (2 * Real.sqrt (qLo * L))) +
    20000000 / (δ0 ^ 2 * (p : ℝ)) ≤ ε / 4
  hprob_top :
    (p : ℝ) * Real.log (p : ℝ) ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) /
      (p : ℝ) ^ (1 - rankOneGamma / 2) +
    Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ ε / 4

/-- Helper: `C * (log p)^r ≤ p^a` eventually for any `r : ℕ`, `a > 0`. -/
private lemma eventually_log_pow_le_rpow (C a : ℝ) (r : ℕ) (hC : 0 ≤ C) (ha : 0 < a) :
    ∀ᶠ p : ℕ in atTop, C * Real.log (p : ℝ) ^ r ≤ (p : ℝ) ^ a := by
  rcases eq_or_ne r 0 with rfl | hr
  · filter_upwards [((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop C)] with p hp; simpa using hp
  · have ht := isLittleO_log_rpow_atTop (show 0 < a / (r : ℝ) by positivity)
    rw [Asymptotics.isLittleO_iff] at ht
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (ht (show 0 < ((max 1 C) ^ (1 / (r : ℝ)))⁻¹ by positivity)), Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hle : Real.log (p : ℝ) ≤ ((max 1 C) ^ (1 / (r : ℝ)))⁻¹ * (p : ℝ) ^ (a / (r : ℝ)) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hp; exact hp
    have hpow := pow_le_pow_left₀ hlog_nn hle r
    rw [mul_pow, inv_pow,
      ← Real.rpow_natCast ((max 1 C) ^ (1 / (r : ℝ))) r,
      ← Real.rpow_mul (by linarith [le_max_left (1 : ℝ) C]),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hr), Real.rpow_one,
      ← Real.rpow_natCast ((p : ℝ) ^ (a / (r : ℝ))) r,
      ← Real.rpow_mul (by linarith),
      div_mul_cancel₀ a (Nat.cast_ne_zero.mpr hr)] at hpow
    calc C * Real.log (p : ℝ) ^ r ≤ C * ((max 1 C)⁻¹ * (p : ℝ) ^ a) := mul_le_mul_of_nonneg_left hpow hC
      _ = (C * (max 1 C)⁻¹) * (p : ℝ) ^ a := by ring
      _ ≤ 1 * (p : ℝ) ^ a := mul_le_mul_of_nonneg_right
          (by rw [mul_inv_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))]
              simpa only [one_mul] using le_max_right (1 : ℝ) C) (Real.rpow_nonneg (by linarith) _)
      _ = (p : ℝ) ^ a := one_mul _

private lemma eventually_rpow_log_small (C b δ : ℝ) (r : ℕ) (hC : 0 ≤ C) (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, C * Real.log (p : ℝ) ^ r * (p : ℝ) ^ (-b) ≤ δ := by
  filter_upwards [eventually_log_pow_le_rpow (C / δ) b r (by positivity) hb,
    Filter.eventually_ge_atTop 4] with p hp h4
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
  rw [Real.rpow_neg (by linarith), mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  have hmul := mul_le_mul_of_nonneg_left hp hδ.le
  have hsimp : δ * (C / δ * Real.log (p : ℝ) ^ r) = C * Real.log (p : ℝ) ^ r := by field_simp [ne_of_gt hδ]
  linarith

private lemma rankOneSliceParams_hcancel {p : ℕ} {δ0 η : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hδ0_pos : 0 < δ0) (hη_δ : η ≤ δ0 / 10 ^ 10)
    (hL_ge : 1000 ≤ Real.log (p : ℝ))
    (hL_le : ∀ r : ℕ, r ≤ 5 → (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ^ r ≤ η)
    (hp_g2 : (p : ℝ) ^ (-(rankOneGamma / 2)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hp_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-rankOneGamma)) = (p : ℝ) ^ (-(rankOneGamma / 2)))
    (hs5 : Real.sqrt 5 ≤ 3) (hss5 : Real.sqrt (Real.sqrt 5) ≤ 2) :
    let L := Real.log (p : ℝ)
    let qLo := 0.99 * (p : ℝ)
    let nHi := (p : ℝ) * L ^ 2
    let αHi := L
    let κHi := 0.68 * (p : ℝ) / L
    let pτHi := Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)
    (αHi / (qLo - 1) + 2 * nHi * αHi / ((qLo - 1) * (qLo + 2)) +
      2 * nHi * κHi / (qLo * (qLo - 1) * (qLo + 2))) +
    2 * nHi * (28 * κHi / qLo ^ 2 * Real.sqrt pτHi + 16 * κHi / qLo ^ 2 * Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3)) ≤
      δ0 / 80 := by
  set L := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith
  dsimp only
  have hq1 : (p : ℝ) / 2 ≤ 0.99 * (p : ℝ) - 1 := by linarith
  have hq2 : (p : ℝ) / 2 ≤ 0.99 * (p : ℝ) := by linarith
  have ht1 : L / (0.99 * (p : ℝ) - 1) ≤ 2 * η := by
    calc L / (0.99 * (p : ℝ) - 1) ≤ L / ((p : ℝ) / 2) := div_le_div_of_nonneg_left hL_pos.le (by linarith) hq1
      _ = 2 * ((1 / (p : ℝ)) * L) := by ring
      _ ≤ 2 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_inv hL_pos.le) (by norm_num)
      _ ≤ 2 * η := mul_le_mul_of_nonneg_left (by simpa using hL_le 1 (by norm_num)) (by norm_num)
  have ht2 : 2 * ((p : ℝ) * L ^ 2) * L / ((0.99 * (p : ℝ) - 1) * (0.99 * (p : ℝ) + 2)) ≤ 8 * η := by
    have hden : (p : ℝ) ^ 2 / 4 ≤ (0.99 * (p : ℝ) - 1) * (0.99 * (p : ℝ) + 2) := by nlinarith only [hq1, hq2, hpR]
    calc _ ≤ 2 * ((p : ℝ) * L ^ 2) * L / ((p : ℝ) ^ 2 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 8 * ((1 / (p : ℝ)) * L ^ 3) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
      _ ≤ 8 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_inv (by positivity)) (by norm_num)
      _ ≤ 8 * η := mul_le_mul_of_nonneg_left (hL_le 3 (by norm_num)) (by norm_num)
  have ht3 : 2 * ((p : ℝ) * L ^ 2) * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ) * (0.99 * (p : ℝ) - 1) * (0.99 * (p : ℝ) + 2)) ≤ 16 * η := by
    have hden : (p : ℝ) ^ 3 / 8 ≤ 0.99 * (p : ℝ) * (0.99 * (p : ℝ) - 1) * (0.99 * (p : ℝ) + 2) := by
      have h1 : (p : ℝ) ^ 2 / 4 ≤ 0.99 * (p : ℝ) * (0.99 * (p : ℝ) - 1) := by nlinarith only [hq1, hq2, hpR]
      have h2 := mul_le_mul h1 (show (p : ℝ) / 2 ≤ 0.99 * (p : ℝ) + 2 by linarith) (by positivity) (mul_nonneg (by linarith) (by linarith))
      linarith only [h2, show (p : ℝ) ^ 2 / 4 * ((p : ℝ) / 2) = (p : ℝ) ^ 3 / 8 by ring]
    calc _ ≤ 2 * ((p : ℝ) * L ^ 2) * (0.68 * (p : ℝ) / L) / ((p : ℝ) ^ 3 / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 10.88 * ((1 / (p : ℝ)) * L) := by field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
      _ ≤ 16 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by
          have h1 : (1 / (p : ℝ)) * L ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L := mul_le_mul_of_nonneg_right hp_inv hL_pos.le
          have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L := by positivity
          linarith only [h1, hnn]
      _ ≤ 16 * η := mul_le_mul_of_nonneg_left (by simpa using hL_le 1 (by norm_num)) (by norm_num)
  have ht4 : 2 * ((p : ℝ) * L ^ 2) * (28 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
      Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) ≤ 100 * η := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), hsp_g]
    have hrew : 2 * ((p : ℝ) * L ^ 2) * (28 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        (Real.sqrt (Real.sqrt 5) * (p : ℝ) ^ (-(rankOneGamma / 2)))) =
        (2 * 28 * 0.68 / 0.99 ^ 2 : ℝ) * Real.sqrt (Real.sqrt 5) * ((p : ℝ) ^ (-(rankOneGamma / 2)) * L) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew]
    have h1 : (2 * 28 * 0.68 / 0.99 ^ 2 : ℝ) * Real.sqrt (Real.sqrt 5) ≤ 100 := by linarith only [hss5]
    have h2 : (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ η :=
      (mul_le_mul_of_nonneg_right hp_g2 hL_pos.le).trans (by simpa using hL_le 1 (by norm_num))
    exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq rfl
  have ht5 : 2 * ((p : ℝ) * L ^ 2) * (16 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
      Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3)) ≤ 200 * η := by
    have hsq : Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3) ≤ 4 / (p : ℝ) := by
      have h1 : 4 * Real.sqrt 5 / (p : ℝ) ^ 3 ≤ (4 / (p : ℝ)) ^ 2 := by
        rw [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 4 * Real.sqrt 5 * (p : ℝ) ^ 2 ≤ 16 * (p : ℝ) ^ 3 := by nlinarith only [hs5, hpR, sq_nonneg (p : ℝ)]
        linarith
      calc _ ≤ Real.sqrt ((4 / (p : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 4 / (p : ℝ) := Real.sqrt_sq (by positivity)
    have h1 : 2 * ((p : ℝ) * L ^ 2) * (16 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3)) ≤
        2 * ((p : ℝ) * L ^ 2) * (16 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * (4 / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    have hrew : 2 * ((p : ℝ) * L ^ 2) * (16 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * (4 / (p : ℝ))) =
        (2 * 16 * 0.68 * 4 / 0.99 ^ 2 : ℝ) * ((1 / (p : ℝ)) * L) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew] at h1
    have h2 : (1 / (p : ℝ)) * L ≤ η := (mul_le_mul_of_nonneg_right hp_inv hL_pos.le).trans (by simpa using hL_le 1 (by norm_num))
    have h3 : (2 * 16 * 0.68 * 4 / 0.99 ^ 2 : ℝ) * ((1 / (p : ℝ)) * L) ≤ 200 * η :=
      mul_le_mul (by norm_num) h2 (by positivity) (by norm_num)
    exact h1.trans h3
  linarith only [ht1, ht2, ht3, ht4, ht5, hη_δ, hδ0_pos,
    show 2 * ((p : ℝ) * L ^ 2) * (28 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) +
      16 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3)) =
      2 * ((p : ℝ) * L ^ 2) * (28 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) +
      2 * ((p : ℝ) * L ^ 2) * (16 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3)) by ring]

private lemma rankOneSliceParams_hBEh {p : ℕ}
    (hpR : (256 : ℝ) ≤ p) (hL_ge : 1000 ≤ Real.log (p : ℝ))
    (hp_g2 : (p : ℝ) ^ (-(rankOneGamma / 2)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hp_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-rankOneGamma)) = (p : ℝ) ^ (-(rankOneGamma / 2)))
    (hs5 : Real.sqrt 5 ≤ 3) (hss5 : Real.sqrt (Real.sqrt 5) ≤ 2)
    (hsqrtL_le : Real.sqrt (Real.log (p : ℝ)) ≤ Real.log (p : ℝ))
    (h1_over_sqrtp : 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4))) :
    let L := Real.log (p : ℝ)
    ((p : ℝ) * L ^ 2) * ((4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ))) +
        18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) +
        4 / (0.99 * (p : ℝ)) * (120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt (((p : ℝ) * L ^ 2) * L) / (0.99 * (p : ℝ)) ≤
      700 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) := by
  set L := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith
  have hμeh_b : ((p : ℝ) * L ^ 2) * (4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
      (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ))) +
      18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) ≤
      50 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2) := by
    have ha : 2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ)) ≤ L / (p : ℝ) := by
      have h1 : 1 / (0.99 * (p : ℝ)) ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      have h2 : 2 * (L / 100) / (p : ℝ) + 2 / (p : ℝ) ≤ L / (p : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hterm1 : ((p : ℝ) * L ^ 2) * (4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ)))) ≤ 3 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha (show 0 ≤ 4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 by positivity))
        (show 0 ≤ (p : ℝ) * L ^ 2 by positivity)
      have hrew : ((p : ℝ) * L ^ 2) * (4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * (L / (p : ℝ))) =
          (4 * 0.68 / 0.99 ^ 2 : ℝ) * ((1 / (p : ℝ)) * L ^ 2) := by
        field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
      rw [hrew] at h1
      exact h1.trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hp_inv (sq_nonneg L)) (by positivity) (by norm_num))
    have hterm2 : ((p : ℝ) * L ^ 2) * (18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) ≤ 30 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2) := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), hsp_g]
      have hrew : ((p : ℝ) * L ^ 2) * (18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
          (Real.sqrt (Real.sqrt 5) * (p : ℝ) ^ (-(rankOneGamma / 2)))) =
          (18 * 0.68 / 0.99 ^ 2 : ℝ) * Real.sqrt (Real.sqrt 5) * ((p : ℝ) ^ (-(rankOneGamma / 2)) * L) := by
        field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
      rw [hrew]
      have h1 : (18 * 0.68 / 0.99 ^ 2 : ℝ) * Real.sqrt (Real.sqrt 5) ≤ 30 := by linarith only [hss5]
      have h2 : (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2 :=
        mul_le_mul hp_g2 (by nlinarith) hL_pos.le (Real.rpow_nonneg (by linarith) _)
      exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2 := by positivity
    linarith only [hterm1, hterm2, hnn,
      show ((p : ℝ) * L ^ 2) * (4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
          (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ))) +
        18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) =
        ((p : ℝ) * L ^ 2) * (4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
          (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ)))) +
        ((p : ℝ) * L ^ 2) * (18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
          Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) by ring]
  have hrem_b : ((p : ℝ) * L ^ 2) * ((4 / (0.99 * (p : ℝ))) *
      (120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4) ^ (1 / 4 : ℝ) *
      Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) ≤
      100 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2) := by
    have hA : (120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4) ^ (1 / 4 : ℝ) ≤ 3 / L := by
      have h1 : 120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4 ≤ (3 / L) ^ 4 := by
        have hrew : 120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4 =
            (120 * 0.68 ^ 4 / 0.99 ^ 4 : ℝ) / L ^ 4 := by
          field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
        rw [hrew, div_pow, show (3 : ℝ) ^ 4 = 81 by norm_num]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc _ ≤ ((3 / L) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 3 / L := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hB : Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) ≤ 5 / (p : ℝ) := by
      have h1 : 4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4 ≤ (5 / (p : ℝ)) ^ 2 := by
        rw [div_pow, show (5 : ℝ) ^ 2 = 25 by norm_num]
        have ha : 4 * Real.sqrt 5 / (p : ℝ) ^ 3 ≤ 12 / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hs5, hpR, sq_nonneg (p : ℝ)]
        have hb : 2 * Real.sqrt 5 / (p : ℝ) ^ 4 ≤ 6 / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
          have h24 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
            nlinarith only [hp1, sq_nonneg (p : ℝ), show (p : ℝ) ^ 4 = (p : ℝ) ^ 2 * (p : ℝ) ^ 2 by ring]
          nlinarith only [hs5, h24, sq_nonneg (p : ℝ)]
        have hnn : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
        linarith only [ha, hb, hnn, show 12 / (p : ℝ) ^ 2 = 12 * (1 / (p : ℝ) ^ 2) by ring,
          show 6 / (p : ℝ) ^ 2 = 6 * (1 / (p : ℝ) ^ 2) by ring, show 25 / (p : ℝ) ^ 2 = 25 * (1 / (p : ℝ) ^ 2) by ring]
      calc _ ≤ Real.sqrt ((5 / (p : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 5 / (p : ℝ) := Real.sqrt_sq (by positivity)
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hA (show 0 ≤ 4 / (0.99 * (p : ℝ)) by positivity)) hB (Real.sqrt_nonneg _) (by positivity))
      (show 0 ≤ (p : ℝ) * L ^ 2 by positivity)
    have hrew : ((p : ℝ) * L ^ 2) * (4 / (0.99 * (p : ℝ)) * (3 / L) * (5 / (p : ℝ))) =
        (60 / 0.99 : ℝ) * ((1 / (p : ℝ)) * L) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew] at h1
    have h2 : (1 / (p : ℝ)) * L ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2 :=
      mul_le_mul hp_inv (by nlinarith) hL_pos.le (by positivity)
    exact h1.trans (mul_le_mul (by norm_num) h2 (by positivity) (by norm_num))
  have hdev_b : 400 * L * Real.sqrt (((p : ℝ) * L ^ 2) * L) / (0.99 * (p : ℝ)) ≤
      500 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) := by
    have hsq : Real.sqrt (((p : ℝ) * L ^ 2) * L) = Real.sqrt (p : ℝ) * L * Real.sqrt L := by
      rw [show ((p : ℝ) * L ^ 2) * L = (p : ℝ) * (L * L) * L by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by linarith), Real.sqrt_mul_self hL_pos.le]
    rw [hsq]
    have hrew : 400 * L * (Real.sqrt (p : ℝ) * L * Real.sqrt L) / (0.99 * (p : ℝ)) =
        (400 / 0.99 : ℝ) * ((1 / Real.sqrt (p : ℝ)) * (L ^ 2 * Real.sqrt L)) := by
      have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      calc 400 * L * (Real.sqrt (p : ℝ) * L * Real.sqrt L) / (0.99 * (p : ℝ))
          = 400 * L * (Real.sqrt (p : ℝ) * L * Real.sqrt L) / (0.99 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ))) := by
              rw [Real.mul_self_sqrt (by linarith)]
        _ = (400 / 0.99 : ℝ) * ((1 / Real.sqrt (p : ℝ)) * (L ^ 2 * Real.sqrt L)) := by
              field_simp [hsp_ne]; try ring
    rw [hrew]
    have h2 : (1 / Real.sqrt (p : ℝ)) * (L ^ 2 * Real.sqrt L) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3 :=
      mul_le_mul h1_over_sqrtp (by nlinarith [sq_nonneg L, hsqrtL_le]) (by positivity) (by positivity)
    exact mul_le_mul (by norm_num) h2 (by positivity) (by norm_num)
  have h23 : (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg L]) (Real.rpow_nonneg (by linarith) _)
  have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3 := by positivity
  dsimp only
  rw [mul_add]; linarith only [hμeh_b, hrem_b, hdev_b, h23, hnn]

private lemma rankOneSliceParams_hδ {p : ℕ} {δ0 η : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hδ0_pos : 0 < δ0) (hη_δ : η ≤ δ0 / 10 ^ 10)
    (hL_ge : 1000 ≤ Real.log (p : ℝ))
    (hdec : (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ^ 5 ≤ η)
    (hp_g2 : (p : ℝ) ^ (-(rankOneGamma / 2)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hp_18 : (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hp_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-rankOneGamma)) = (p : ℝ) ^ (-(rankOneGamma / 2)))
    (hs5 : Real.sqrt 5 ≤ 3) (hss5 : Real.sqrt (Real.sqrt 5) ≤ 2)
    (hsqrtL_le : Real.sqrt (Real.log (p : ℝ)) ≤ Real.log (p : ℝ))
    (h1_over_sqrtp : 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4))) :
    let L := Real.log (p : ℝ)
    let qLo := 0.99 * (p : ℝ)
    let nHi := (p : ℝ) * L ^ 2
    let κHi := 0.68 * (p : ℝ) / L
    let pτHi := Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)
    let ηmax := 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L
    let fbarMax := ηmax + 4 * Real.sqrt pτHi / L + (p : ℝ) ^ (-(rankOneGamma / 4))
    let μeh := 4 * κHi / qLo ^ 2 * (2 * (L / 100) / (p : ℝ) + 1 / qLo) + 18 * κHi / qLo ^ 2 * Real.sqrt pτHi
    let BEh := nHi * (μeh + (4 / qLo) * (120 * κHi ^ 4 / qLo ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt (nHi * L) / qLo
    (32 * nHi / qLo) *
      (8 * BEh + 32 * (nHi / qLo) * (ηmax + fbarMax) +
        768 * (nHi / qLo) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))) ≤ δ0 / 80 := by
  set L := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith
  dsimp only
  have hBEh_b := rankOneSliceParams_hBEh hpR hL_ge hp_g2 hp_inv hsp_g hs5 hss5 hsqrtL_le h1_over_sqrtp
  dsimp only at hBEh_b
  have hηf_b : 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L +
      (4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L +
        4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4))) ≤
      17 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by
    have ha : 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L ≤ 4 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtL_le (Real.rpow_nonneg (by linarith) _)) (by norm_num)
    have hb : 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L ≤ 8 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), hsp_g]
      have h1 : 4 * (Real.sqrt (Real.sqrt 5) * (p : ℝ) ^ (-(rankOneGamma / 2))) / L ≤ 8 * (p : ℝ) ^ (-(rankOneGamma / 4)) := by
        calc _ ≤ 4 * (2 * (p : ℝ) ^ (-(rankOneGamma / 4))) / 1 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul hss5 hp_g2 (Real.rpow_nonneg (by linarith) _) (by norm_num)) (by norm_num))
                zero_lt_one (by linarith)
          _ = 8 * (p : ℝ) ^ (-(rankOneGamma / 4)) := by ring
      have h2 : (p : ℝ) ^ (-(rankOneGamma / 4)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L :=
        le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (by linarith)
      linarith only [h1, h2]
    have hc : (p : ℝ) ^ (-(rankOneGamma / 4)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L :=
      le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (by linarith)
    linarith only [ha, hb, hc]
  have hnq : ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) ≤ 2 * L ^ 2 := by
    have hrew : ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) = (1 / 0.99 : ℝ) * L ^ 2 := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)
  have h32 : 32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) ≤ 33 * L ^ 2 := by
    have hrew : 32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) = (32 / 0.99 : ℝ) * L ^ 2 := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)
  have hinner : 8 * (((p : ℝ) * L ^ 2) * ((4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
        (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ))) +
        18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) +
        4 / (0.99 * (p : ℝ)) * (120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * L * Real.sqrt (((p : ℝ) * L ^ 2) * L) / (0.99 * (p : ℝ))) +
      32 * (((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ))) *
        (4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L +
          (4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L +
            4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4)))) +
      768 * (((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ))) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) ≤
      10000 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) := by
    have ha := mul_le_mul_of_nonneg_left hBEh_b (by norm_num : (0 : ℝ) ≤ 8)
    have hb1 := mul_le_mul (mul_le_mul_of_nonneg_left hnq (by norm_num : (0 : ℝ) ≤ 32)) hηf_b (by positivity) (by positivity)
    have hc1 := mul_le_mul (mul_le_mul_of_nonneg_left hnq (by norm_num : (0 : ℝ) ≤ 768))
      (mul_le_mul_of_nonneg_left hp_18 (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by positivity)
    have h23 : (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg L]) (Real.rpow_nonneg (by linarith) _)
    have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3 := by positivity
    linarith only [ha, hb1, hc1, h23, hnn,
      show 8 * (700 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3)) =
        5600 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) by ring,
      show 32 * (2 * L ^ 2) * (17 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L)) =
        1088 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) by ring,
      show 768 * (2 * L ^ 2) * (2 * (p : ℝ) ^ (-(rankOneGamma / 4))) =
        3072 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2) by ring]
  calc _ ≤ (33 * L ^ 2) * (10000 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3)) :=
        mul_le_mul h32 hinner (by positivity) (by positivity)
    _ = 330000 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 5) := by ring
    _ ≤ 330000 * η := mul_le_mul_of_nonneg_left hdec (by norm_num)
    _ ≤ δ0 / 80 := by linarith only [hη_δ, hδ0_pos]

private lemma rankOneSliceParams_hprob {p : ℕ} {ε δ0 η : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hε : 0 < ε) (hη_ε : η ≤ ε / 10 ^ 10)
    (hL_ge : 1000 ≤ Real.log (p : ℝ)) (hlog2_p : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ))
    (hL_le : ∀ r : ℕ, r ≤ 5 → (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ^ r ≤ η)
    (hp_g4 : (p : ℝ) ^ (-(rankOneGamma / 4)) ≤ η)
    (hp_12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hp_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hs5 : Real.sqrt 5 ≤ 3)
    (hdecp : Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ η)
    (hdecn : ((p : ℝ) * Real.log (p : ℝ) ^ 2) *
      Real.exp (-min (0.99 * (p : ℝ) / 4) (3 * (0.99 * (p : ℝ)) / (50 * Real.log (p : ℝ) ^ 2))) ≤ ε / 64)
    (hdecb : 2 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) *
      Real.exp (-min (16 * Real.log (p : ℝ)) (2 * Real.sqrt ((0.99 * (p : ℝ)) * Real.log (p : ℝ)))) ≤ ε / 64)
    (hchu : 20000000 / (δ0 ^ 2 * (p : ℝ)) ≤ ε / 64)
    (h2m6 : 2000000 * Real.log (p : ℝ) ^ 6 * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 64) :
    let L := Real.log (p : ℝ)
    let qLo := 0.99 * (p : ℝ)
    let nHi := (p : ℝ) * L ^ 2
    2 * Real.exp (-qLo / 4) +
    2 * Real.sqrt 5 * nHi * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4 +
    2 * Real.sqrt 5 * nHi / (p : ℝ) ^ 4 +
    (4 / L ^ 2) / (qLo * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2) +
    ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ) +
    4 * Real.sqrt 5 * nHi ^ 2 / (p : ℝ) ^ 4 +
    nHi * Real.exp (-min (qLo / 4) (3 * qLo / (50 * L ^ 2))) +
    Real.exp (-0.7 * qLo) +
    2 * nHi * Real.exp (-min (16 * L) (2 * Real.sqrt (qLo * L))) +
    20000000 / (δ0 ^ 2 * (p : ℝ)) ≤ ε / 4 := by
  set L := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith
  dsimp only
  have hsp_inv : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ η := by
    rw [← Real.rpow_neg (by linarith)]; exact hp_12.trans hp_g4
  have hexp_q4 : Real.exp (-(0.99 * (p : ℝ)) / 4) ≤ η := by
    refine (Real.exp_le_exp.mpr ?_).trans hdecp
    have h1 : (p : ℝ) / (12000 * L) ≤ 0.99 * (p : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [neg_div, neg_div]; linarith
  have hexp_q07 : Real.exp (-0.7 * (0.99 * (p : ℝ))) ≤ η := by
    refine (Real.exp_le_exp.mpr ?_).trans hdecp
    have h1 : (p : ℝ) / (12000 * L) ≤ 0.7 * (0.99 * (p : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [neg_div, neg_mul]; linarith
  have ht_proj : 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4 ≤ 6 * η := by
    have hMle : (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ (p : ℝ) := by
      have h1 : (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
      rwa [Real.rpow_one] at h1
    have h1 : 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4 ≤ 6 * (1 / (p : ℝ)) := by
      rw [show 6 * (1 / (p : ℝ)) = 6 / (p : ℝ) by ring, div_le_div_iff₀ (by positivity) (by linarith)]
      have ha : (p : ℝ) * L ^ 2 * (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ (p : ℝ) ^ 3 := by
        calc _ ≤ ((p : ℝ) * (p : ℝ)) * (p : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog2_p (by linarith)) hMle (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = (p : ℝ) ^ 3 := by ring
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul (show 2 * Real.sqrt 5 ≤ 6 by linarith) ha (by positivity) (by norm_num)) (by linarith : (0 : ℝ) ≤ p)
      linarith only [hb,
        show 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) * (p : ℝ) ^ (1 - rankOneGamma / 2) * (p : ℝ) =
          2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2 * (p : ℝ) ^ (1 - rankOneGamma / 2)) * (p : ℝ) by ring,
        show 6 * (p : ℝ) ^ 3 * (p : ℝ) = 6 * (p : ℝ) ^ 4 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left (hp_inv.trans hp_g4) (by norm_num))
  have ht_upar : 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) / (p : ℝ) ^ 4 ≤ 6 * η := by
    have h1 : 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) / (p : ℝ) ^ 4 ≤ 6 * (1 / (p : ℝ)) := by
      rw [show 6 * (1 / (p : ℝ)) = 6 / (p : ℝ) by ring, div_le_div_iff₀ (by positivity) (by linarith)]
      have ha : (p : ℝ) * L ^ 2 ≤ (p : ℝ) ^ 3 := by
        have hp2 : (p : ℝ) * L ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith only [hlog2_p, hpR]
        nlinarith only [hp2, hpR, sq_nonneg (p : ℝ)]
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul (show 2 * Real.sqrt 5 ≤ 6 by linarith) ha (by positivity) (by norm_num)) (by linarith : (0 : ℝ) ≤ p)
      linarith only [hb, show 6 * (p : ℝ) ^ 3 * (p : ℝ) = 6 * (p : ℝ) ^ 4 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left (hp_inv.trans hp_g4) (by norm_num))
  have ht_cheb : 4 / L ^ 2 / (0.99 * (p : ℝ) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2) ≤ 5 * η := by
    have hnum : 4 / L ^ 2 ≤ 4 := div_le_self (by norm_num) (by nlinarith)
    have hden_ge : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      calc (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 + -(rankOneGamma / 4) * 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
        _ = (p : ℝ) * (p : ℝ) ^ (-(rankOneGamma / 4) * 2) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    have h1 : 4 / L ^ 2 / (0.99 * (p : ℝ) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2) ≤ 5 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (4 : ℝ) ≤ 5 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (0.99 * (p : ℝ) ^ (1 / 2 : ℝ)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) (1 / 2 : ℝ))]; norm_num
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge (by norm_num : (0 : ℝ) ≤ 0.99))
        (show 0 ≤ 5 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ by positivity)
      linarith only [hnum, h2, h3,
        show 0.99 * ((p : ℝ) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2) =
          0.99 * (p : ℝ) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hsp_inv (by norm_num))
  have ht_pair : 4 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4 ≤ 12 * η := by
    have hrew : 4 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4 =
        4 * Real.sqrt 5 * ((1 / (p : ℝ)) * (L ^ 4 / (p : ℝ))) := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew]
    have hL4 : L ^ 4 / (p : ℝ) ≤ L ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hlog2_p (sq_nonneg L)
    have h1 : (1 / (p : ℝ)) * (L ^ 4 / (p : ℝ)) ≤ η :=
      (mul_le_mul hp_inv hL4 (by positivity) (by positivity)).trans (hL_le 2 (by norm_num))
    exact mul_le_mul (show 4 * Real.sqrt 5 ≤ 12 by linarith) h1 (by positivity) (by norm_num)
  have ht_2m6 : 2000000 * L ^ 6 / Real.sqrt (p : ℝ) ≤ ε / 64 := by
    simpa [div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg (by linarith : (0 : ℝ) ≤ p)] using h2m6
  linarith only [hexp_q4, ht_proj, ht_upar, ht_cheb, hsp_inv, ht_2m6, ht_pair,
    hdecn, hexp_q07, hdecb, hchu, hη_ε, hε]

private lemma rankOneSliceParams_hs {p : ℕ} {δ0 η : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hδ0_pos : 0 < δ0) (hη_pos : 0 < η) (hη_δ : η ≤ δ0 / 10 ^ 10)
    (hL_ge : 1000 ≤ Real.log (p : ℝ)) (hL_inv : 1 / Real.log (p : ℝ) ≤ η / 1000)
    (hL_le : ∀ r : ℕ, r ≤ 5 → (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ^ r ≤ η)
    (hp_g2 : (p : ℝ) ^ (-(rankOneGamma / 2)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-rankOneGamma)) = (p : ℝ) ^ (-(rankOneGamma / 2)))
    (hss5 : Real.sqrt (Real.sqrt 5) ≤ 2)
    (hsqrtL_le : Real.sqrt (Real.log (p : ℝ)) ≤ Real.log (p : ℝ)) :
    let L := Real.log (p : ℝ)
    let ηmax := 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L
    let fbarMax := ηmax + 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4))
    (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) + fbarMax ≤ δ0 / 80 ∧
    (ηmax + fbarMax) * (32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ))) ≤ δ0 / 80 := by
  set L := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith
  dsimp only
  have hη_b : 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L ≤ 4 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtL_le (Real.rpow_nonneg (by linarith) _)) (by norm_num)
  have hmid_b : 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L ≤
      8 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), hsp_g]
    have h1 : 4 * (Real.sqrt (Real.sqrt 5) * (p : ℝ) ^ (-(rankOneGamma / 2))) / L ≤
        8 * (p : ℝ) ^ (-(rankOneGamma / 4)) := by
      calc 4 * (Real.sqrt (Real.sqrt 5) * (p : ℝ) ^ (-(rankOneGamma / 2))) / L
          ≤ 4 * (2 * (p : ℝ) ^ (-(rankOneGamma / 4))) / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul hss5 hp_g2 (Real.rpow_nonneg (by linarith) _) (by norm_num)) (by norm_num))
              zero_lt_one (by linarith)
        _ = 8 * (p : ℝ) ^ (-(rankOneGamma / 4)) := by ring
    have h2 : (p : ℝ) ^ (-(rankOneGamma / 4)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L :=
      le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (by linarith)
    linarith only [h1, h2]
  have h1_b : (p : ℝ) ^ (-(rankOneGamma / 4)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L :=
    le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hfb_le : 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L +
      4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4)) ≤
      13 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L) := by linarith only [hη_b, hmid_b, h1_b]
  have hkap_b : (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ≤ η := by
    have hrew : (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) = (0.68 / 0.99 : ℝ) * (1 / L) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew]; linarith only [hL_inv, hη_pos]
  have h1L : (p : ℝ) ^ (-(rankOneGamma / 4)) * L ≤ η := by simpa using hL_le 1 (by norm_num)
  refine ⟨by linarith only [hkap_b, hfb_le, h1L, hη_δ, hδ0_pos], ?_⟩
  have hrat : 32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) ≤ 33 * L ^ 2 := by
    have hrew : 32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) = (32 / 0.99 : ℝ) * L ^ 2 := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)
  calc _ ≤ (17 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L)) * (33 * L ^ 2) :=
        mul_le_mul (by linarith only [hη_b, hfb_le]) hrat (by positivity) (by positivity)
    _ = 561 * ((p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 3) := by ring
    _ ≤ 561 * η := mul_le_mul_of_nonneg_left (hL_le 3 (by norm_num)) (by norm_num)
    _ ≤ δ0 / 80 := by linarith only [hη_δ, hδ0_pos]

/-- Every fixed `ε > 0` and `0 < δ0 ≤ 1/4` eventually satisfies `RankOneSliceParams p ε δ0`. -/
lemma eventually_rankOneSliceParams {ε δ0 : ℝ} (hε : 0 < ε) (hδ0_pos : 0 < δ0) (hδ0_le : δ0 ≤ 1 / 4) :
    ∀ᶠ p : ℕ in atTop, RankOneSliceParams p ε δ0 := by
  set η : ℝ := min (δ0 / 10 ^ 10) (ε / 10 ^ 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_δ : η ≤ δ0 / 10 ^ 10 := min_le_left _ _
  have hη_ε : η ≤ ε / 10 ^ 10 := min_le_right _ _
  have hL_ev : ∀ᶠ p : ℕ in atTop, (1000 / η) ≤ Real.log (p : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  have hdec_pow : ∀ᶠ p : ℕ in atTop, (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ^ 5 ≤ η := by
    filter_upwards [eventually_rpow_log_small 1 (rankOneGamma / 4) η 5 zero_le_one
      (by unfold rankOneGamma; norm_num) hη_pos] with p hp
    linarith only [hp, show (1 : ℝ) * Real.log (p : ℝ) ^ 5 * (p : ℝ) ^ (-(rankOneGamma / 4)) =
      (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.log (p : ℝ) ^ 5 by ring]
  have hdec_exp_p : ∀ᶠ p : ℕ in atTop, Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ η := by
    filter_upwards [eventually_log_pow_le_rpow (12000 * max 1 (Real.log (η⁻¹) + 1)) 1 1
      (by have : (0 : ℝ) ≤ max 1 (Real.log (η⁻¹) + 1) := le_trans zero_le_one (le_max_left _ _); positivity)
      one_pos, Filter.eventually_ge_atTop 20] with p hp h20
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    rw [Real.rpow_one, pow_one] at hp
    have harg : Real.log (η⁻¹) ≤ (p : ℝ) / (12000 * Real.log (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hm : Real.log (η⁻¹) ≤ max 1 (Real.log (η⁻¹) + 1) :=
        (by linarith : Real.log (η⁻¹) ≤ Real.log (η⁻¹) + 1).trans (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hm (show 0 ≤ 12000 * Real.log (p : ℝ) by positivity)
      linarith only [hmul, hp,
        show max 1 (Real.log (η⁻¹) + 1) * (12000 * Real.log (p : ℝ)) =
          12000 * max 1 (Real.log (η⁻¹) + 1) * Real.log (p : ℝ) by ring]
    calc Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))
        = Real.exp (-((p : ℝ) / (12000 * Real.log (p : ℝ)))) := by rw [neg_div]
      _ ≤ Real.exp (-Real.log (η⁻¹)) := Real.exp_le_exp.mpr (neg_le_neg harg)
      _ = η := by rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hη_pos), inv_inv]
  have hdec_exp_n : ∀ᶠ p : ℕ in atTop,
      ((p : ℝ) * Real.log (p : ℝ) ^ 2) *
        Real.exp (-min (0.99 * (p : ℝ) / 4) (3 * (0.99 * (p : ℝ)) / (50 * Real.log (p : ℝ) ^ 2))) ≤ ε / 64 := by
    filter_upwards [eventually_log_pow_le_rpow (400 + 200 * max 1 (Real.log (64 / ε) + 1)) 1 3
      (by have : (0 : ℝ) ≤ max 1 (Real.log (64 / ε) + 1) := le_trans zero_le_one (le_max_left _ _); positivity)
      one_pos, Filter.eventually_ge_atTop 20,
      eventually_log_pow_le_rpow 1 1 2 zero_le_one one_pos] with p hp h20 hlp2
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
    have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    rw [Real.rpow_one] at hp hlp2; rw [one_mul] at hlp2
    have hM0 : 0 ≤ max 1 (Real.log (64 / ε) + 1) := le_trans zero_le_one (le_max_left _ _)
    have hM : Real.log (64 / ε) ≤ max 1 (Real.log (64 / ε) + 1) :=
      (by linarith : Real.log (64 / ε) ≤ Real.log (64 / ε) + 1).trans (le_max_right _ _)
    have hlog23 : Real.log (p : ℝ) ^ 2 ≤ Real.log (p : ℝ) ^ 3 := by nlinarith [sq_nonneg (Real.log (p : ℝ))]
    have hmin_ge : 3 * Real.log (p : ℝ) + Real.log (64 / ε) ≤
        min (0.99 * (p : ℝ) / 4) (3 * (0.99 * (p : ℝ)) / (50 * Real.log (p : ℝ) ^ 2)) := by
      have h2' : 3 * Real.log (p : ℝ) + Real.log (64 / ε) ≤ 3 * (0.99 * (p : ℝ)) / (50 * Real.log (p : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hstep := mul_le_mul_of_nonneg_left (show 3 * Real.log (p : ℝ) + Real.log (64 / ε) ≤
          3 * Real.log (p : ℝ) + max 1 (Real.log (64 / ε) + 1) by linarith)
          (show 0 ≤ 50 * Real.log (p : ℝ) ^ 2 by positivity)
        have h1'' : 50 * Real.log (p : ℝ) ^ 2 * max 1 (Real.log (64 / ε) + 1) ≤
            50 * Real.log (p : ℝ) ^ 3 * max 1 (Real.log (64 / ε) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog23 (by norm_num)) hM0
        have h3 := pow_nonneg (show 0 ≤ Real.log (p : ℝ) by linarith) 3
        nlinarith only [hstep, h1'', hp, hM0, h3]
      have hle_min : 3 * (0.99 * (p : ℝ)) / (50 * Real.log (p : ℝ) ^ 2) ≤ 0.99 * (p : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq1 : (1 : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
        nlinarith only [hpR, hsq1]
      exact le_min (h2'.trans hle_min) h2'
    calc ((p : ℝ) * Real.log (p : ℝ) ^ 2) * Real.exp (-min _ _)
        ≤ (p : ℝ) ^ 2 * Real.exp (-(3 * Real.log (p : ℝ) + Real.log (64 / ε))) :=
          mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (Real.exp_nonneg _) (by positivity)
      _ = (p : ℝ) ^ 2 * (((p : ℝ) ^ 3)⁻¹ * (ε / 64)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
            show (3 : ℝ) * Real.log (p : ℝ) = ((3 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log (by positivity), inv_div]
      _ = (ε / 64) / (p : ℝ) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]
      _ ≤ ε / 64 := div_le_self (by positivity) (by linarith)
  have hdec_exp_b : ∀ᶠ p : ℕ in atTop,
      2 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) * Real.exp (-min (16 * Real.log (p : ℝ))
        (2 * Real.sqrt ((0.99 * (p : ℝ)) * Real.log (p : ℝ)))) ≤ ε / 64 := by
    filter_upwards [Filter.eventually_ge_atTop 20,
      eventually_log_pow_le_rpow 256 1 1 (by norm_num) one_pos,
      eventually_rpow_log_small (2 * 64 / ε) 14 1 2 (by positivity) (by norm_num) one_pos] with p h20 h256 h14
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
    have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    rw [pow_one, Real.rpow_one] at h256
    have hmin_eq : 16 * Real.log (p : ℝ) ≤ 2 * Real.sqrt ((0.99 * (p : ℝ)) * Real.log (p : ℝ)) := by
      have hsq : (16 * Real.log (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((0.99 * (p : ℝ)) * Real.log (p : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    rw [min_eq_left hmin_eq, show -(16 * Real.log (p : ℝ)) = -((16 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [Real.rpow_neg (by linarith), show (p : ℝ) ^ (14 : ℝ) = (p : ℝ) ^ 14 by exact_mod_cast Real.rpow_natCast (p : ℝ) 14] at h14
    have h14' : 2 * Real.log (p : ℝ) ^ 2 * ((p : ℝ) ^ 14)⁻¹ ≤ ε / 64 := by
      have hmul := mul_le_mul_of_nonneg_left h14 (show 0 ≤ ε / 64 by positivity)
      have hl : ε / 64 * (2 * 64 / ε * Real.log (p : ℝ) ^ 2 * ((p : ℝ) ^ 14)⁻¹) =
          2 * Real.log (p : ℝ) ^ 2 * ((p : ℝ) ^ 14)⁻¹ := by field_simp [ne_of_gt hε]
      linarith
    have hp15 : (p : ℝ) * ((p : ℝ) ^ 16)⁻¹ ≤ ((p : ℝ) ^ 14)⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity), mul_comm, le_mul_inv_iff₀ (by positivity)]
      calc (p : ℝ) * (p : ℝ) ^ 14 = (p : ℝ) ^ 15 := by ring
        _ ≤ (p : ℝ) ^ 15 * (p : ℝ) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = (p : ℝ) ^ 16 := by ring
    calc 2 * ((p : ℝ) * Real.log (p : ℝ) ^ 2) * ((p : ℝ) ^ 16)⁻¹
        = 2 * Real.log (p : ℝ) ^ 2 * ((p : ℝ) * ((p : ℝ) ^ 16)⁻¹) := by ring
      _ ≤ 2 * Real.log (p : ℝ) ^ 2 * ((p : ℝ) ^ 14)⁻¹ := mul_le_mul_of_nonneg_left hp15 (by positivity)
      _ ≤ ε / 64 := h14'
  have hcheb_u : ∀ᶠ p : ℕ in atTop, 20000000 / (δ0 ^ 2 * (p : ℝ)) ≤ ε / 64 := by
    filter_upwards [eventually_rpow_log_small (20000000 / δ0 ^ 2) 1 (ε / 64) 0 (by positivity) one_pos
      (by positivity), Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    rw [pow_zero, mul_one, Real.rpow_neg_one] at hp
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hp
  filter_upwards [Filter.eventually_ge_atTop 256, hL_ev, hdec_pow, hdec_exp_p, hdec_exp_n, hdec_exp_b,
    hcheb_u, eventually_log_pow_le_rpow 132 (5 / 8) 2 (by norm_num) (by norm_num),
    eventually_log_pow_le_rpow 1 1 2 zero_le_one one_pos,
    eventually_rpow_log_small 2000000 (1 / 2) (ε / 64) 6 (by norm_num) (by norm_num) (by positivity)]
    with p h256 hL_η hdec hdecp hdecn hdecb hchu hbigE hlp2 h2m6
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast h256
  have hlog2_p : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by simpa using hlp2
  have hη_lt1 : η ≤ 1 / 10 ^ 10 := hη_δ.trans (by linarith)
  have hL_ge : 1000 ≤ Real.log (p : ℝ) := by
    have : (1000 : ℝ) ≤ 1000 / η := by rw [le_div_iff₀ hη_pos]; linarith
    exact this.trans hL_η
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hL_inv : 1 / Real.log (p : ℝ) ≤ η / 1000 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num), one_mul]
    exact (div_le_iff₀ hη_pos).mp hL_η |> fun h => by linarith
  set L := Real.log (p : ℝ)
  have hL_le : ∀ r : ℕ, r ≤ 5 → (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ r ≤ η := fun r hr => by
    have hpow : L ^ r ≤ L ^ 5 := pow_le_pow_right₀ (by linarith) hr
    exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith) _)).trans hdec
  have hp_g4 : (p : ℝ) ^ (-(rankOneGamma / 4)) ≤ η := by simpa using hL_le 0 (by norm_num)
  have hp_g2 : (p : ℝ) ^ (-(rankOneGamma / 2)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
  have hp_g : (p : ℝ) ^ (-rankOneGamma) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
  have hp_18 : (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
  have hp_12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
  have hp_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rankOneGamma; norm_num)
  have hsp_g : Real.sqrt ((p : ℝ) ^ (-rankOneGamma)) = (p : ℝ) ^ (-(rankOneGamma / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
  have hM_over_p : (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(rankOneGamma / 2)) := by
    calc (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ)
        = (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (p : ℝ) ^ (1 - rankOneGamma / 2 - 1) := (Real.rpow_sub (by linarith) _ _).symm
      _ = (p : ℝ) ^ (-(rankOneGamma / 2)) := by congr 1; ring
  have hs5 : Real.sqrt 5 ≤ 3 := by
    have hsq : Real.sqrt 5 ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  have hss5 : Real.sqrt (Real.sqrt 5) ≤ 2 := by
    have hsq : Real.sqrt (Real.sqrt 5) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  have hsqrtL_le : Real.sqrt L ≤ L := by
    have hsq : Real.sqrt L ^ 2 ≤ L ^ 2 := by rw [Real.sq_sqrt hL_pos.le]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hL_pos.le hsq
  have h1_over_sqrtp : 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; exact hp_12
  refine ⟨h256, hδ0_pos, hδ0_le, hL_ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbigE, ?_, hlog2_p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hpτ_half`
    have h1 := mul_le_mul hs5 (hp_g.trans hp_g4) (Real.rpow_nonneg (by linarith) _) (by norm_num)
    linarith only [h1, hη_lt1]
  · exact Real.one_le_rpow (by linarith) (by unfold rankOneGamma; norm_num)
  · -- `hM_le_gram`
    change (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ (p : ℝ) / (20000 * L)
    rw [le_div_iff₀ (by positivity)]
    have h1 : (p : ℝ) ^ (1 - rankOneGamma / 2) * (20000 * L) = (p : ℝ) * (20000 * ((p : ℝ) ^ (-(rankOneGamma / 2)) * L)) := by
      rw [← hM_over_p]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [h1]
    have h2 : 20000 * ((p : ℝ) ^ (-(rankOneGamma / 2)) * L) ≤ 1 := by
      have ha : (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ η :=
        (mul_le_mul_of_nonneg_right hp_g2 hL_pos.le).trans (by simpa using hL_le 1 (by norm_num))
      linarith only [ha, hη_lt1]
    nlinarith only [h2, hpR]
  · -- `hM_le_100`
    rw [le_div_iff₀ (by norm_num)]
    have h1 : (p : ℝ) ^ (1 - rankOneGamma / 2) * 100 = (p : ℝ) * (100 * (p : ℝ) ^ (-(rankOneGamma / 2))) := by
      rw [← hM_over_p]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [h1]
    have h2 : 100 * (p : ℝ) ^ (-(rankOneGamma / 2)) ≤ 1 := by linarith only [hp_g2, hp_g4, hη_lt1]
    nlinarith only [h2, hpR]
  · -- `hpar_sm`
    change 10 * (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ 1 / 100
    rw [mul_assoc]
    have ha : (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ η :=
      (mul_le_mul_of_nonneg_right hp_g2 hL_pos.le).trans (by simpa using hL_le 1 (by norm_num))
    linarith only [ha, hη_lt1]
  · -- `hupar_sm`
    change 900 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L ≤ 1
    rw [mul_assoc]
    have ha : (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L ≤ η :=
      (mul_le_mul_of_nonneg_left hsqrtL_le (Real.rpow_nonneg (by linarith) _)).trans (by simpa using hL_le 1 (by norm_num))
    linarith only [ha, hη_lt1]
  · -- `hαc_sm`
    change 2 * recConst * L ^ 2 / (0.99 ^ 2 * (p : ℝ)) ≤ 1 / 100
    rw [div_le_iff₀ (by positivity)]
    have h1 : L ^ 2 / (p : ℝ) ≤ η := by
      calc L ^ 2 / (p : ℝ) = (1 / (p : ℝ)) * L ^ 2 := by ring
        _ ≤ (p : ℝ) ^ (-(rankOneGamma / 4)) * L ^ 2 := mul_le_mul_of_nonneg_right hp_inv (sq_nonneg L)
        _ ≤ η := hL_le 2 (by norm_num)
    have h2 : L ^ 2 ≤ η * (p : ℝ) := (div_le_iff₀ (by linarith)).mp h1
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith only [h2, hη_lt1, hrc, hpR, sq_nonneg L]
  · linarith only [hp_18, hp_g4, hη_lt1]
  · -- `hupar_c12`
    change 7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ δ0 / 100
    rw [mul_assoc]
    have ha : (p : ℝ) ^ (-(rankOneGamma / 2)) * L ≤ η :=
      (mul_le_mul_of_nonneg_right hp_g2 hL_pos.le).trans (by simpa using hL_le 1 (by norm_num))
    linarith only [ha, hη_δ, hδ0_pos]
  · exact rankOneSliceParams_hs hpR hδ0_pos hη_pos hη_δ hL_ge hL_inv hL_le hp_g2 hsp_g hss5 hsqrtL_le
  · exact rankOneSliceParams_hcancel hpR hδ0_pos hη_δ hL_ge hL_le hp_g2 hp_inv hsp_g hs5 hss5
  · exact rankOneSliceParams_hδ hpR hδ0_pos hη_δ hL_ge hdec hp_g2 hp_18 hp_inv hsp_g hs5 hss5 hsqrtL_le h1_over_sqrtp
  · exact rankOneSliceParams_hprob hpR hε hη_ε hL_ge hlog2_p hL_le hp_g4 hp_12 hp_inv hs5 hdecp hdecn hdecb hchu h2m6
  · -- `hprob_top`
    change (p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2) +
      Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * L)) ≤ ε / 4
    have hpow : (p : ℝ) * (p : ℝ) ^ (-rankOneGamma) / (p : ℝ) ^ (1 - rankOneGamma / 2) =
        (p : ℝ) ^ (-(rankOneGamma / 2)) := by
      calc (p : ℝ) * (p : ℝ) ^ (-rankOneGamma) / (p : ℝ) ^ (1 - rankOneGamma / 2)
          = (p : ℝ) ^ (1 + -rankOneGamma) / (p : ℝ) ^ (1 - rankOneGamma / 2) := by
            rw [Real.rpow_add (by linarith), Real.rpow_one]
        _ = (p : ℝ) ^ (1 + -rankOneGamma - (1 - rankOneGamma / 2)) := (Real.rpow_sub (by linarith) _ _).symm
        _ = (p : ℝ) ^ (-(rankOneGamma / 2)) := by congr 1; ring
    have h1 : (p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2) ≤ 3 * η := by
      have hrew : (p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2) =
          Real.sqrt 5 * (((p : ℝ) * (p : ℝ) ^ (-rankOneGamma) / (p : ℝ) ^ (1 - rankOneGamma / 2)) * L ^ 2) := by ring
      rw [hrew, hpow]
      have h2 : (p : ℝ) ^ (-(rankOneGamma / 2)) * L ^ 2 ≤ η :=
        (mul_le_mul_of_nonneg_right hp_g2 (sq_nonneg L)).trans (hL_le 2 (by norm_num))
      exact mul_le_mul hs5 h2 (by positivity) (by norm_num)
    have h3 : Real.sqrt 5 / (p : ℝ) ≤ 3 * η := by
      rw [show Real.sqrt 5 / (p : ℝ) = Real.sqrt 5 * (1 / (p : ℝ)) by ring]
      exact mul_le_mul hs5 (hp_inv.trans hp_g4) (by positivity) (by norm_num)
    linarith only [h1, h3, hdecp, hη_ε, hε]

/-! ## 3. Conditional bulk slice bound (Step 5.3 + Lemma 5.1 direction `û_⊥`) -/

private lemma rankOne_bulk_slice_det_delta {p m q n : ℕ} {ε δ0 : ℝ} (hP : RankOneSliceParams p ε δ0)
    (hmq : m + q = p) (hq2 : 2 ≤ q) (hn1 : 1 ≤ n)
    (hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ)) (hn_le_pL2 : (n : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2)
    {u : Fin p → ℝ} {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    {Stop : Matrix (Fin p) (Fin p) ℝ} {cStar : ℝ} (hcStar_pos : 0 < cStar)
    (hκ_nn : 0 ≤ rankOneKappa n (orthComplementCols p q (perpProjMat Dpos)) u cStar)
    (hκ_le : rankOneKappa n (orthComplementCols p q (perpProjMat Dpos)) u cStar ≤ 0.68 * (p : ℝ) / Real.log (p : ℝ))
    (hpτ_le : 1 - (sphereMeasure p (rankOneBulkSet p u)).toReal ≤ Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))
    {Dneg : Fin n → Fin p → ℝ}
    (hunit : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hproj_lt1 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1)
    (huperp_pos : 0 < euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec u))
    (hw_le5 : ∀ b : Fin n, |rankOneWraw n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b)| ≤ 5)
    (hη_le : ∀ b : Fin n, |rankOneBulkEta u Stop cStar Dpos (orthComplementCols p q (perpProjMat Dpos)) Dneg b| ≤
      4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)))
    (hfbar_bd : |(n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos (orthComplementCols p q (perpProjMat Dpos)) Dneg b| ≤
      4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt (Real.log (p : ℝ)) +
        4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / Real.log (p : ℝ) + (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hE_op : opNorm (errE (fun b => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg b))) ≤
      2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))
    (hrow_l2 : ∀ i : Fin n, euclidNormSq (errE (fun j => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg j)) i) ≤
      16 * (n : ℝ) / (q : ℝ) ^ 2)
    (hCov : opNorm (∑ j : Fin n, rankOneMat (projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg j))) ≤
      32 * (n : ℝ) / (q : ℝ))
    (hEh_le :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let F := rankOneBulkSet p u
      let κ := rankOneKappa n Q u cStar
      let pτ := 1 - (sphereMeasure p F).toReal
      let μeh := 4 * κ / (q : ℝ) ^ 2 * (2 * rankOneTau p / (p : ℝ) + 1 / (q : ℝ)) +
        18 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ
      let BEh := (n : ℝ) * (μeh + (4 / (q : ℝ)) * (120 * κ ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) *
          Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * Real.log (p : ℝ) * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) / (q : ℝ)
      ∀ i : Fin n, |∑ j ∈ Finset.univ.erase i,
        errE (fun r => projUnit Q (Dneg r)) i j * rankOneWraw n Q u cStar (Dneg j)| ≤ BEh) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let y := fun b => projUnit Q (Dneg b)
    let f := rankOneBulkF u Stop cStar Dpos Q Dneg
    let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
    let ξ := fun b => f b - fbar
    let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
    opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) ≤ δ0 / 80 := by
  let Q := orthComplementCols p q (perpProjMat Dpos)
  let F := rankOneBulkSet p u
  set L := Real.log (p : ℝ)
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  have hL_pos : 0 < L := by linarith [hP.hL_big]
  have hq0 : 0 < q := by omega
  let ηmax : ℝ := 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L
  let fbarMax : ℝ := ηmax + 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4))
  have hη_nn : 0 ≤ ηmax := by dsimp only [ηmax]; positivity
  have hfbarMax_nn : 0 ≤ fbarMax := by dsimp only [fbarMax]; positivity
  have hf_fun : rankOneBulkF u Stop cStar Dpos Q Dneg =
      fun b => rankOneWraw n Q u cStar (Dneg b) + rankOneBulkEta u Stop cStar Dpos Q Dneg b :=
    funext fun b => rankOneBulkF_eq_wraw_add_eta hmq hdet u Stop (ne_of_gt hcStar_pos) Dneg b (hunit b) (hproj_lt1 b) huperp_pos
  have hfbar_bd' : |(n : ℝ)⁻¹ * ∑ b : Fin n, (rankOneWraw n Q u cStar (Dneg b) + rankOneBulkEta u Stop cStar Dpos Q Dneg b)| ≤ fbarMax := by
    rwa [← hf_fun]
  have hη_fbar1 : ηmax + fbarMax ≤ 1 := by
    have hs1 := hP.hs_small.1
    have h1 : fbarMax ≤ δ0 / 80 := by linarith only [hs1, show (0 : ℝ) ≤ (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) by positivity]
    have h2 : ηmax ≤ fbarMax := by dsimp only [fbarMax]; linarith [show (0 : ℝ) ≤ 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4)) by positivity]
    linarith only [h1, h2, hP.hδ0_le]
  have hτ_nn : 0 ≤ rankOneTau p := by unfold rankOneTau; positivity
  have h1m_nn : 0 ≤ 1 - (sphereMeasure p F).toReal := by
    have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simp only [ENNReal.toReal_one] at this; linarith
  have hdet_fit := inverse_gram_fit_det hq2 hn1 (y := fun b => projUnit Q (Dneg b))
    (fun b => projUnit_mem_unitSphere hq0 Q (Dneg b))
    (εE := 2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) (by positivity) hP.hE_small hE_op hrow_l2 hCov
    (h := fun b => rankOneWraw n Q u cStar (Dneg b))
    (η := rankOneBulkEta u Stop cStar Dpos Q Dneg)
    (ηmax := ηmax) (fbarMax := fbarMax) hη_nn hfbarMax_nn (by positivity)
    hw_le5 hη_le hη_fbar1 hfbar_bd' hEh_le
  dsimp only at hdet_fit ⊢
  rw [hf_fun]
  refine hdet_fit.trans (le_trans ?_ hP.hδ_small)
  have hnq : (n : ℝ) / (q : ℝ) ≤ ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) :=
    div_le_div₀ (by positivity) hn_le_pL2 (by positivity) hq_lo
  have h32 : 32 * (n : ℝ) / (q : ℝ) ≤ 32 * ((p : ℝ) * L ^ 2) / (0.99 * (p : ℝ)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le_pL2 (by norm_num)) (by positivity) hq_lo
  have hBEh_le :
      (n : ℝ) * ((4 * rankOneKappa n Q u cStar / (q : ℝ) ^ 2 * (2 * rankOneTau p / (p : ℝ) + 1 / (q : ℝ)) +
          18 * rankOneKappa n Q u cStar / (q : ℝ) ^ 2 * Real.sqrt (1 - (sphereMeasure p F).toReal)) +
        4 / (q : ℝ) * (120 * rankOneKappa n Q u cStar ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) *
          Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * L * Real.sqrt ((n : ℝ) * L) / (q : ℝ) ≤
      ((p : ℝ) * L ^ 2) * ((4 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 *
          (2 * (L / 100) / (p : ℝ) + 1 / (0.99 * (p : ℝ))) +
          18 * (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) ^ 2 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) +
        4 / (0.99 * (p : ℝ)) * (120 * (0.68 * (p : ℝ) / L) ^ 4 / (0.99 * (p : ℝ)) ^ 4) ^ (1 / 4 : ℝ) *
          Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * L * Real.sqrt (((p : ℝ) * L ^ 2) * L) / (0.99 * (p : ℝ)) := by
    refine add_le_add ?_ ?_
    · refine mul_le_mul hn_le_pL2 (add_le_add (add_le_add ?_ ?_) ?_) (by positivity) (by positivity)
      · exact mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hκ_le (by norm_num))
          (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2))
          (add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one (by positivity) hq_lo))
          (by positivity) (by positivity)
      · exact mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hκ_le (by norm_num))
          (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2))
          (Real.sqrt_le_sqrt hpτ_le) (Real.sqrt_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq_lo)
          (Real.rpow_le_rpow (by positivity) (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_nn hκ_le 4) (by norm_num))
            (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 4)) (by norm_num))
          (by positivity) (by positivity)) (Real.sqrt_nonneg _)
    · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn_le_pL2 hL_pos.le)) (by positivity)) (by positivity) hq_lo
  exact mul_le_mul h32 (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBEh_le (by norm_num))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnq (by norm_num)) (add_nonneg hη_nn hfbarMax_nn)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnq (by norm_num)) (by positivity)))
    (by positivity) (by positivity)

/-- Deterministic part of `rankOne_bulk_slice_bound`. Given the two membership conditions
    and nine numerical bounds on `Dneg`, this step proves
    `G_ŷ * G_ŷ⁻¹ = 1`, `1/4 ≤ λ_min(R_bulk)`, and `|û_⊥ᵀ R_bulk û_⊥ - 1| ≤ δ₀ / 10`. -/
private lemma rankOne_bulk_slice_det {p m q n : ℕ} {ε δ0 : ℝ} (hP : RankOneSliceParams p ε δ0)
    (hm : 1 ≤ m) (hm_hi : (m : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2))
    (hmq : m + q = p) (hqn : q ≤ n)
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2)
    {u : Fin p → ℝ} (hu : u ∈ unitSphere p)
    {Dpos : Fin m → Fin p → ℝ} (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4)
    {Stop : Matrix (Fin p) (Fin p) ℝ} {cStar : ℝ}
    (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar)
    (hc_hi : cStar ≤ 5 * Real.log (p : ℝ) / (p : ℝ))
    (hDpos_sc : ∀ a : Fin m, (u ⬝ᵥ Dpos a) ^ 2 ≤ cStar)
    (hStop : ∀ d : Fin p → ℝ,
      0 ≤ d ⬝ᵥ Stop.mulVec d ∧
      d ⬝ᵥ Stop.mulVec d ≤ (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec d))
    (hpτ_le : 1 - (sphereMeasure p (rankOneBulkSet p u)).toReal ≤ Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))
    (hpτ_half : 1 - (sphereMeasure p (rankOneBulkSet p u)).toReal ≤ 1 / 2)
    {Dneg : Fin n → Fin p → ℝ}
    (hunit : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hDneg_F : ∀ b : Fin n, Dneg b ∈ rankOneBulkSet p u)
    (hW_op : opNorm (weightedW (orthComplementCols p q (perpProjMat Dpos))
      (rankOneW n (orthComplementCols p q (perpProjMat Dpos)) u cStar) (rankOneBulkSet p u) Dneg) ≤ 1 / 2)
    (hW_u : |projUnit (orthComplementCols p q (perpProjMat Dpos)) u ⬝ᵥ
      (weightedW (orthComplementCols p q (perpProjMat Dpos))
        (rankOneW n (orthComplementCols p q (perpProjMat Dpos)) u cStar) (rankOneBulkSet p u) Dneg).mulVec
        (projUnit (orthComplementCols p q (perpProjMat Dpos)) u)| ≤ δ0 / 80)
    (hproj_le : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤
      10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ))
    (hupar_le : ∀ b : Fin n, ((topProjMat Dpos).mulVec u ⬝ᵥ Dneg b) ^ 2 ≤
      10 * Real.log (p : ℝ) / (p : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec u))
    (havg_w : |(n : ℝ)⁻¹ * (∑ b : Fin n, rankOneWraw n (orthComplementCols p q (perpProjMat Dpos)) u cStar (Dneg b)) -
      ∫ d, rankOneWraw n (orthComplementCols p q (perpProjMat Dpos)) u cStar d ∂(condSphereMeasure p (rankOneBulkSet p u))| ≤
      (p : ℝ) ^ (-(rankOneGamma / 4)))
    (hE_op : opNorm (errE (fun b => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg b))) ≤
      2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))
    (hrow_l2 : ∀ i : Fin n, euclidNormSq (errE (fun j => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg j)) i) ≤
      16 * (n : ℝ) / (q : ℝ) ^ 2)
    (hCov : opNorm (∑ j : Fin n, rankOneMat (projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg j))) ≤
      32 * (n : ℝ) / (q : ℝ))
    (hEh_le :
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let F := rankOneBulkSet p u
      let κ := rankOneKappa n Q u cStar
      let pτ := 1 - (sphereMeasure p F).toReal
      let μeh := 4 * κ / (q : ℝ) ^ 2 * (2 * rankOneTau p / (p : ℝ) + 1 / (q : ℝ)) +
        18 * κ / (q : ℝ) ^ 2 * Real.sqrt pτ
      let BEh := (n : ℝ) * (μeh + (4 / (q : ℝ)) * (120 * κ ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) *
          Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * Real.log (p : ℝ) * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) / (q : ℝ)
      ∀ i : Fin n, |∑ j ∈ Finset.univ.erase i,
        errE (fun r => projUnit Q (Dneg r)) i j * rankOneWraw n Q u cStar (Dneg j)| ≤ BEh) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    (∀ b : Fin n, Dneg b ∈ unitSphere p ∧ euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1) ∧
    gramSqMat (fun b => projUnit Q (Dneg b)) * (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1 ∧
    (1 / 4 : ℝ) ≤ lambdaMin (rankOneRbulk u Stop cStar Dpos Q Dneg) ∧
    |projUnit Q u ⬝ᵥ (rankOneRbulk u Stop cStar Dpos Q Dneg).mulVec (projUnit Q u) - 1| ≤ δ0 / 10 := by
  intro Q
  set F := rankOneBulkSet p u
  set L := Real.log (p : ℝ)
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  have hL_pos : 0 < L := by linarith [hP.hL_big]
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ) := by
    have hmqR : (m : ℝ) + (q : ℝ) = (p : ℝ) := by exact_mod_cast hmq
    linarith [hm_hi, hP.hM_le_100]
  have hq64 : 64 ≤ q := by
    have : (200 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast (by linarith : (64 : ℝ) ≤ (q : ℝ))
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hqp : q ≤ p := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_le_pL2 : (n : ℝ) ≤ (p : ℝ) * L ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (sq_nonneg L)]
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  obtain ⟨hQTQ, _, _, _⟩ := orthComplementCols_props hmq hdet
  have hF_m : MeasurableSet F := rankOneBulkSet_measurableSet p u
  -- Apply `rankOne_reg_det` to every `b : Fin n`
  have hreg : ∀ b : Fin n,
      0.99 ≤ euclidNormSq (Qᵀ.mulVec u) ∧
      euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤ 1 / 100 ∧
      (projUnit Q u ⬝ᵥ projUnit Q (Dneg b)) ^ 2 ≤ 2 * rankOneTau p / (p : ℝ) ∧
      |rankOneWraw n Q u cStar (Dneg b)| ≤ thetaStar ∧
      |rankOneBulkEta u Stop cStar Dpos Q Dneg b| ≤ 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L := fun b =>
    rankOne_reg_det hP.hp hm hmq hm_hi hq_lo hn_hi hP.hpar_sm hP.hupar_sm hP.hαc_sm hP.hL_big
      hgram hu hc_lo hc_hi hDpos_sc hStop (hunit b) (hDneg_F b) (hproj_le b) (hupar_le b)
  have huperp_pos : 0 < euclidNormSq (Qᵀ.mulVec u) := lt_of_lt_of_le (by norm_num) (hreg ⟨0, hn1⟩).1
  have hproj_lt1 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1 := fun b =>
    lt_of_le_of_lt (hreg b).2.1 (by norm_num)
  have hw_eq : ∀ b : Fin n, rankOneWraw n Q u cStar (Dneg b) = rankOneW n Q u cStar (Dneg b) := fun b => by
    unfold rankOneW
    have habs := abs_le.mp (hreg b).2.2.2.1
    rw [min_eq_right habs.2, max_eq_right habs.1]
  have hw_le5 : ∀ b : Fin n, |rankOneWraw n Q u cStar (Dneg b)| ≤ 5 := fun b =>
    (hreg b).2.2.2.1.trans (by unfold thetaStar; norm_num)
  obtain ⟨_, hGinvL, hGinvR, _⟩ := gramSqMat_inv_bound hq2 hn1 (hE_op.trans hP.hE_small)
  refine ⟨fun b => ⟨hunit b, hproj_lt1 b⟩, hGinvR, ?_⟩
  -- Upper bounds on `α ≤ L` and `κ ≤ 0.68 p / L`
  have hrc_pos : 0 < recConst := by unfold recConst; norm_num
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq99_pos : (0 : ℝ) < 0.99 * (p : ℝ) - 1 := by linarith
  have huperp_le1 : euclidNormSq (Qᵀ.mulVec u) ≤ 1 := by
    have := euclidNormSq_perp_eq_sub_top hmq hdet u
    rw [mem_unitSphere_iff.mp hu] at this
    linarith [euclidNormSq_nonneg ((topProjMat Dpos).mulVec u)]
  have hα_le : rankOneAlpha n Q u cStar ≤ L := by
    unfold rankOneAlpha
    have hnum : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) ≤ 2 * (recConst * (p : ℝ) * L ^ 2) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hn_hi (by norm_num : (0 : ℝ) ≤ 2)) huperp_le1
        (euclidNormSq_nonneg _) (by positivity)
      linarith only [this]
    have hden : (0.99 * (p : ℝ)) * (0.99 * (p : ℝ)) * (1.5 * L / (p : ℝ)) ≤ (q : ℝ) * ((q : ℝ) + 2) * cStar :=
      mul_le_mul (mul_le_mul hq_lo (by linarith) (by positivity) (by positivity)) hc_lo (by positivity) (by positivity)
    calc 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2) * cStar)
        ≤ 2 * (recConst * (p : ℝ) * L ^ 2) / ((0.99 * (p : ℝ)) * (0.99 * (p : ℝ)) * (1.5 * L / (p : ℝ))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 * recConst / (0.99 ^ 2 * 1.5)) * L := by
          field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by unfold recConst; norm_num) hL_pos.le
      _ = L := one_mul _
  have hκ_le : rankOneKappa n Q u cStar ≤ 0.68 * (p : ℝ) / L := by
    have hαc : rankOneAlpha n Q u cStar * cStar ≤ 1 / 100 := by
      unfold rankOneAlpha
      have h1 : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2) * cStar) * cStar =
          2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2)) := by
        field_simp [ne_of_gt hcStar_pos]
      rw [h1]
      have hnum : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) ≤ 2 * recConst * (p : ℝ) * L ^ 2 := by
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hn_hi (by norm_num : (0 : ℝ) ≤ 2)) huperp_le1
          (euclidNormSq_nonneg _) (by positivity)
        linarith only [h2, show 2 * (recConst * (p : ℝ) * L ^ 2) * 1 = 2 * recConst * (p : ℝ) * L ^ 2 by ring]
      have hden : (0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) + 2) := by
        have hq2' : (0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hq_lo 2; rwa [mul_pow] at this
        nlinarith [show (0 : ℝ) ≤ q by positivity]
      calc _ ≤ 2 * recConst * (p : ℝ) * L ^ 2 / ((0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * recConst * L ^ 2 / (0.99 ^ 2 * (p : ℝ)) := by
            field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]
        _ ≤ 1 / 100 := hP.hαc_sm
    unfold rankOneKappa
    have hα_le' : rankOneAlpha n Q u cStar ≤ (1 / 100 : ℝ) / cStar := (le_div_iff₀ hcStar_pos).mpr hαc
    have h1 : euclidNormSq (Qᵀ.mulVec u) / cStar + rankOneAlpha n Q u cStar ≤ 1.01 / cStar := by
      have hu_d : euclidNormSq (Qᵀ.mulVec u) / cStar ≤ 1 / cStar := div_le_div_of_nonneg_right huperp_le1 hcStar_pos.le
      linarith only [hu_d, hα_le', show 1 / cStar + (1 / 100 : ℝ) / cStar = 1.01 / cStar by ring]
    have h2 : 1.01 / cStar ≤ 1.01 / (1.5 * L / (p : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hc_lo
    have h3 : 1.01 / (1.5 * L / (p : ℝ)) = (1.01 / 1.5 : ℝ) * ((p : ℝ) / L) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]
    have hnn : 0 ≤ (p : ℝ) / L := by positivity
    linarith only [h1, h2, h3, hnn, show 0.68 * (p : ℝ) / L = 0.68 * ((p : ℝ) / L) by ring]
  have hκ_nn : 0 ≤ rankOneKappa n Q u cStar := by
    unfold rankOneKappa rankOneAlpha; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hα_nn : 0 ≤ rankOneAlpha n Q u cStar := by
    unfold rankOneAlpha; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  -- (1) Spike-cancellation bound `opNorm (...) ≤ δ0 / 80`
  have hCancel_op : opNorm (rankOneAlpha n Q u cStar • rankOneMat (projUnit Q u) +
      (((q : ℝ) / ((q : ℝ) - 1)) * (n : ℝ)) • condMeanMat Q (rankOneW n Q u cStar) F) ≤ δ0 / 80 := by
    have hptr := condSphereMeasure_rankOneWraw_trunc_tail hP.hp hm hmq hm_hi hq_lo hn_hi
      hP.hpar_sm hP.hupar_sm hP.hαc_sm hP.hL_big hgram hu hc_lo hc_hi hDpos_sc hpτ_half
    have hcan := rankOne_cancel_opNorm_le hq2 hqp hQTQ u hcStar_pos hF_m hpτ_half (by positivity) hptr
    refine hcan.trans (le_trans ?_ hP.hcancel_small)
    have hr_le2 : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine add_le_add ?_ ?_
    · refine add_le_add (add_le_add ?_ ?_) ?_
      · exact div_le_div₀ hL_pos.le hα_le (by linarith) (by linarith)
      · exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL2 (by norm_num))
          hα_le hα_nn (by positivity)) (by positivity) (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      · exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL2 (by norm_num))
          hκ_le hκ_nn (by positivity)) (by positivity)
          (mul_le_mul (mul_le_mul hq_lo (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity) (by positivity))
    · refine mul_le_mul (mul_le_mul hr_le2 hn_le_pL2 (Nat.cast_nonneg n) (by norm_num)) (add_le_add ?_ ?_) (by positivity) (by positivity)
      · exact mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hκ_le (by norm_num))
          (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2)) (Real.sqrt_le_sqrt hpτ_le) (Real.sqrt_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hκ_le (by norm_num))
          (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2)) (Real.sqrt_nonneg _)
  -- (2) Scalar shift `|s| ≤ δ0 / 80` and `|fbar| ≤ fbarMax`
  set ηmax : ℝ := 4 * (p : ℝ) ^ (-(rankOneGamma / 4)) * Real.sqrt L
  set fbarMax : ℝ := ηmax + 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L + (p : ℝ) ^ (-(rankOneGamma / 4))
  have hη_nn : 0 ≤ ηmax := by dsimp only [ηmax]; positivity
  have hfbarMax_nn : 0 ≤ fbarMax := by dsimp only [fbarMax]; positivity
  have hwraw_mean_c : |∫ d, rankOneWraw n Q u cStar d ∂(condSphereMeasure p F)| ≤
      4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L := by
    obtain ⟨hw_int, hw_mean0, hw2_int, hw2_le, _, _, _, _⟩ :=
      rankOneWraw_unif_moments hq2 hqp hQTQ u hcStar_pos (projUnit_mem_unitSphere hq0 Q u)
    have hsh := abs_integral_cond_sub_unif_le hF_m hpτ_half hw_int
    rw [hw_mean0, sub_zero, abs_zero, mul_zero, zero_add] at hsh
    obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hF_m.compl
    have hw_m : Measurable (rankOneWraw n Q u cStar) := by
      have hmp := sphereMeasure_proj_unitNormalize_mp (by omega) hqp hQTQ
      exact measurable_const.mul ((((continuous_const.dotProduct continuous_id).measurable.comp hmp.measurable).pow_const 2).sub measurable_const)
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt_gen (μ := sphereMeasure p)
      (f := fun d => |rankOneWraw n Q u cStar d|) (g := fun d => (Fᶜ).indicator (fun _ => (1 : ℝ)) d)
      (by convert hw2_int using 1; funext d; exact sq_abs _) hind_int
      (integrable_mul_of_sq (continuous_abs.measurable.comp hw_m).aestronglyMeasurable
        ((measurable_const (a := (1 : ℝ))).indicator hF_m.compl).aestronglyMeasurable
        (by convert hw2_int using 1; funext d; exact sq_abs _) hind_int)
    have hnn : 0 ≤ ∫ d, |rankOneWraw n Q u cStar d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) :=
      integral_nonneg fun d => mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [abs_of_nonneg hnn] at hcs
    simp_rw [sq_abs] at hcs
    rw [hind_eq, sphereMeasure_compl_toReal hF_m] at hcs
    have hsq2 : Real.sqrt (∫ d, rankOneWraw n Q u cStar d ^ 2 ∂(sphereMeasure p)) ≤ 2 / L := by
      have h1 : 2 * rankOneKappa n Q u cStar ^ 2 / (q : ℝ) ^ 2 ≤ (2 / L) ^ 2 := by
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        have h2 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_nn hκ_le 2) (by norm_num : (0 : ℝ) ≤ 2))
          (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2)
        have hrew : 2 * (0.68 * (p : ℝ) / L) ^ 2 / (0.99 * (p : ℝ)) ^ 2 = (2 * 0.68 ^ 2 / 0.99 ^ 2 : ℝ) / L ^ 2 := by
          field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]
        rw [hrew] at h2
        exact h2.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L))
      calc _ ≤ Real.sqrt ((2 / L) ^ 2) := Real.sqrt_le_sqrt (hw2_le.trans h1)
        _ = 2 / L := Real.sqrt_sq (by positivity)
    calc |∫ d, rankOneWraw n Q u cStar d ∂(condSphereMeasure p F)|
        ≤ 2 * ((2 / L) * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma))) :=
          hsh.trans (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hsq2 (Real.sqrt_le_sqrt hpτ_le) (Real.sqrt_nonneg _) (by positivity))) (by norm_num))
      _ = 4 * Real.sqrt (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / L := by ring
  have hfbar_bd : |(n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b| ≤ fbarMax := by
    have hsplit : (n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b =
        ((n : ℝ)⁻¹ * ∑ b : Fin n, rankOneWraw n Q u cStar (Dneg b) -
          ∫ d, rankOneWraw n Q u cStar d ∂(condSphereMeasure p F)) +
        (∫ d, rankOneWraw n Q u cStar d ∂(condSphereMeasure p F)) +
        (n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkEta u Stop cStar Dpos Q Dneg b := by
      have hf_eq : ∀ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b =
          rankOneWraw n Q u cStar (Dneg b) + rankOneBulkEta u Stop cStar Dpos Q Dneg b := fun b =>
        rankOneBulkF_eq_wraw_add_eta hmq hdet u Stop (ne_of_gt hcStar_pos) Dneg b (hunit b) (hproj_lt1 b) huperp_pos
      simp_rw [hf_eq, Finset.sum_add_distrib, mul_add]; ring
    rw [hsplit]
    have hη_avg : |(n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkEta u Stop cStar Dpos Q Dneg b| ≤ ηmax := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * |∑ b : Fin n, rankOneBulkEta u Stop cStar Dpos Q Dneg b|
          ≤ (n : ℝ)⁻¹ * ∑ b : Fin n, |rankOneBulkEta u Stop cStar Dpos Q Dneg b| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _b : Fin n, ηmax := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => (hreg b).2.2.2.2) (by positivity)
        _ = ηmax := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by dsimp only [fbarMax]; linarith only [havg_w, hwraw_mean_c, hη_avg])
  have hs_bd : |-rankOneKappa n Q u cStar / (q : ℝ) +
      (n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b| ≤ δ0 / 80 := by
    have htri := abs_add_le (-rankOneKappa n Q u cStar / (q : ℝ)) ((n : ℝ)⁻¹ * ∑ b : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg b)
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hκ_nn (by positivity))] at htri
    have hkq : rankOneKappa n Q u cStar / (q : ℝ) ≤ (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) :=
      div_le_div₀ (by positivity) hκ_le (by positivity) hq_lo
    have hs1 : (0.68 * (p : ℝ) / L) / (0.99 * (p : ℝ)) + fbarMax ≤ δ0 / 80 := hP.hs_small.1
    rw [neg_div]
    linarith only [htri, hkq, hfbar_bd, hs1]
  -- (3) `opNorm (∑ (η_b - fbar) P_b) ≤ δ0 / 80`
  have hη_op : opNorm (∑ b : Fin n, (rankOneBulkEta u Stop cStar Dpos Q Dneg b -
      (n : ℝ)⁻¹ * ∑ a : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg a) •
      rankOneMat (projUnit Q (Dneg b))) ≤ δ0 / 80 := by
    have h1 := opNorm_weighted_rankOne_le hq0 (fun b => projUnit Q (Dneg b))
      (fun b => rankOneBulkEta u Stop cStar Dpos Q Dneg b -
        (n : ℝ)⁻¹ * ∑ a : Fin n, rankOneBulkF u Stop cStar Dpos Q Dneg a)
      (add_nonneg hη_nn hfbarMax_nn)
      (fun b => (abs_sub _ _).trans (add_le_add (hreg b).2.2.2.2 hfbar_bd))
    refine (h1.trans (mul_le_mul_of_nonneg_left hCov (add_nonneg hη_nn hfbarMax_nn))).trans ?_
    refine (mul_le_mul_of_nonneg_left ?_ (add_nonneg hη_nn hfbarMax_nn)).trans hP.hs_small.2
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le_pL2 (by norm_num)) (by positivity) hq_lo
  -- (4) `opNorm (∑ δ_b P_b) ≤ δ0 / 80` via `rankOne_bulk_slice_det_delta`
  have hδ_op := rankOne_bulk_slice_det_delta hP hmq hq2 hn1 hq_lo hn_le_pL2 hdet hcStar_pos hκ_nn hκ_le
    hpτ_le hunit hproj_lt1 huperp_pos hw_le5 (fun b => (hreg b).2.2.2.2) hfbar_bd hE_op hrow_l2 hCov hEh_le
  -- Conclude BOTH `1/4 ≤ lambdaMin R_bulk` AND `|û_⊥ᵀ R_bulk û_⊥ - 1| ≤ δ0 / 10`!
  have hδ80_32 : δ0 / 80 ≤ 1 / 32 := by linarith [hP.hδ0_le]
  have hδ80_16 : δ0 / 80 ≤ 1 / 16 := by linarith [hP.hδ0_le]
  refine ⟨?_, ?_⟩
  · have hge := rankOneRbulk_quadForm_ge_det hq64 hmq hdet u Stop hcStar_pos F Dneg hunit hproj_lt1
      huperp_pos hw_eq (hs_bd.trans hδ80_32) (hCancel_op.trans hδ80_16) hW_op (hη_op.trans hδ80_32) (hδ_op.trans hδ80_32)
    unfold lambdaMin
    exact le_csInf ⟨_, ⟨Pi.single ⟨0, hq0⟩ 1, piSingle_one_mem_unitSphere ⟨0, hq0⟩, rfl⟩⟩ (by rintro r ⟨v, hv, rfl⟩; exact hge v hv)
  · exact rankOneRbulk_uPerp_sub_one_le_det hq64 hmq hdet u Stop hcStar_pos F Dneg hunit hproj_lt1
      huperp_pos hw_eq (by linarith [hP.hδ0_pos] : 0 < δ0 / 10)
      (by linarith only [hs_bd]) (by linarith only [hCancel_op]) (by linarith only [hW_u])
      (by linarith only [hη_op]) (by linarith only [hδ_op])

private lemma rankOne_bulk_slice_B1 {p q n : ℕ}
    (hpR : (256 : ℝ) ≤ p) (hq2 : 2 ≤ q) (hqp : q ≤ p) (hn1 : 1 ≤ n)
    (hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ)) (hL_pos : 0 < Real.log (p : ℝ))
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQTQ : Qᵀ * Q = 1)
    {u : Fin p → ℝ} {cStar : ℝ}
    (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar) (hcStar_pos : 0 < cStar)
    (hκ_c : rankOneKappa n Q u cStar ≤ 1.01 / cStar)
    (hF_m : MeasurableSet (rankOneBulkSet p u))
    (hpτ_half : 1 - (sphereMeasure p (rankOneBulkSet p u)).toReal ≤ 1 / 2)
    (hwraw_m : Measurable (rankOneWraw n Q u cStar))
    (hw_m : Measurable (rankOneW n Q u cStar))
    (hw4_u_int : Integrable (fun d => rankOneWraw n Q u cStar d ^ 4) (sphereMeasure p))
    (hw4_u_le : (∫ d, rankOneWraw n Q u cStar d ^ 4 ∂(sphereMeasure p)) ≤
      60 * rankOneKappa n Q u cStar ^ 4 / (q : ℝ) ^ 4) :
    condAtomsMeasure p n (rankOneBulkSet p u)
      {Dneg | (1 / 2 : ℝ) ≤ opNorm (weightedW Q (rankOneW n Q u cStar) (rankOneBulkSet p u) Dneg)} ≤
      ENNReal.ofReal (2 * Real.exp (-(0.99 * (p : ℝ)) / 4)) := by
  set L := Real.log (p : ℝ)
  set F := rankOneBulkSet p u
  set wraw := rankOneWraw n Q u cStar
  set w := rankOneW n Q u cStar
  set κ := rankOneKappa n Q u cStar
  have hκ_nn : 0 ≤ κ := by dsimp only [κ, rankOneKappa, rankOneAlpha]; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  let zStar : ℝ := (p : ℝ) * cStar
  have hz_lo : 1.5 * L ≤ zStar := by
    dsimp only [zStar]
    have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mp hc_lo
    linarith
  have hz_pos : 0 < zStar := by positivity
  have hwθ : ∀ d ∈ F, |w d| ≤ thetaStar := fun d _ => by
    dsimp only [w, rankOneW]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by unfold thetaStar; norm_num) (min_le_left _ _)⟩
  have hwg : ∀ d ∈ F, |w d| ≤ |wraw d| := fun d _ => by
    dsimp only [w, rankOneW]
    have hθ : (0 : ℝ) ≤ thetaStar := by unfold thetaStar; norm_num
    rcases le_total (wraw d) (-thetaStar) with h1 | h1
    · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_neg, abs_of_nonneg hθ, abs_of_nonpos (by linarith)]; linarith
    · rcases le_total (wraw d) thetaStar with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hθ, abs_of_nonneg (by linarith)]; linarith
  have habs4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hg4 : (∫ d, |wraw d| ^ 4 ∂(sphereMeasure p)) ≤ 100 / zStar ^ 4 := by
    have heq : (fun d => |wraw d| ^ 4) = fun d => wraw d ^ 4 := funext fun d => habs4 (wraw d)
    rw [heq]
    refine hw4_u_le.trans ?_
    have hkq : κ / (q : ℝ) ≤ 1.03 / zStar := by
      have h1 : κ / (q : ℝ) ≤ (1.01 / cStar) / (0.99 * (p : ℝ)) := div_le_div₀ (by positivity) hκ_c (by positivity) hq_lo
      have hrew : (1.01 / cStar) / (0.99 * (p : ℝ)) = (1.01 / 0.99 : ℝ) / zStar := by
        dsimp only [zStar]; field_simp [ne_of_gt hcStar_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
      rw [hrew] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by norm_num) hz_pos.le)
    calc 60 * κ ^ 4 / (q : ℝ) ^ 4 = 60 * (κ / (q : ℝ)) ^ 4 := by rw [div_pow]; ring
      _ ≤ 60 * (1.03 / zStar) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkq 4) (by norm_num)
      _ = (60 * 1.03 ^ 4) / zStar ^ 4 := by rw [div_pow]; ring
      _ ≤ 100 / zStar ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hnq : (n : ℝ) ≤ thetaStar ^ 2 / Real.sqrt 100 * (q : ℝ) * zStar ^ 2 := by
    have hs100 : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs100]
    have hz2 : 2.25 * L ^ 2 ≤ zStar ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hz_lo 2
      linarith only [this, show (1.5 * L) ^ 2 = 2.25 * L ^ 2 by ring]
    have h1 : recConst * (p : ℝ) * L ^ 2 ≤ thetaStar ^ 2 / 10 * (0.99 * (p : ℝ)) * (2.25 * L ^ 2) := by
      unfold recConst thetaStar
      have hpL2_nn : 0 ≤ (p : ℝ) * L ^ 2 := by positivity
      nlinarith only [hpL2_nn]
    have h2 : thetaStar ^ 2 / 10 * (0.99 * (p : ℝ)) * (2.25 * L ^ 2) ≤
        thetaStar ^ 2 / 10 * (q : ℝ) * zStar ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq_lo (by positivity)) hz2 (by positivity) (by positivity)
    exact hn_hi.trans (h1.trans h2)
  refine (weighted_matrix_concentration hq2 hqp hn1 (by norm_num : (0 : ℝ) < 100) hz_pos
    hQTQ hF_m hpτ_half hw_m hwθ (continuous_abs.measurable.comp hwraw_m) (fun _ => abs_nonneg _) hwg
    (by convert hw4_u_int using 1; funext d; exact habs4 (wraw d))
    hg4 hnq).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private lemma rankOne_bulk_slice_B10 {p q n : ℕ} {δ0 : ℝ}
    (hpR : (256 : ℝ) ≤ p) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hn1 : 1 ≤ n)
    (hδ0_pos : 0 < δ0) (hL_pos : 0 < Real.log (p : ℝ))
    (hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ)) (hn_le_pL2 : (n : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQTQ : Qᵀ * Q = 1)
    {u : Fin p → ℝ} {cStar : ℝ}
    (hκ_nn : 0 ≤ rankOneKappa n Q u cStar) (hκ_le : rankOneKappa n Q u cStar ≤ 0.68 * (p : ℝ) / Real.log (p : ℝ))
    (hF_m : MeasurableSet (rankOneBulkSet p u))
    (hpτ_half : 1 - (sphereMeasure p (rankOneBulkSet p u)).toReal ≤ 1 / 2)
    (hproj_m : Measurable (projUnit Q))
    (hwraw_m : Measurable (rankOneWraw n Q u cStar))
    (hw_m : Measurable (rankOneW n Q u cStar))
    (hw4_u_int : Integrable (fun d => rankOneWraw n Q u cStar d ^ 4) (sphereMeasure p))
    (hw4_u_le : (∫ d, rankOneWraw n Q u cStar d ^ 4 ∂(sphereMeasure p)) ≤
      60 * rankOneKappa n Q u cStar ^ 4 / (q : ℝ) ^ 4) :
    condAtomsMeasure p n (rankOneBulkSet p u)
      {Dneg | δ0 / 80 < |projUnit Q u ⬝ᵥ (weightedW Q (rankOneW n Q u cStar) (rankOneBulkSet p u) Dneg).mulVec (projUnit Q u)|} ≤
      ENNReal.ofReal (20000000 / (δ0 ^ 2 * (p : ℝ))) := by
  have hq0 : 0 < q := by omega
  set L := Real.log (p : ℝ)
  set F := rankOneBulkSet p u
  set wraw := rankOneWraw n Q u cStar
  set w := rankOneW n Q u cStar
  set κ := rankOneKappa n Q u cStar
  have : IsProbabilityMeasure (condSphereMeasure p F) := condSphereMeasure_isProbabilityMeasure hpτ_half
  let Z : (Fin p → ℝ) → ℝ := fun d => w d * (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2
  have hZ_m : Measurable Z :=
    hw_m.mul (((continuous_const.dotProduct continuous_id).measurable.comp hproj_m).pow_const 2)
  have hZ2_u_int : Integrable (fun d => Z d ^ 2) (sphereMeasure p) := by
    refine (integrable_const (thetaStar ^ 2)).mono' (hZ_m.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hw_b : |w d| ≤ thetaStar := by
      dsimp only [w, rankOneW]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by unfold thetaStar; norm_num) (min_le_left _ _)⟩
    have hv_b : (projUnit Q u ⬝ᵥ projUnit Q d) ^ 2 ≤ 1 := by
      have hcs := abs_dotProduct_le_euclidNorm_mul (projUnit Q u) (projUnit Q d)
      rw [projUnit_mem_unitSphere hq0 Q u, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
      rw [← sq_abs]; nlinarith [abs_nonneg (projUnit Q u ⬝ᵥ projUnit Q d)]
    have habsZ : |Z d| ≤ thetaStar := by
      dsimp only [Z]; rw [abs_mul, abs_of_nonneg (sq_nonneg (projUnit Q u ⬝ᵥ projUnit Q d))]
      exact (mul_le_mul hw_b hv_b (sq_nonneg _) (by unfold thetaStar; norm_num)).trans_eq (mul_one _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habsZ 2
  have hZ2_c_int : Integrable (fun d => Z d ^ 2) (condSphereMeasure p F) :=
    integrable_condSphereMeasure_of_integrable hpτ_half hZ2_u_int
  have hZ2_c_le : (∫ d, Z d ^ 2 ∂(condSphereMeasure p F)) ≤ 180 * κ ^ 2 / (q : ℝ) ^ 4 := by
    obtain ⟨⟨hy8_int, hy8_le⟩, _⟩ := projUnit_moments hq1 hqp hQTQ (projUnit_mem_unitSphere hq0 Q u)
    have hZ_le_raw : ∀ d, Z d ^ 2 ≤ |wraw d ^ 2 * ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2| := fun d => by
      rw [abs_of_nonneg (by positivity)]
      dsimp only [Z]; rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (w d), ← sq_abs (wraw d)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp only [w, rankOneW]
      have hθ : (0 : ℝ) ≤ thetaStar := by unfold thetaStar; norm_num
      rcases le_total (wraw d) (-thetaStar) with h1 | h1
      · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_neg, abs_of_nonneg hθ, abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (wraw d) thetaStar with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
        · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hθ, abs_of_nonneg (by linarith)]; linarith
    have hraw_int : Integrable (fun d => |wraw d ^ 2 * ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2|) (sphereMeasure p) :=
      (integrable_mul_of_sq (hwraw_m.pow_const 2).aestronglyMeasurable
        ((((continuous_const.dotProduct continuous_id).measurable.comp hproj_m).pow_const 2).pow_const 2).aestronglyMeasurable
        (by convert hw4_u_int using 1; funext d; ring)
        (by convert hy8_int using 1; funext d; simp only [Function.comp_apply, id_eq]; ring)).abs
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt_gen (μ := sphereMeasure p)
      (f := fun d => wraw d ^ 2) (g := fun d => ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2)
      (by convert hw4_u_int using 1; funext d; ring)
      (by convert hy8_int using 1; funext d; ring)
      (integrable_mul_of_sq (hwraw_m.pow_const 2).aestronglyMeasurable
        ((((continuous_const.dotProduct continuous_id).measurable.comp hproj_m).pow_const 2).pow_const 2).aestronglyMeasurable
        (by convert hw4_u_int using 1; funext d; ring)
        (by convert hy8_int using 1; funext d; ring))
    have hnn : 0 ≤ ∫ d, wraw d ^ 2 * ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2 ∂(sphereMeasure p) :=
      integral_nonneg fun d => by positivity
    have hA : Real.sqrt (∫ d, (wraw d ^ 2) ^ 2 ∂(sphereMeasure p)) ≤ 8 * κ ^ 2 / (q : ℝ) ^ 2 := by
      have heq : (fun d => (wraw d ^ 2) ^ 2) = fun d => wraw d ^ 4 := by funext d; ring
      rw [heq]
      have h1 : 60 * κ ^ 4 / (q : ℝ) ^ 4 ≤ (8 * κ ^ 2 / (q : ℝ) ^ 2) ^ 2 := by
        rw [div_pow, mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num,
          show (κ ^ 2) ^ 2 = κ ^ 4 by ring, show ((q : ℝ) ^ 2) ^ 2 = (q : ℝ) ^ 4 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hκ_nn 4]) (by positivity)
      calc _ ≤ Real.sqrt ((8 * κ ^ 2 / (q : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt (hw4_u_le.trans h1)
        _ = 8 * κ ^ 2 / (q : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
    have hB : Real.sqrt (∫ d, (((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2) ^ 2 ∂(sphereMeasure p)) ≤ 11 / (q : ℝ) ^ 2 := by
      have heq : (fun d => (((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2) ^ 2) =
          fun d => ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 4 := by funext d; ring
      rw [heq]
      have h1 : 105 / (q : ℝ) ^ 4 ≤ (11 / (q : ℝ) ^ 2) ^ 2 := by
        rw [div_pow, show (11 : ℝ) ^ 2 = 121 by norm_num, show ((q : ℝ) ^ 2) ^ 2 = (q : ℝ) ^ 4 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc _ ≤ Real.sqrt ((11 / (q : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt (hy8_le.trans h1)
        _ = 11 / (q : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
    calc ∫ d, Z d ^ 2 ∂(condSphereMeasure p F)
        ≤ 2 * ∫ d, Z d ^ 2 ∂(sphereMeasure p) :=
          integral_condSphereMeasure_le_two_mul hF_m hpτ_half (fun _ _ => sq_nonneg _)
            (fun _ _ => le_rfl) (fun _ => sq_nonneg _) hZ2_u_int
      _ ≤ 2 * ∫ d, |wraw d ^ 2 * ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2| ∂(sphereMeasure p) :=
          mul_le_mul_of_nonneg_left (integral_mono hZ2_u_int hraw_int hZ_le_raw) (by norm_num)
      _ = 2 * |∫ d, wraw d ^ 2 * ((projUnit Q u ⬝ᵥ projUnit Q d) ^ 2) ^ 2 ∂(sphereMeasure p)| := by
          congr 1; rw [abs_of_nonneg hnn]
          exact integral_congr_ae (Filter.Eventually.of_forall fun d => abs_of_nonneg (by positivity))
      _ ≤ 2 * ((8 * κ ^ 2 / (q : ℝ) ^ 2) * (11 / (q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity))) (by norm_num)
      _ ≤ 180 * κ ^ 2 / (q : ℝ) ^ 4 := by
          have hnn' : 0 ≤ κ ^ 2 / (q : ℝ) ^ 4 := by positivity
          linarith only [hnn',
            show 2 * (8 * κ ^ 2 / (q : ℝ) ^ 2 * (11 / (q : ℝ) ^ 2)) = 176 * (κ ^ 2 / (q : ℝ) ^ 4) by ring,
            show 180 * κ ^ 2 / (q : ℝ) ^ 4 = 180 * (κ ^ 2 / (q : ℝ) ^ 4) by ring]
  have hquad_W : ∀ Dneg : Fin n → Fin p → ℝ,
      projUnit Q u ⬝ᵥ (weightedW Q w F Dneg).mulVec (projUnit Q u) =
        (n : ℝ) * ((n : ℝ)⁻¹ * (∑ b : Fin n, Z (Dneg b)) - ∫ d, Z d ∂(condSphereMeasure p F)) := fun Dneg => by
    have hcm : projUnit Q u ⬝ᵥ (condMeanMat Q w F).mulVec (projUnit Q u) = ∫ d, Z d ∂(condSphereMeasure p F) := by
      have hw_bd : ∀ d, |w d| ≤ thetaStar := fun d => by
        dsimp only [w, rankOneW]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by unfold thetaStar; norm_num) (min_le_left _ _)⟩
      have hcoord_le1 : ∀ d (r : Fin q), |projUnit Q d r| ≤ 1 := fun d r => by
        have hsq : projUnit Q d r ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans_eq
            (mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d))
        rw [← sq_abs] at hsq; nlinarith [abs_nonneg (projUnit Q d r)]
      have hentry_int_c : ∀ r s : Fin q,
          Integrable (fun d => w d * (projUnit Q d r * projUnit Q d s)) (condSphereMeasure p F) := fun r s =>
        (integrable_const thetaStar).mono'
          (hw_m.mul (((measurable_pi_apply r).comp hproj_m).mul ((measurable_pi_apply s).comp hproj_m))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |projUnit Q d r| * |projUnit Q d s| ≤ 1 :=
              (mul_le_mul (hcoord_le1 d r) (hcoord_le1 d s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            exact (mul_le_mul (hw_bd d) h1 (by positivity) (by unfold thetaStar; norm_num)).trans_eq (mul_one _))
      have h1 : projUnit Q u ⬝ᵥ (condMeanMat Q w F).mulVec (projUnit Q u) =
          ∑ r : Fin q, ∑ s : Fin q, ∫ d, projUnit Q u r * (w d * (projUnit Q d r * projUnit Q d s)) * projUnit Q u s
            ∂(condSphereMeasure p F) := by
        simp only [dotProduct, Matrix.mulVec, condMeanMat, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
      have hinner : ∀ r : Fin q,
          ∑ s : Fin q, ∫ d, projUnit Q u r * (w d * (projUnit Q d r * projUnit Q d s)) * projUnit Q u s ∂(condSphereMeasure p F) =
            ∫ d, ∑ s : Fin q, projUnit Q u r * (w d * (projUnit Q d r * projUnit Q d s)) * projUnit Q u s ∂(condSphereMeasure p F) :=
        fun r => (integral_finset_sum _ fun s _ => ((hentry_int_c r s).const_mul _).mul_const _).symm
      rw [h1]; simp_rw [hinner]
      rw [← integral_finset_sum _ fun r _ => integrable_finset_sum _ fun s _ => ((hentry_int_c r s).const_mul _).mul_const _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
      dsimp only [Z]; simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    unfold weightedW
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      quadForm_weighted_sum_rankOne, hcm]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp only [Z]; field_simp [hn_ne]
  have hsub10 : {Dneg : Fin n → Fin p → ℝ | δ0 / 80 < |projUnit Q u ⬝ᵥ (weightedW Q w F Dneg).mulVec (projUnit Q u)|} ⊆
      {Dneg : Fin n → Fin p → ℝ |
        (δ0 / 80) / (n : ℝ) ≤ |(n : ℝ)⁻¹ * (∑ b : Fin n, Z (Dneg b)) - ∫ d, Z d ∂(condSphereMeasure p F)|} := by
    intro Dneg hD
    have hD' : δ0 / 80 < |projUnit Q u ⬝ᵥ (weightedW Q w F Dneg).mulVec (projUnit Q u)| := hD
    rw [hquad_W, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n)] at hD'
    rw [Set.mem_ofPred_eq, div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    linarith
  refine (measure_mono hsub10).trans ((pi_mean_chebyshev (ν := condSphereMeasure p F) hn1 hZ_m hZ2_c_int
    (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : (∫ d, Z d ^ 2 ∂(condSphereMeasure p F)) / ((n : ℝ) * ((δ0 / 80) / (n : ℝ)) ^ 2) =
      6400 * (n : ℝ) * (∫ d, Z d ^ 2 ∂(condSphereMeasure p F)) / δ0 ^ 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hδ_ne : δ0 ≠ 0 := ne_of_gt hδ0_pos
    field_simp [hn_ne, hδ_ne]; try ring
  rw [h1]
  have hnum : 6400 * (n : ℝ) * (∫ d, Z d ^ 2 ∂(condSphereMeasure p F)) ≤ 20000000 / (p : ℝ) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL2 (by norm_num : (0 : ℝ) ≤ 6400))
      hZ2_c_le (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have hkap : 180 * κ ^ 2 / (q : ℝ) ^ 4 ≤ 180 * (0.68 * (p : ℝ) / L) ^ 2 / (0.99 * (p : ℝ)) ^ 4 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_nn hκ_le 2) (by norm_num : (0 : ℝ) ≤ 180))
        (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 4)
    have h2 := hstep.trans (mul_le_mul_of_nonneg_left hkap (by positivity))
    have hrew : 6400 * ((p : ℝ) * L ^ 2) * (180 * (0.68 * (p : ℝ) / L) ^ 2 / (0.99 * (p : ℝ)) ^ 4) =
        (6400 * 180 * 0.68 ^ 2 / 0.99 ^ 4 : ℝ) / (p : ℝ) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    rw [hrew] at h2
    exact h2.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))
  calc 6400 * (n : ℝ) * (∫ d, Z d ^ 2 ∂(condSphereMeasure p F)) / δ0 ^ 2
      ≤ (20000000 / (p : ℝ)) / δ0 ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg δ0)
    _ = 20000000 / (δ0 ^ 2 * (p : ℝ)) := by rw [div_div, mul_comm]

/-- **Step 5.3 conditional bulk slice bound.** Under `RankOneSliceParams p ε δ0`,
    `m + q = p`, `q ≤ n ≤ 10⁻⁵ p (log p)²` and the top-size, Gram, score and slack bounds
    below, uniformly in unit `u`, the conditional failure probability is at most `ε / 4`.
    On `GoodBulk`, `1/4 ≤ λ_min(R_bulk)` and `|û_⊥ᵀ R_bulk û_⊥ - 1| ≤ δ₀ / 10`. -/
theorem rankOne_bulk_slice_bound {p m q n : ℕ} {ε δ0 : ℝ} (hP : RankOneSliceParams p ε δ0)
    (hm : 1 ≤ m) (hm_hi : (m : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2))
    (hmq : m + q = p) (hqn : q ≤ n)
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2)
    {u : Fin p → ℝ} (hu : u ∈ unitSphere p)
    {Dpos : Fin m → Fin p → ℝ} (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4)
    {Stop : Matrix (Fin p) (Fin p) ℝ} {cStar : ℝ}
    (hc_lo : 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ cStar)
    (hc_hi : cStar ≤ 5 * Real.log (p : ℝ) / (p : ℝ))
    (hDpos_sc : ∀ a : Fin m, (u ⬝ᵥ Dpos a) ^ 2 ≤ cStar)
    (hStop : ∀ d : Fin p → ℝ,
      0 ≤ d ⬝ᵥ Stop.mulVec d ∧
      d ⬝ᵥ Stop.mulVec d ≤ (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec d)) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let F := rankOneBulkSet p u
    ∃ GoodBulk : Set (Fin n → Fin p → ℝ),
      MeasurableSet GoodBulk ∧
      condAtomsMeasure p n F GoodBulkᶜ ≤ ENNReal.ofReal (ε / 4) ∧
      ∀ Dneg ∈ GoodBulk,
        (∀ b : Fin n, Dneg b ∈ unitSphere p ∧ euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1) ∧
        gramSqMat (fun b => projUnit Q (Dneg b)) * (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1 ∧
        (1 / 4 : ℝ) ≤ lambdaMin (rankOneRbulk u Stop cStar Dpos Q Dneg) ∧
        |projUnit Q u ⬝ᵥ (rankOneRbulk u Stop cStar Dpos Q Dneg).mulVec (projUnit Q u) - 1| ≤ δ0 / 10 := by
  intro Q F
  have hp0 : 0 < p := by have := hP.hp; omega
  have hp2 : 2 ≤ p := by have := hP.hp; omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  set L : ℝ := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith [hP.hL_big]
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hq_lo : 0.99 * (p : ℝ) ≤ (q : ℝ) := by
    have hmqR : (m : ℝ) + (q : ℝ) = (p : ℝ) := by exact_mod_cast hmq
    linarith [hm_hi, hP.hM_le_100]
  have hq_lo2 : (p : ℝ) / 2 ≤ (q : ℝ) := by linarith
  have hq64 : 64 ≤ q := by
    have : (64 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hqp : q ≤ p := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
  have hn_le_pL2 : (n : ℝ) ≤ (p : ℝ) * L ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (sq_nonneg L)]
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  obtain ⟨hQTQ, _, _, _⟩ := orthComplementCols_props hmq hdet
  have hF_m : MeasurableSet F := rankOneBulkSet_measurableSet p u
  have hpτ_le : 1 - (sphereMeasure p F).toReal ≤ Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma) := by
    rw [← sphereMeasure_compl_toReal hF_m]
    have hFc : Fᶜ = {d : Fin p → ℝ | rankOneTau p ≤ (p : ℝ) * (u ⬝ᵥ d) ^ 2} := by ext d; simp [F, rankOneBulkSet]
    rw [hFc]
    have ht := spherical_coord_sq_tail hp0 hu (t := rankOneTau p) (by unfold rankOneTau; positivity)
    have hexp : Real.exp (-2 * rankOneTau p / 5) = (p : ℝ) ^ (-rankOneGamma) := by
      rw [show -2 * rankOneTau p / 5 = Real.log (p : ℝ) * (-rankOneGamma) by unfold rankOneTau rankOneGamma; ring,
        Real.rpow_def_of_pos (by linarith)]
    rw [hexp] at ht
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hpτ_half : 1 - (sphereMeasure p F).toReal ≤ 1 / 2 := hpτ_le.trans hP.hpτ_half
  have : IsProbabilityMeasure (condSphereMeasure p F) := condSphereMeasure_isProbabilityMeasure hpτ_half
  have : IsProbabilityMeasure (condAtomsMeasure p n F) := by unfold condAtomsMeasure; infer_instance
  have hproj_m : Measurable (projUnit Q) := (sphereMeasure_proj_unitNormalize_mp hq1 hqp hQTQ).measurable
  set wraw := rankOneWraw n Q u cStar
  set w := rankOneW n Q u cStar
  set κ := rankOneKappa n Q u cStar
  have hwraw_m : Measurable wraw :=
    measurable_const.mul ((((continuous_const.dotProduct continuous_id).measurable.comp hproj_m).pow_const 2).sub measurable_const)
  have hw_m : Measurable w := measurable_const.max (measurable_const.min hwraw_m)
  -- `κ ≤ 0.68 p / L` and `κ / q ≤ 1.03 / (p c_*)`
  have huperp_le1 : euclidNormSq (Qᵀ.mulVec u) ≤ 1 := by
    have := euclidNormSq_perp_eq_sub_top hmq hdet u
    rw [mem_unitSphere_iff.mp hu] at this; linarith [euclidNormSq_nonneg ((topProjMat Dpos).mulVec u)]
  have hκ_nn : 0 ≤ κ := by dsimp only [κ, rankOneKappa, rankOneAlpha]; have := euclidNormSq_nonneg (Qᵀ.mulVec u); positivity
  have hrc_pos : 0 < recConst := by unfold recConst; norm_num
  have hκ_c : κ ≤ 1.01 / cStar := by
    have hαc : rankOneAlpha n Q u cStar * cStar ≤ 1 / 100 := by
      unfold rankOneAlpha
      have h1 : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2) * cStar) * cStar =
          2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) / ((q : ℝ) * ((q : ℝ) + 2)) := by field_simp [ne_of_gt hcStar_pos]
      rw [h1]
      have hnum : 2 * (n : ℝ) * euclidNormSq (Qᵀ.mulVec u) ≤ 2 * recConst * (p : ℝ) * L ^ 2 := by
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hn_hi (by norm_num : (0 : ℝ) ≤ 2)) huperp_le1 (euclidNormSq_nonneg _) (by positivity)
        linarith only [h2, show 2 * (recConst * (p : ℝ) * L ^ 2) * 1 = 2 * recConst * (p : ℝ) * L ^ 2 by ring]
      have hden : (0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) + 2) := by
        have hq2' : (0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hq_lo 2; rwa [mul_pow] at this
        nlinarith [show (0 : ℝ) ≤ q by positivity]
      calc _ ≤ 2 * recConst * (p : ℝ) * L ^ 2 / ((0.99 : ℝ) ^ 2 * (p : ℝ) ^ 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * recConst * L ^ 2 / (0.99 ^ 2 * (p : ℝ)) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
        _ ≤ 1 / 100 := hP.hαc_sm
    dsimp only [κ, rankOneKappa]
    have hα_le' : rankOneAlpha n Q u cStar ≤ (1 / 100 : ℝ) / cStar := (le_div_iff₀ hcStar_pos).mpr hαc
    have hu_d : euclidNormSq (Qᵀ.mulVec u) / cStar ≤ 1 / cStar := div_le_div_of_nonneg_right huperp_le1 hcStar_pos.le
    linarith only [hu_d, hα_le', show 1 / cStar + (1 / 100 : ℝ) / cStar = 1.01 / cStar by ring]
  have hκ_le : κ ≤ 0.68 * (p : ℝ) / L := by
    have h2 : 1.01 / cStar ≤ 1.01 / (1.5 * L / (p : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hc_lo
    have h3 : 1.01 / (1.5 * L / (p : ℝ)) = (1.01 / 1.5 : ℝ) * ((p : ℝ) / L) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
    have hnn : 0 ≤ (p : ℝ) / L := by positivity
    linarith only [hκ_c, h2, h3, hnn, show 0.68 * (p : ℝ) / L = 0.68 * ((p : ℝ) / L) by ring]
  -- Define the 11 measurable bad events
  let B0 : Set (Fin n → Fin p → ℝ) := {Dneg | ¬ ∀ b : Fin n, Dneg b ∈ unitSphere p ∧ Dneg b ∈ F}
  let B1 : Set (Fin n → Fin p → ℝ) := {Dneg | (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F Dneg)}
  let B2 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ b : Fin n, 10 * (m : ℝ) * L / (p : ℝ) < euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))}
  let B3 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ b : Fin n, 10 * L / (p : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec u) <
      ((topProjMat Dpos).mulVec u ⬝ᵥ Dneg b) ^ 2}
  let B4 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | (p : ℝ) ^ (-(rankOneGamma / 4)) ≤
      |(n : ℝ)⁻¹ * (∑ b : Fin n, wraw (Dneg b)) - ∫ d, wraw d ∂(condSphereMeasure p F)|}
  let B5 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE (fun b => projUnit Q (Dneg b)))}
  let B6 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ i j : Fin n, i ≠ j ∧ 10 * L < (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2}
  let B7 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ i : Fin n, 16 * (n : ℝ) / (q : ℝ) ^ 2 < euclidNormSq (errE (fun j => projUnit Q (Dneg j)) i)}
  let B8 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | 32 * (n : ℝ) / (q : ℝ) < opNorm (∑ j : Fin n, rankOneMat (projUnit Q (Dneg j)))}
  let Vgood : Set (Fin q → ℝ) := {v | v ∈ unitSphere q ∧ (v ⬝ᵥ projUnit Q u) ^ 2 ≤ 2 * rankOneTau p / (p : ℝ)}
  let μeh_v : ℝ := 4 * κ / (q : ℝ) ^ 2 * (2 * rankOneTau p / (p : ℝ) + 1 / (q : ℝ)) +
    18 * κ / (q : ℝ) ^ 2 * Real.sqrt (1 - (sphereMeasure p F).toReal)
  let BEh_v : ℝ := (n : ℝ) * (μeh_v + (4 / (q : ℝ)) * (120 * κ ^ 4 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) *
      Real.sqrt (4 * Real.sqrt 5 / (p : ℝ) ^ 3 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
    400 * L * Real.sqrt ((n : ℝ) * L) / (q : ℝ)
  let B9 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | (∀ j : Fin n, projUnit Q (Dneg j) ∈ Vgood ∧ |wraw (Dneg j)| ≤ 5) ∧
      (∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L) ∧
      ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * wraw (Dneg j)|}
  let B10 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | δ0 / 80 < |projUnit Q u ⬝ᵥ (weightedW Q w F Dneg).mulVec (projUnit Q u)|}
  let BadAll : Set (Fin n → Fin p → ℝ) := B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 ∪ B8 ∪ B9 ∪ B10
  -- Measurability of B0..B10
  have hW_mat_m : Measurable (fun Dneg : Fin n → Fin p → ℝ => weightedW Q w F Dneg) := by
    unfold weightedW
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun b _ => (hw_m.comp (measurable_pi_apply b)).mul
      (((measurable_pi_apply r).comp (hproj_m.comp (measurable_pi_apply b))).mul
        ((measurable_pi_apply c).comp (hproj_m.comp (measurable_pi_apply b))))).sub measurable_const
  have hE_entry_m : ∀ i j : Fin n,
      Measurable (fun Dneg : Fin n → Fin p → ℝ => errE (fun b => projUnit Q (Dneg b)) i j) := fun i j => by
    simp only [errE, gramSqMat, Matrix.sub_apply, Matrix.of_apply]
    exact ((Finset.measurable_sum _ fun r _ =>
      ((measurable_pi_apply r).comp (hproj_m.comp (measurable_pi_apply i))).mul
      ((measurable_pi_apply r).comp (hproj_m.comp (measurable_pi_apply j)))).pow_const 2).sub measurable_const
  have hB0_m : MeasurableSet B0 := by
    have heq : B0 = (⋂ b : Fin n, (((fun Dneg : Fin n → Fin p → ℝ => euclidNorm (Dneg b)) ⁻¹' {1}) ∩
        (Function.eval b ⁻¹' F)))ᶜ := by ext D; simp [B0, unitSphere]
    rw [heq]
    exact (MeasurableSet.iInter fun b => (((euclidNorm_continuous p).measurable.comp (measurable_pi_apply b))
      (measurableSet_singleton 1)).inter (measurable_pi_apply b hF_m)).compl
  have hB1_m : MeasurableSet B1 := measurableSet_le measurable_const ((opNorm_continuous q).measurable.comp hW_mat_m)
  have hB2_m : MeasurableSet B2 := by
    have heq : B2 = ⋃ b : Fin n, {Dneg | 10 * (m : ℝ) * L / (p : ℝ) < euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))} := by ext D; simp [B2]
    rw [heq]
    exact MeasurableSet.iUnion fun b => measurableSet_lt measurable_const
      (((euclidNormSq_continuous p).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp (measurable_pi_apply b))
  have hB3_m : MeasurableSet B3 := by
    have heq : B3 = ⋃ b : Fin n, {Dneg | 10 * L / (p : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec u) <
        ((topProjMat Dpos).mulVec u ⬝ᵥ Dneg b) ^ 2} := by ext D; simp [B3]
    rw [heq]
    exact MeasurableSet.iUnion fun b => measurableSet_lt measurable_const
      (((continuous_const.dotProduct continuous_id).pow 2).measurable.comp (measurable_pi_apply b))
  have hB4_m : MeasurableSet B4 := measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((measurable_const.mul (Finset.measurable_sum _ fun b _ => hwraw_m.comp (measurable_pi_apply b))).sub measurable_const))
  have hB5_m : MeasurableSet B5 :=
    measurableSet_lt measurable_const ((opNorm_continuous n).measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hE_entry_m i j))
  have hB6_m : MeasurableSet B6 := by
    have heq : B6 = ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j),
        {Dneg | 10 * L < (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2} := by ext D; simp [B6]
    rw [heq]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_const.mul
        ((Finset.measurable_sum _ fun r _ =>
          ((measurable_pi_apply r).comp (hproj_m.comp (measurable_pi_apply i))).mul
          ((measurable_pi_apply r).comp (hproj_m.comp (measurable_pi_apply j)))).pow_const 2))
  have hB7_m : MeasurableSet B7 := by
    have heq : B7 = ⋃ i : Fin n, {Dneg | 16 * (n : ℝ) / (q : ℝ) ^ 2 < euclidNormSq (errE (fun j => projUnit Q (Dneg j)) i)} := by ext D; simp [B7]
    rw [heq]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ => (hE_entry_m i j).pow_const 2)
  have hB8_m : MeasurableSet B8 := by
    have hmat : Measurable (fun Dneg : Fin n → Fin p → ℝ => ∑ j : Fin n, rankOneMat (projUnit Q (Dneg j))) :=
      measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => by
        simp only [Matrix.sum_apply, rankOneMat, Matrix.of_apply]
        exact Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply r).comp (hproj_m.comp (measurable_pi_apply j))).mul
            ((measurable_pi_apply c).comp (hproj_m.comp (measurable_pi_apply j)))
    exact measurableSet_lt measurable_const ((opNorm_continuous q).measurable.comp hmat)
  have hB9_m : MeasurableSet B9 := by
    have hV_m : MeasurableSet Vgood :=
      (((euclidNorm_continuous q).measurable (measurableSet_singleton 1)).inter
        (measurableSet_le ((continuous_id.dotProduct continuous_const).pow 2).measurable measurable_const))
    have ha : MeasurableSet {Dneg : Fin n → Fin p → ℝ | ∀ j : Fin n, projUnit Q (Dneg j) ∈ Vgood ∧ |wraw (Dneg j)| ≤ 5} := by
      have heq : {Dneg : Fin n → Fin p → ℝ | ∀ j : Fin n, projUnit Q (Dneg j) ∈ Vgood ∧ |wraw (Dneg j)| ≤ 5} =
          ⋂ j : Fin n, (((fun Dneg : Fin n → Fin p → ℝ => projUnit Q (Dneg j)) ⁻¹' Vgood) ∩
            {Dneg | |wraw (Dneg j)| ≤ 5}) := by ext D; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => ((hproj_m.comp (measurable_pi_apply j)) hV_m).inter
        (measurableSet_le (continuous_abs.measurable.comp (hwraw_m.comp (measurable_pi_apply j))) measurable_const)
    have hb : MeasurableSet {Dneg : Fin n → Fin p → ℝ |
        ∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L} := by
      have heq : {Dneg : Fin n → Fin p → ℝ |
          ∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L} = B6ᶜ := by ext D; simp [B6]
      rw [heq]; exact hB6_m.compl
    have hc : MeasurableSet {Dneg : Fin n → Fin p → ℝ |
        ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * wraw (Dneg j)|} := by
      have heq : {Dneg : Fin n → Fin p → ℝ |
          ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * wraw (Dneg j)|} =
          ⋃ i : Fin n, {Dneg | BEh_v < |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * wraw (Dneg j)|} := by ext D; simp
      rw [heq]
      exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
          (hE_entry_m i j).mul (hwraw_m.comp (measurable_pi_apply j))))
    have heq : B9 = {Dneg | ∀ j, projUnit Q (Dneg j) ∈ Vgood ∧ |wraw (Dneg j)| ≤ 5} ∩
        {Dneg | ∀ i j, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L} ∩
        {Dneg | ∃ i, BEh_v < |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * wraw (Dneg j)|} := by
      ext D; simp only [B9, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact (ha.inter hb).inter hc
  have hB10_m : MeasurableSet B10 := by
    have hq_m : Measurable (fun Dneg : Fin n → Fin p → ℝ =>
        projUnit Q u ⬝ᵥ (weightedW Q w F Dneg).mulVec (projUnit Q u)) :=
      ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).measurable).comp hW_mat_m
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hq_m)
  have hBadAll_m : MeasurableSet BadAll :=
    (((((((((hB0_m.union hB1_m).union hB2_m).union hB3_m).union hB4_m).union hB5_m).union hB6_m).union hB7_m).union hB8_m).union hB9_m).union hB10_m
  refine ⟨BadAllᶜ, hBadAll_m.compl, ?_, ?_⟩
  · -- Part 1: Measure bound on `BadAll`
    rw [compl_compl]
    obtain ⟨_, _, hw2_u_int, hw2_u_le, hw4_u_int, hw4_u_le, _, _⟩ :=
      rankOneWraw_unif_moments (n := n) hq2 hqp hQTQ u hcStar_pos (projUnit_mem_unitSphere hq0 Q u)
    have hμ0 : condAtomsMeasure p n F B0 = 0 := by
      have hsub : B0 ⊆ ⋃ b : Fin n, ({Dneg | Dneg b ∉ unitSphere p} ∪ {Dneg | Dneg b ∉ F}) := by
        intro D hD; by_contra hnot; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hnot
        exact hD hnot
      have h1 : ∀ b : Fin n, condAtomsMeasure p n F ({Dneg | Dneg b ∉ unitSphere p} ∪ {Dneg | Dneg b ∉ F}) = 0 := fun b => by
        have hev := measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) b
        have hs1 : condAtomsMeasure p n F {Dneg | Dneg b ∉ unitSphere p} = 0 := by
          have hm1 : MeasurableSet (unitSphere p)ᶜ := ((euclidNorm_continuous p).measurable (measurableSet_singleton 1)).compl
          change condAtomsMeasure p n F (Function.eval b ⁻¹' (unitSphere p)ᶜ) = 0
          unfold condAtomsMeasure; rw [hev.measure_preimage hm1.nullMeasurableSet]
          have h2 := condSphereMeasure_le_two_mul hF_m hpτ_half (unitSphere p)ᶜ
          have h0 : sphereMeasure p (unitSphere p)ᶜ = 0 := ae_iff.mp (sphereMeasure_ae_mem_unitSphere hp0)
          rw [h0, mul_zero] at h2; exact le_antisymm h2 bot_le
        have hs2 : condAtomsMeasure p n F {Dneg | Dneg b ∉ F} = 0 := by
          change condAtomsMeasure p n F (Function.eval b ⁻¹' Fᶜ) = 0
          unfold condAtomsMeasure; rw [hev.measure_preimage hF_m.compl.nullMeasurableSet]
          unfold condSphereMeasure ProbabilityTheory.cond; simp [Measure.restrict_apply hF_m.compl]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hs1, hs2, add_zero])) bot_le
      exact le_antisymm ((measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans (by simp [h1]))) bot_le
    -- B1: Lemma 3.4 with `M4 = 100`, `c = p * cStar ≥ 1.5 L`
    have hμ1 : condAtomsMeasure p n F B1 ≤ ENNReal.ofReal (2 * Real.exp (-(0.99 * (p : ℝ)) / 4)) :=
      rankOne_bulk_slice_B1 hpR hq2 hqp hn1 hq_lo hL_pos hn_hi hQTQ hc_lo hcStar_pos hκ_c
        hF_m hpτ_half hwraw_m hw_m hw4_u_int hw4_u_le
    -- B2, B3
    have hμ2 : condAtomsMeasure p n F B2 ≤
        ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4) :=
      (condAtomsMeasure_topProj_tail hp2 hm (by omega) hdet hF_m hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL2 (by positivity)) hm_hi (Nat.cast_nonneg m) (by positivity)) (by positivity)))
    have hμ3 : condAtomsMeasure p n F B3 ≤ ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) / (p : ℝ) ^ 4) :=
      (condAtomsMeasure_uPar_tail hp2 hF_m hpτ_half _).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le_pL2 (by positivity)) (by positivity)))
    -- B4: Chebyshev on `wraw`
    have hw2_c_int : Integrable (fun d => wraw d ^ 2) (condSphereMeasure p F) :=
      integrable_condSphereMeasure_of_integrable hpτ_half hw2_u_int
    have hw2_c_le : (∫ d, wraw d ^ 2 ∂(condSphereMeasure p F)) ≤ 4 / L ^ 2 := by
      calc ∫ d, wraw d ^ 2 ∂(condSphereMeasure p F)
          ≤ 2 * ∫ d, wraw d ^ 2 ∂(sphereMeasure p) :=
            integral_condSphereMeasure_le_two_mul hF_m hpτ_half (fun _ _ => sq_nonneg _)
              (fun _ _ => le_rfl) (fun _ => sq_nonneg _) hw2_u_int
        _ ≤ 2 * (2 * κ ^ 2 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hw2_u_le (by norm_num)
        _ ≤ 4 * (0.68 * (p : ℝ) / L) ^ 2 / (0.99 * (p : ℝ)) ^ 2 := by
            have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_nn hκ_le 2) (by norm_num : (0 : ℝ) ≤ 4))
              (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2)
            linarith only [h1, show 2 * (2 * κ ^ 2 / (q : ℝ) ^ 2) = 4 * κ ^ 2 / (q : ℝ) ^ 2 by ring]
        _ = (4 * 0.68 ^ 2 / 0.99 ^ 2 : ℝ) / L ^ 2 := by field_simp [ne_of_gt hL_pos, ne_of_gt (by linarith : (0 : ℝ) < p)]; try ring
        _ ≤ 4 / L ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
    have hμ4 : condAtomsMeasure p n F B4 ≤
        ENNReal.ofReal ((4 / L ^ 2) / ((0.99 * (p : ℝ)) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2)) := by
      refine (pi_mean_chebyshev (ν := condSphereMeasure p F) hn1 hwraw_m hw2_c_int
        (Real.rpow_pos_of_pos (by linarith) _)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div₀ (by positivity) hw2_c_le (by positivity) (mul_le_mul_of_nonneg_right (hq_lo.trans hnR) (sq_nonneg _))
    -- B5, B6, B7, B8
    have hμ5 : condAtomsMeasure p n F B5 ≤
        ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ)) :=
      gramSq_errE_opNorm_tail (by have := hP.hp; omega) hq_lo2 hqp hqn hn_le_pL2 hP.hbig_E hQTQ hF_m hpτ_half
    have hμ6 : condAtomsMeasure p n F B6 ≤ ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4) :=
      (gramSq_pairwise_tail hp2 hq1 hqp hQTQ hF_m hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_pL2 2) (by positivity)) (by positivity)))
    have hμ7 : condAtomsMeasure p n F B7 ≤
        ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4 +
          ((p : ℝ) * L ^ 2) * Real.exp (-min (0.99 * (p : ℝ) / 4) (3 * (0.99 * (p : ℝ)) / (50 * L ^ 2)))) := by
      refine (gramSq_row_l2_tail (by have := hP.hp; omega) hq2 hqp hn2 hQTQ hF_m hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_pL2 2) (by positivity)) (by positivity)
      · exact mul_le_mul hn_le_pL2 (Real.exp_le_exp.mpr (neg_le_neg (min_le_min
          (div_le_div_of_nonneg_right (hq_lo.trans hnR) (by norm_num))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hq_lo.trans hnR) (by norm_num)) (by positivity)))))
          (Real.exp_nonneg _) (by positivity)
    have hμ8 : condAtomsMeasure p n F B8 ≤ ENNReal.ofReal (Real.exp (-0.7 * (0.99 * (p : ℝ)))) :=
      (gramSq_sample_cov_tail hq1 hqp hqn hQTQ hF_m hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
    -- B9: Lemma 3.5 with `Vgood`
    have hμ9 : condAtomsMeasure p n F B9 ≤
        ENNReal.ofReal (2 * ((p : ℝ) * L ^ 2) * Real.exp (-min (16 * L) (2 * Real.sqrt ((0.99 * (p : ℝ)) * L)))) := by
      have hw4_c_int : Integrable (fun d => wraw d ^ 4) (condSphereMeasure p F) :=
        integrable_condSphereMeasure_of_integrable hpτ_half hw4_u_int
      have hw4_c_le : (∫ d, wraw d ^ 4 ∂(condSphereMeasure p F)) ≤ 120 * κ ^ 4 / (q : ℝ) ^ 4 := by
        calc _ ≤ 2 * ∫ d, wraw d ^ 4 ∂(sphereMeasure p) :=
              integral_condSphereMeasure_le_two_mul hF_m hpτ_half (fun _ _ => by positivity) (fun _ _ => le_rfl) (fun _ => by positivity) hw4_u_int
          _ ≤ 2 * (60 * κ ^ 4 / (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hw4_u_le (by norm_num)
          _ = 120 * κ ^ 4 / (q : ℝ) ^ 4 := by ring
      have h5_tail : condSphereMeasure p F {d | 5 < |wraw d|} ≤ ENNReal.ofReal (4 * Real.sqrt 5 / (p : ℝ) ^ 3) :=
        (measure_mono (fun d (hd : 5 < |wraw d|) => lt_trans (by unfold thetaStar; norm_num : thetaStar < 5) hd)).trans
          (condSphereMeasure_rankOneWraw_trunc_tail hP.hp hm hmq hm_hi hq_lo hn_hi hP.hpar_sm hP.hupar_sm
            hP.hαc_sm hP.hL_big hgram hu hc_lo hc_hi hDpos_sc hpτ_half)
      have hmean_v : ∀ v ∈ Vgood,
          |∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * wraw d ∂(condSphereMeasure p F)| ≤ μeh_v :=
        fun v ⟨hv_u, hv_b⟩ => rankOne_eh_mean_le hq2 hqp hQTQ u hcStar_pos hF_m hpτ_half hv_u hv_b
      have hτ_nn : 0 ≤ rankOneTau p := by unfold rankOneTau; positivity
      have hμeh_nn : 0 ≤ μeh_v := by dsimp only [μeh_v]; positivity
      refine (condAtomsMeasure_E_mul_h_tail (by have := hP.hp; omega) hq2 hqp hn2 hQTQ hF_m hpτ_half
        hwraw_m (by positivity) (by positivity) hμeh_nn hw4_c_int hw4_c_le h5_tail
        Vgood hmean_v).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL2 (by norm_num))
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_min le_rfl (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hq_lo.trans hnR) hL_pos.le)) (by norm_num)))))
        (Real.exp_nonneg _) (by positivity)
    -- B10: Fixed-direction Chebyshev for `|û_⊥ᵀ (weightedW Q w F Dneg) û_⊥|` (for C12!)
    have hμ10 : condAtomsMeasure p n F B10 ≤ ENNReal.ofReal (20000000 / (δ0 ^ 2 * (p : ℝ))) :=
      rankOne_bulk_slice_B10 hpR hq1 hqp hn1 hP.hδ0_pos hL_pos hq_lo hn_le_pL2 hQTQ hκ_nn hκ_le
        hF_m hpτ_half hproj_m hwraw_m hw_m hw4_u_int hw4_u_le
    -- Sum all 11 bounds!
    set t1 : ℝ := 2 * Real.exp (-(0.99 * (p : ℝ)) / 4)
    set t2 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4
    set t3 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) / (p : ℝ) ^ 4
    set t4 : ℝ := (4 / L ^ 2) / ((0.99 * (p : ℝ)) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2)
    set t5 : ℝ := ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ)
    set t6 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4
    set t7 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4 +
      ((p : ℝ) * L ^ 2) * Real.exp (-min (0.99 * (p : ℝ) / 4) (3 * (0.99 * (p : ℝ)) / (50 * L ^ 2)))
    set t8 : ℝ := Real.exp (-0.7 * (0.99 * (p : ℝ)))
    set t9 : ℝ := 2 * ((p : ℝ) * L ^ 2) * Real.exp (-min (16 * L) (2 * Real.sqrt ((0.99 * (p : ℝ)) * L)))
    set t10 : ℝ := 20000000 / (δ0 ^ 2 * (p : ℝ))
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; positivity
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; positivity
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; positivity
    have ht4 : 0 ≤ t4 := by dsimp only [t4]; positivity
    have ht5 : 0 ≤ t5 := by dsimp only [t5]; positivity
    have ht6 : 0 ≤ t6 := by dsimp only [t6]; positivity
    have ht7 : 0 ≤ t7 := by dsimp only [t7]; positivity
    have ht8 : 0 ≤ t8 := by dsimp only [t8]; positivity
    have ht9 : 0 ≤ t9 := by dsimp only [t9]; positivity
    have ht10 : 0 ≤ t10 := by dsimp only [t10]; positivity
    have hsum_le : condAtomsMeasure p n F BadAll ≤
        condAtomsMeasure p n F B0 + condAtomsMeasure p n F B1 + condAtomsMeasure p n F B2 +
        condAtomsMeasure p n F B3 + condAtomsMeasure p n F B4 + condAtomsMeasure p n F B5 +
        condAtomsMeasure p n F B6 + condAtomsMeasure p n F B7 + condAtomsMeasure p n F B8 +
        condAtomsMeasure p n F B9 + condAtomsMeasure p n F B10 := by
      dsimp only [BadAll]
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measure_union_le _ _
    have hcomb : condAtomsMeasure p n F BadAll ≤ ENNReal.ofReal (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10) := by
      refine hsum_le.trans ?_
      rw [hμ0, zero_add]
      have hle : condAtomsMeasure p n F B1 + condAtomsMeasure p n F B2 + condAtomsMeasure p n F B3 +
          condAtomsMeasure p n F B4 + condAtomsMeasure p n F B5 + condAtomsMeasure p n F B6 +
          condAtomsMeasure p n F B7 + condAtomsMeasure p n F B8 + condAtomsMeasure p n F B9 +
          condAtomsMeasure p n F B10 ≤
          ENNReal.ofReal t1 + ENNReal.ofReal t2 + ENNReal.ofReal t3 + ENNReal.ofReal t4 +
          ENNReal.ofReal t5 + ENNReal.ofReal t6 + ENNReal.ofReal t7 + ENNReal.ofReal t8 +
          ENNReal.ofReal t9 + ENNReal.ofReal t10 :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add (add_le_add (add_le_add hμ1 hμ2) hμ3) hμ4) hμ5) hμ6) hμ7) hμ8) hμ9) hμ10
      refine hle.trans_eq ?_
      have h12 := add_nonneg ht1 ht2; have h13 := add_nonneg h12 ht3; have h14 := add_nonneg h13 ht4
      have h15 := add_nonneg h14 ht5; have h16 := add_nonneg h15 ht6; have h17 := add_nonneg h16 ht7
      have h18 := add_nonneg h17 ht8; have h19 := add_nonneg h18 ht9
      rw [← ENNReal.ofReal_add ht1 ht2, ← ENNReal.ofReal_add h12 ht3, ← ENNReal.ofReal_add h13 ht4,
        ← ENNReal.ofReal_add h14 ht5, ← ENNReal.ofReal_add h15 ht6, ← ENNReal.ofReal_add h16 ht7,
        ← ENNReal.ofReal_add h17 ht8, ← ENNReal.ofReal_add h18 ht9, ← ENNReal.ofReal_add h19 ht10]
    refine hcomb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hps := hP.hprob_slice
    dsimp only at hps
    have hsum_eq : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 =
        2 * Real.exp (-(0.99 * (p : ℝ)) / 4) +
        2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) * (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ 4 +
        2 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) / (p : ℝ) ^ 4 +
        (4 / L ^ 2) / ((0.99 * (p : ℝ)) * ((p : ℝ) ^ (-(rankOneGamma / 4))) ^ 2) +
        ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ) +
        4 * Real.sqrt 5 * ((p : ℝ) * L ^ 2) ^ 2 / (p : ℝ) ^ 4 +
        ((p : ℝ) * L ^ 2) * Real.exp (-min (0.99 * (p : ℝ) / 4) (3 * (0.99 * (p : ℝ)) / (50 * L ^ 2))) +
        Real.exp (-0.7 * (0.99 * (p : ℝ))) +
        2 * ((p : ℝ) * L ^ 2) * Real.exp (-min (16 * L) (2 * Real.sqrt ((0.99 * (p : ℝ)) * L))) +
        20000000 / (δ0 ^ 2 * (p : ℝ)) := by
      dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]; ring
    exact hsum_eq.le.trans hps
  · -- Part 2: Deterministic consequences via `rankOne_bulk_slice_det`
    intro Dneg hgood
    simp only [BadAll, Set.mem_compl_iff, Set.mem_union, not_or] at hgood
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hgood
    have h0' : ∀ b : Fin n, Dneg b ∈ unitSphere p ∧ Dneg b ∈ F := by by_contra h; exact h0 h
    have hproj_le : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤ 10 * (m : ℝ) * L / (p : ℝ) :=
      fun b => by by_contra hgt; exact h2 ⟨b, not_le.mp hgt⟩
    have hupar_le : ∀ b : Fin n, ((topProjMat Dpos).mulVec u ⬝ᵥ Dneg b) ^ 2 ≤
        10 * L / (p : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec u) :=
      fun b => by by_contra hgt; exact h3 ⟨b, not_le.mp hgt⟩
    have hpair : ∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L :=
      fun i j hij => by by_contra hgt; exact h6 ⟨i, j, hij, not_le.mp hgt⟩
    have hrow_l2 : ∀ i : Fin n, euclidNormSq (errE (fun j => projUnit Q (Dneg j)) i) ≤ 16 * (n : ℝ) / (q : ℝ) ^ 2 :=
      fun i => by by_contra hgt; exact h7 ⟨i, not_le.mp hgt⟩
    have hreg : ∀ b : Fin n, (projUnit Q u ⬝ᵥ projUnit Q (Dneg b)) ^ 2 ≤ 2 * rankOneTau p / (p : ℝ) ∧
        |wraw (Dneg b)| ≤ 5 := fun b => by
      have hr := rankOne_reg_det hP.hp hm hmq hm_hi hq_lo hn_hi hP.hpar_sm hP.hupar_sm hP.hαc_sm hP.hL_big
        hgram hu hc_lo hc_hi hDpos_sc hStop (h0' b).1 (h0' b).2 (hproj_le b) (hupar_le b)
      exact ⟨hr.2.2.1, hr.2.2.2.1.trans (by unfold thetaStar; norm_num)⟩
    have hEh_le : ∀ i : Fin n, |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * wraw (Dneg j)| ≤ BEh_v :=
      fun i => by
        by_contra hgt
        exact h9 ⟨fun j => ⟨⟨projUnit_mem_unitSphere hq0 Q (Dneg j), by rw [dotProduct_comm]; exact (hreg j).1⟩,
          (hreg j).2⟩, hpair, i, not_le.mp hgt⟩
    exact rankOne_bulk_slice_det hP hm hm_hi hmq hqn hn_hi hu hgram hc_lo hc_hi hDpos_sc hStop
      hpτ_le hpτ_half (fun b => (h0' b).1) (fun b => (h0' b).2) (le_of_not_ge h1) (not_lt.mp h10)
      hproj_le hupar_le (le_of_not_ge h4) (not_lt.mp h5) hrow_l2 (not_lt.mp h8) hEh_le

/-! ## 4. Explicit measurable dual certificate `rankOneDualCert` and joint event -/

/-- Measurable dual certificate candidate `T(D, u)` for the rank-one law:
    a finite sum over `(S : Finset (Fin k))` and `(iStar : Fin k)` with fixed dimensions
    selecting the active `(S, iStar)` if one exists and returning zero otherwise. -/
noncomputable def rankOneDualCert (p k : ℕ)
    (x : (Fin k → Fin p → ℝ) × (Fin p → ℝ)) : Matrix (Fin p) (Fin p) ℝ :=
  let D := x.1
  let u := x.2
  let G := rankOneMat u
  ∑ S : Finset (Fin k), ∑ iStar : Fin k,
    if (∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore D G i) ∧
        iStar ∈ S ∧
        (∀ j ∈ S, j ≠ iStar → atomScore D G j < atomScore D G iStar) ∧
        S.card ≤ p then
      let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
      let Dneg : Fin Sᶜ.card → Fin p → ℝ := fun b => D (Sᶜ.orderEmbOfFin rfl b)
      let q : ℕ := p - S.card
      let Q : Matrix (Fin p) (Fin q) ℝ := orthComplementCols p q (perpProjMat Dpos)
      let cStar : ℝ := atomScore D G iStar
      let Stop : Matrix (Fin p) (Fin p) ℝ := topSlackOn D G S iStar
      let Rbulk : Matrix (Fin q) (Fin q) ℝ := rankOneRbulk u Stop cStar Dpos Q Dneg
      let Shat : Matrix (Fin p) (Fin p) ℝ := Stop + cStar • (Q * Rbulk * Qᵀ)
      cStar • (1 : Matrix (Fin p) (Fin p) ℝ) - Shat
    else 0

private lemma r1_mat_meas_iff {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin m) (Fin n) ℝ} :
    Measurable f ↔ ∀ r c, Measurable (fun x => f x r c) :=
  ⟨fun hf r c => (measurable_pi_apply c).comp ((measurable_pi_apply r).comp hf),
   fun h => measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => h r c⟩

private lemma r1_meas_mul {a b c : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Matrix (Fin b) (Fin c) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) := by
  rw [r1_mat_meas_iff] at hf hg ⊢; intro r s; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun t _ => (hf r t).mul (hg t s)

private lemma r1_meas_tr {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) : Measurable (fun x => (f x)ᵀ) := by
  rw [r1_mat_meas_iff] at hf ⊢; intro r s; exact hf s r

private lemma r1_meas_smul {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {c : α → ℝ} {f : α → Matrix (Fin a) (Fin b) ℝ} (hc : Measurable c) (hf : Measurable f) :
    Measurable (fun x => c x • f x) := by
  rw [r1_mat_meas_iff] at hf ⊢; intro r s; exact hc.mul (hf r s)

private lemma r1_meas_add {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x + g x) := by
  rw [r1_mat_meas_iff] at hf hg ⊢; intro r s; exact (hf r s).add (hg r s)

private lemma r1_meas_sub {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x - g x) := by
  rw [r1_mat_meas_iff] at hf hg ⊢; intro r s; exact (hf r s).sub (hg r s)

private lemma r1_meas_sum {ι : Type*} {a b : ℕ} {α : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → Matrix (Fin a) (Fin b) ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  rw [r1_mat_meas_iff]; intro r c; simp only [Matrix.sum_apply]
  exact Finset.measurable_sum s fun i hi => (r1_mat_meas_iff.mp (hf i hi)) r c

private lemma r1_meas_dot {p : ℕ} {α : Type*} [MeasurableSpace α]
    {u v : α → Fin p → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => u x ⬝ᵥ v x) :=
  Finset.measurable_sum _ fun r _ => ((measurable_pi_apply r).comp hu).mul ((measurable_pi_apply r).comp hv)

private lemma r1_meas_mulVec {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin a) (Fin b) ℝ} {v : α → Fin b → ℝ} (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x => (M x).mulVec (v x)) :=
  measurable_pi_iff.mpr fun r => by
    show Measurable (fun x => ∑ c : Fin b, M x r c * v x c)
    exact Finset.measurable_sum Finset.univ fun c _ =>
      ((r1_mat_meas_iff.mp hM) r c).mul ((measurable_pi_apply c).comp hv)

private lemma r1_meas_rankOne {p : ℕ} {α : Type*} [MeasurableSpace α]
    {v : α → Fin p → ℝ} (hv : Measurable v) : Measurable (fun x => rankOneMat (v x)) :=
  r1_mat_meas_iff.mpr fun r c => ((measurable_pi_apply r).comp hv).mul ((measurable_pi_apply c).comp hv)

/-- `rankOneDualCert p k` is measurable on `(Fin k → Fin p → ℝ) × (Fin p → ℝ)`. -/
theorem rankOneDualCert_measurable (p k : ℕ) : Measurable (rankOneDualCert p k) := by
  unfold rankOneDualCert
  let Ω := (Fin k → Fin p → ℝ) × (Fin p → ℝ)
  have hu_m : Measurable (fun x : Ω => x.2) := measurable_snd
  have hG_m : Measurable (fun x : Ω => rankOneMat x.2) := r1_meas_rankOne hu_m
  have hscore_m : ∀ i : Fin k, Measurable (fun x : Ω => atomScore x.1 (rankOneMat x.2) i) := fun i =>
    r1_meas_dot ((measurable_pi_apply i).comp measurable_fst)
      (r1_meas_mulVec hG_m ((measurable_pi_apply i).comp measurable_fst))
  refine r1_meas_sum Finset.univ fun S _ => r1_meas_sum Finset.univ fun iStar _ => ?_
  have hcond_m : MeasurableSet {x : Ω |
      (∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i) ∧
      iStar ∈ S ∧
      (∀ j ∈ S, j ≠ iStar → atomScore x.1 (rankOneMat x.2) j < atomScore x.1 (rankOneMat x.2) iStar) ∧
      S.card ≤ p} := by
    have h1 : MeasurableSet {x : Ω | ∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i} := by
      have heq : {x : Ω | ∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i} =
          ⋂ i : Fin k, if i ∈ S then {x : Ω | rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i}
          else {x : Ω | (p : ℝ) * atomScore x.1 (rankOneMat x.2) i < rankOneTau p} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall_congr' fun i => ?_; by_cases hi : i ∈ S <;> simp [hi]
      rw [heq]; refine MeasurableSet.iInter fun i => ?_
      split_ifs
      · exact measurableSet_le measurable_const (measurable_const.mul (hscore_m i))
      · exact measurableSet_lt (measurable_const.mul (hscore_m i)) measurable_const
    have h3 : MeasurableSet {x : Ω | ∀ j ∈ S, j ≠ iStar →
        atomScore x.1 (rankOneMat x.2) j < atomScore x.1 (rankOneMat x.2) iStar} := by
      have heq : {x : Ω | ∀ j ∈ S, j ≠ iStar →
          atomScore x.1 (rankOneMat x.2) j < atomScore x.1 (rankOneMat x.2) iStar} =
          ⋂ j : Fin k, ⋂ (_ : j ∈ S), ⋂ (_ : j ≠ iStar),
          {x : Ω | atomScore x.1 (rankOneMat x.2) j < atomScore x.1 (rankOneMat x.2) iStar} := by ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hscore_m j) (hscore_m iStar)
    exact h1.inter ((MeasurableSet.const _).inter (h3.inter (MeasurableSet.const _)))
  let q : ℕ := p - S.card
  let DposF : Ω → Fin S.card → Fin p → ℝ := fun x a => x.1 (S.orderEmbOfFin rfl a)
  let DnegF : Ω → Fin Sᶜ.card → Fin p → ℝ := fun x b => x.1 (Sᶜ.orderEmbOfFin rfl b)
  have hDpos_m : Measurable DposF := measurable_pi_iff.mpr fun a => (measurable_pi_apply _).comp measurable_fst
  have hDneg_m : Measurable DnegF := measurable_pi_iff.mpr fun b => (measurable_pi_apply _).comp measurable_fst
  have hPtop_m : Measurable (fun x : Ω => topProjMat (DposF x)) := (topProjMat_measurable p S.card).comp hDpos_m
  have hQ_m : Measurable (fun x : Ω => orthComplementCols p q (perpProjMat (DposF x))) :=
    (orthComplementCols_measurable p q).comp ((perpProjMat_measurable p S.card).comp hDpos_m)
  have hStop_m : Measurable (fun x : Ω => topSlackOn x.1 (rankOneMat x.2) S iStar) := by
    unfold topSlackOn
    refine r1_meas_sum (S.erase iStar) fun i hi => ?_
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hdv : Measurable (fun x : Ω => dualVecsOn x.1 S i) := by
      have heq : (fun x : Ω => dualVecsOn x.1 S i) =
          fun x => dualBasisRows (DposF x) ((S.orderIsoOfFin rfl).symm ⟨i, hiS⟩) := by
        funext x; simp [dualVecsOn, hiS, DposF]
      rw [heq]; exact (measurable_pi_apply _).comp ((dualBasisRows_measurable p S.card).comp hDpos_m)
    exact r1_meas_smul ((hscore_m iStar).sub (hscore_m i)) (r1_meas_rankOne hdv)
  have hy_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x b)) := fun b =>
    (unitNormalize_measurable q).comp (r1_meas_mulVec (r1_meas_tr hQ_m) ((measurable_pi_apply b).comp hDneg_m))
  have huhat_m : Measurable (fun x : Ω => projUnit (orthComplementCols p q (perpProjMat (DposF x))) x.2) :=
    (unitNormalize_measurable q).comp (r1_meas_mulVec (r1_meas_tr hQ_m) hu_m)
  have hα_m : Measurable (fun x : Ω => rankOneAlpha Sᶜ.card (orthComplementCols p q (perpProjMat (DposF x))) x.2
      (atomScore x.1 (rankOneMat x.2) iStar)) := by
    unfold rankOneAlpha
    have hns : Measurable (fun x : Ω => euclidNormSq ((orthComplementCols p q (perpProjMat (DposF x)))ᵀ.mulVec x.2)) :=
      (euclidNormSq_continuous q).measurable.comp (r1_meas_mulVec (r1_meas_tr hQ_m) hu_m)
    exact (measurable_const.mul hns).div (measurable_const.mul (hscore_m iStar))
  have hκ_m : Measurable (fun x : Ω => rankOneKappa Sᶜ.card (orthComplementCols p q (perpProjMat (DposF x))) x.2
      (atomScore x.1 (rankOneMat x.2) iStar)) := by
    unfold rankOneKappa
    have hns : Measurable (fun x : Ω => euclidNormSq ((orthComplementCols p q (perpProjMat (DposF x)))ᵀ.mulVec x.2)) :=
      (euclidNormSq_continuous q).measurable.comp (r1_meas_mulVec (r1_meas_tr hQ_m) hu_m)
    exact (hns.div (hscore_m iStar)).add hα_m
  have hf_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
        (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
        (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x) b) := fun b => by
    unfold rankOneBulkF
    have hdb_m : Measurable (fun x : Ω => DnegF x b) := (measurable_pi_apply b).comp hDneg_m
    have hpt_m : Measurable (fun x : Ω => euclidNormSq ((topProjMat (DposF x)).mulVec (DnegF x b))) :=
      (euclidNormSq_continuous p).measurable.comp (r1_meas_mulVec hPtop_m hdb_m)
    have hstop_q : Measurable (fun x : Ω => DnegF x b ⬝ᵥ (topSlackOn x.1 (rankOneMat x.2) S iStar).mulVec (DnegF x b)) :=
      r1_meas_dot hdb_m (r1_meas_mulVec hStop_m hdb_m)
    have hrhat_m : Measurable (fun x : Ω =>
        (1 - (x.2 ⬝ᵥ DnegF x b) ^ 2 / atomScore x.1 (rankOneMat x.2) iStar -
          DnegF x b ⬝ᵥ (topSlackOn x.1 (rankOneMat x.2) S iStar).mulVec (DnegF x b) /
            atomScore x.1 (rankOneMat x.2) iStar) /
        (1 - euclidNormSq ((topProjMat (DposF x)).mulVec (DnegF x b)))) :=
      (((measurable_const.sub (((r1_meas_dot hu_m hdb_m).pow_const 2).div (hscore_m iStar))).sub
        (hstop_q.div (hscore_m iStar))).div (measurable_const.sub hpt_m))
    exact (hrhat_m.sub (measurable_const.add (hα_m.mul ((r1_meas_dot huhat_m (hy_m b)).pow_const 2)))).add
      (hκ_m.div_const _)
  have hRbulk_m : Measurable (fun x : Ω => rankOneRbulk x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
      (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
      (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x)) := by
    unfold rankOneRbulk
    have hfbar_m : Measurable (fun x : Ω => (Sᶜ.card : ℝ)⁻¹ * ∑ b : Fin Sᶜ.card,
        rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
          (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
          (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x) b) :=
      measurable_const.mul (Finset.measurable_sum _ fun b _ => hf_m b)
    have hGsq_m : Measurable (fun x : Ω => gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x b))) :=
      r1_mat_meas_iff.mpr fun a b => (r1_meas_dot (hy_m a) (hy_m b)).pow_const 2
    have hGinv_m := matrix_inv_measurable.comp hGsq_m
    have hβ_m : ∀ b : Fin Sᶜ.card, Measurable (fun x : Ω =>
        (gramSqMat (fun a : Fin Sᶜ.card => projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x a)))⁻¹.mulVec
          (fun a => rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
              (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x) a -
            (Sᶜ.card : ℝ)⁻¹ * ∑ c : Fin Sᶜ.card, rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
              (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x) c) b) := fun b => by
      show Measurable (fun x : Ω => ∑ a : Fin Sᶜ.card,
        (gramSqMat (fun r : Fin Sᶜ.card => projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x r)))⁻¹ b a *
          (rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
              (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x) a -
            (Sᶜ.card : ℝ)⁻¹ * ∑ c : Fin Sᶜ.card, rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (DposF x)
              (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x) c))
      exact Finset.measurable_sum Finset.univ fun a _ => ((r1_mat_meas_iff.mp hGinv_m) b a).mul ((hf_m a).sub hfbar_m)
    refine r1_meas_add (r1_meas_add (r1_meas_smul (measurable_const.add ((hκ_m.neg.div_const _).add hfbar_m)) measurable_const)
      (r1_meas_smul hα_m (r1_meas_rankOne huhat_m)))
      (r1_meas_sum Finset.univ fun b _ => r1_meas_smul (hβ_m b) (r1_meas_rankOne (hy_m b)))
  have hbody_m : Measurable (fun x : Ω =>
      let D := x.1; let u := x.2; let G := rankOneMat u
      let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
      let Dneg : Fin Sᶜ.card → Fin p → ℝ := fun b => D (Sᶜ.orderEmbOfFin rfl b)
      let Q : Matrix (Fin p) (Fin q) ℝ := orthComplementCols p q (perpProjMat Dpos)
      let cStar : ℝ := atomScore D G iStar
      let Stop : Matrix (Fin p) (Fin p) ℝ := topSlackOn D G S iStar
      let Rbulk : Matrix (Fin q) (Fin q) ℝ := rankOneRbulk u Stop cStar Dpos Q Dneg
      let Shat : Matrix (Fin p) (Fin p) ℝ := Stop + cStar • (Q * Rbulk * Qᵀ)
      cStar • (1 : Matrix (Fin p) (Fin p) ℝ) - Shat) :=
    r1_meas_sub (r1_meas_smul (hscore_m iStar) measurable_const)
      (r1_meas_add hStop_m (r1_meas_smul (hscore_m iStar) (r1_meas_mul (r1_meas_mul hQ_m hRbulk_m) (r1_meas_tr hQ_m))))
  exact hbody_m.ite hcond_m measurable_const

lemma rankOneDualCert_eq_on_active {p k : ℕ} {D : Fin k → Fin p → ℝ} {u : Fin p → ℝ}
    {S : Finset (Fin k)} {iStar : Fin k}
    (hS : ∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore D (rankOneMat u) i)
    (hiStar : iStar ∈ S)
    (hstrict : ∀ j ∈ S, j ≠ iStar →
      atomScore D (rankOneMat u) j < atomScore D (rankOneMat u) iStar)
    (hSp : S.card ≤ p) :
    let G := rankOneMat u
    let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
    let Dneg : Fin Sᶜ.card → Fin p → ℝ := fun b => D (Sᶜ.orderEmbOfFin rfl b)
    let q : ℕ := p - S.card
    let Q : Matrix (Fin p) (Fin q) ℝ := orthComplementCols p q (perpProjMat Dpos)
    let cStar : ℝ := atomScore D G iStar
    let Stop : Matrix (Fin p) (Fin p) ℝ := topSlackOn D G S iStar
    let Rbulk : Matrix (Fin q) (Fin q) ℝ := rankOneRbulk u Stop cStar Dpos Q Dneg
    let Shat : Matrix (Fin p) (Fin p) ℝ := Stop + cStar • (Q * Rbulk * Qᵀ)
    rankOneDualCert p k (D, u) = cStar • (1 : Matrix (Fin p) (Fin p) ℝ) - Shat := by
  unfold rankOneDualCert; dsimp only
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single iStar]
    · rw [if_pos ⟨hS, hiStar, hstrict, hSp⟩]
    · intro j _ hji
      refine if_neg fun ⟨_, hjS, hj_str, _⟩ => ?_
      linarith [hstrict j hjS hji, hj_str iStar hiStar hji.symm]
    · intro h; exact absurd (Finset.mem_univ iStar) h
  · intro S' _ hS'
    refine Finset.sum_eq_zero fun j _ => if_neg fun ⟨hS'_iff, _, _, _⟩ => hS' ?_
    ext i; exact (hS'_iff i).trans (hS i).symm
  · intro h; exact absurd (Finset.mem_univ S) h

/-- Explicit measurable joint event on `(D, u)` guaranteeing unique recovery, validity of
    `rankOneDualCert p k (D, u)`, AND `|uᵀ T u| ≤ δ0 * (log p / p)`. -/
def rankOneGoodCertJoint (p k : ℕ) (δ0 : ℝ) : Set ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) :=
  ⋃ S : Finset (Fin k), ⋃ aStar : Fin S.card,
    {x |
      let D := x.1
      let u := x.2
      let G := rankOneMat u
      u ∈ unitSphere p ∧
      (∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore D G i) ∧
      1 ≤ S.card ∧ S.card < p ∧
      opNorm (gramMat (splitCoordsEquiv S D).1 - 1) ≤ 1 / 4 ∧
      (∀ a : Fin S.card, (splitCoordsEquiv S D).1 a ∈ unitSphere p) ∧
      1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ atomScore D G (S.orderEmbOfFin rfl aStar) ∧
      atomScore D G (S.orderEmbOfFin rfl aStar) ≤ 5 * Real.log (p : ℝ) / (p : ℝ) ∧
      (∀ b : Fin S.card, b ≠ aStar →
        atomScore D G (S.orderEmbOfFin rfl b) < atomScore D G (S.orderEmbOfFin rfl aStar)) ∧
      let Dpos := (splitCoordsEquiv S D).1
      let Dneg := (splitCoordsEquiv S D).2
      let q := p - S.card
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let iStar := S.orderEmbOfFin rfl aStar
      let cStar := atomScore D G iStar
      let Stop := topSlackOn D G S iStar
      let y := fun b : Fin Sᶜ.card => projUnit Q (Dneg b)
      (∀ b : Fin Sᶜ.card, Dneg b ∈ unitSphere p ∧ euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1) ∧
      gramSqMat y * (gramSqMat y)⁻¹ = 1 ∧
      (1 / 4 : ℝ) ≤ lambdaMin (rankOneRbulk u Stop cStar Dpos Q Dneg) ∧
      |u ⬝ᵥ (rankOneDualCert p k x).mulVec u| ≤ δ0 * (Real.log (p : ℝ) / (p : ℝ))}

lemma rankOneGoodCertJoint_measurableSet (p k : ℕ) (δ0 : ℝ) :
    MeasurableSet (rankOneGoodCertJoint p k δ0) := by
  let Ω := (Fin k → Fin p → ℝ) × (Fin p → ℝ)
  have hu_m : Measurable (fun x : Ω => x.2) := measurable_snd
  have hG_m : Measurable (fun x : Ω => rankOneMat x.2) := r1_meas_rankOne hu_m
  have hscore_m : ∀ i : Fin k, Measurable (fun x : Ω => atomScore x.1 (rankOneMat x.2) i) := fun i =>
    r1_meas_dot ((measurable_pi_apply i).comp measurable_fst)
      (r1_meas_mulVec hG_m ((measurable_pi_apply i).comp measurable_fst))
  have hT_quad_m : Measurable (fun x : Ω => x.2 ⬝ᵥ (rankOneDualCert p k x).mulVec x.2) :=
    r1_meas_dot hu_m (r1_meas_mulVec (rankOneDualCert_measurable p k) hu_m)
  unfold rankOneGoodCertJoint
  refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun aStar => ?_
  let q := p - S.card
  let iStar := S.orderEmbOfFin rfl aStar
  have hDpos_m : Measurable (fun x : Ω => (splitCoordsEquiv S x.1).1) :=
    (measurable_fst.comp (splitCoordsEquiv S).measurable).comp measurable_fst
  have hDneg_m : Measurable (fun x : Ω => (splitCoordsEquiv S x.1).2) :=
    (measurable_snd.comp (splitCoordsEquiv S).measurable).comp measurable_fst
  have hPtop_m : Measurable (fun x : Ω => topProjMat (splitCoordsEquiv S x.1).1) :=
    (topProjMat_measurable p S.card).comp hDpos_m
  have hQ_m : Measurable (fun x : Ω => orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) :=
    (orthComplementCols_measurable p q).comp ((perpProjMat_measurable p S.card).comp hDpos_m)
  have h1 : MeasurableSet {x : Ω | x.2 ∈ unitSphere p} :=
    ((euclidNorm_continuous p).measurable.comp hu_m) (measurableSet_singleton 1)
  have h2 : MeasurableSet {x : Ω | ∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i} := by
    have heq : {x : Ω | ∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i} =
        ⋂ i : Fin k, if i ∈ S then {x : Ω | rankOneTau p ≤ (p : ℝ) * atomScore x.1 (rankOneMat x.2) i}
        else {x : Ω | (p : ℝ) * atomScore x.1 (rankOneMat x.2) i < rankOneTau p} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun i => ?_; by_cases hi : i ∈ S <;> simp [hi]
    rw [heq]; refine MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact measurableSet_le measurable_const (measurable_const.mul (hscore_m i))
    · exact measurableSet_lt (measurable_const.mul (hscore_m i)) measurable_const
  have h3 : MeasurableSet {x : Ω | 1 ≤ S.card ∧ S.card < p} := MeasurableSet.const _
  have h4 : MeasurableSet {x : Ω | opNorm (gramMat (splitCoordsEquiv S x.1).1 - 1) ≤ 1 / 4} := by
    have hc : Continuous (fun Dpos : Fin S.card → Fin p → ℝ => gramMat Dpos - 1) := by
      have hrows : Continuous (fun Dpos : Fin S.card → Fin p → ℝ => rowsMat Dpos) :=
        continuous_pi fun a => continuous_pi fun r => (continuous_apply r).comp (continuous_apply a)
      exact (hrows.matrix_mul hrows.matrix_transpose).sub continuous_const
    exact measurableSet_le (((opNorm_continuous S.card).comp hc).measurable.comp hDpos_m) measurable_const
  have h5 : MeasurableSet {x : Ω | ∀ a : Fin S.card, (splitCoordsEquiv S x.1).1 a ∈ unitSphere p} := by
    have heq : {x : Ω | ∀ a : Fin S.card, (splitCoordsEquiv S x.1).1 a ∈ unitSphere p} =
        ⋂ a : Fin S.card, (fun x : Ω => euclidNorm ((splitCoordsEquiv S x.1).1 a)) ⁻¹' {1} := by ext x; simp [unitSphere]
    rw [heq]; exact MeasurableSet.iInter fun a =>
      ((euclidNorm_continuous p).measurable.comp ((measurable_pi_apply a).comp hDpos_m)) (measurableSet_singleton 1)
  have h6 : MeasurableSet {x : Ω | 1.5 * Real.log (p : ℝ) / (p : ℝ) ≤ atomScore x.1 (rankOneMat x.2) iStar} :=
    measurableSet_le measurable_const (hscore_m iStar)
  have h6b : MeasurableSet {x : Ω | atomScore x.1 (rankOneMat x.2) iStar ≤ 5 * Real.log (p : ℝ) / (p : ℝ)} :=
    measurableSet_le (hscore_m iStar) measurable_const
  have h7 : MeasurableSet {x : Ω | ∀ b : Fin S.card, b ≠ aStar →
      atomScore x.1 (rankOneMat x.2) (S.orderEmbOfFin rfl b) < atomScore x.1 (rankOneMat x.2) iStar} := by
    have heq : {x : Ω | ∀ b : Fin S.card, b ≠ aStar →
        atomScore x.1 (rankOneMat x.2) (S.orderEmbOfFin rfl b) < atomScore x.1 (rankOneMat x.2) iStar} =
        ⋂ b : Fin S.card, ⋂ (_ : b ≠ aStar),
        {x : Ω | atomScore x.1 (rankOneMat x.2) (S.orderEmbOfFin rfl b) < atomScore x.1 (rankOneMat x.2) iStar} := by ext x; simp
    rw [heq]; exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_lt (hscore_m _) (hscore_m _)
  have h8 : MeasurableSet {x : Ω | ∀ b : Fin Sᶜ.card,
      (splitCoordsEquiv S x.1).2 b ∈ unitSphere p ∧
      euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} := by
    have heq : {x : Ω | ∀ b : Fin Sᶜ.card,
        (splitCoordsEquiv S x.1).2 b ∈ unitSphere p ∧
        euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} =
        ⋂ b : Fin Sᶜ.card, ((fun x : Ω => euclidNorm ((splitCoordsEquiv S x.1).2 b)) ⁻¹' {1}) ∩
          {x : Ω | euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} := by
      ext x; simp [unitSphere]
    rw [heq]; refine MeasurableSet.iInter fun b => ?_
    have hdb_m := (measurable_pi_apply b).comp hDneg_m
    exact (((euclidNorm_continuous p).measurable.comp hdb_m) (measurableSet_singleton 1)).inter
      (measurableSet_lt ((euclidNormSq_continuous p).measurable.comp (r1_meas_mulVec hPtop_m hdb_m)) measurable_const)
  have hy_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) := fun b =>
    (unitNormalize_measurable q).comp (r1_meas_mulVec (r1_meas_tr hQ_m) ((measurable_pi_apply b).comp hDneg_m))
  have hGsq_m : Measurable (fun x : Ω => gramSqMat (fun b : Fin Sᶜ.card =>
      projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b))) :=
    r1_mat_meas_iff.mpr fun a b => (r1_meas_dot (hy_m a) (hy_m b)).pow_const 2
  have hGinv_m := matrix_inv_measurable.comp hGsq_m
  have h9 : MeasurableSet {x : Ω |
      gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) *
      (gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹ = 1} := by
    have hprod_m := r1_meas_mul hGsq_m hGinv_m
    have heq : {x : Ω |
        gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) *
        (gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹ = 1} =
        ⋂ a : Fin Sᶜ.card, ⋂ b : Fin Sᶜ.card,
        {x : Ω | (gramSqMat (fun r : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 r)) *
        (gramSqMat (fun r : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 r)))⁻¹) a b =
          (1 : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) ℝ) a b} := by ext x; simp [Matrix.ext_iff]
    rw [heq]; exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_eq_fun ((r1_mat_meas_iff.mp hprod_m) a b) measurable_const
  have hStop_m : Measurable (fun x : Ω => topSlackOn x.1 (rankOneMat x.2) S iStar) := by
    unfold topSlackOn
    refine r1_meas_sum (S.erase iStar) fun i hi => ?_
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hdv : Measurable (fun x : Ω => dualVecsOn x.1 S i) := by
      have heq : (fun x : Ω => dualVecsOn x.1 S i) =
          fun x => dualBasisRows (splitCoordsEquiv S x.1).1 ((S.orderIsoOfFin rfl).symm ⟨i, hiS⟩) := by
        funext x; simp only [dualVecsOn, hiS, ↓reduceDIte]; congr 1
      rw [heq]; exact (measurable_pi_apply _).comp ((dualBasisRows_measurable p S.card).comp hDpos_m)
    exact r1_meas_smul ((hscore_m iStar).sub (hscore_m i)) (r1_meas_rankOne hdv)
  have huhat_m : Measurable (fun x : Ω => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) x.2) :=
    (unitNormalize_measurable q).comp (r1_meas_mulVec (r1_meas_tr hQ_m) hu_m)
  have hα_m : Measurable (fun x : Ω => rankOneAlpha Sᶜ.card (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))
      x.2 (atomScore x.1 (rankOneMat x.2) iStar)) := by
    unfold rankOneAlpha
    have hns := (euclidNormSq_continuous q).measurable.comp (r1_meas_mulVec (r1_meas_tr hQ_m) hu_m)
    exact (measurable_const.mul hns).div (measurable_const.mul (hscore_m iStar))
  have hκ_m : Measurable (fun x : Ω => rankOneKappa Sᶜ.card (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))
      x.2 (atomScore x.1 (rankOneMat x.2) iStar)) := by
    unfold rankOneKappa
    have hns := (euclidNormSq_continuous q).measurable.comp (r1_meas_mulVec (r1_meas_tr hQ_m) hu_m)
    exact (hns.div (hscore_m iStar)).add hα_m
  have hf_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
        (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
        (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2 b) := fun b => by
    unfold rankOneBulkF
    have hdb_m := (measurable_pi_apply b).comp hDneg_m
    have hpt_m := (euclidNormSq_continuous p).measurable.comp (r1_meas_mulVec hPtop_m hdb_m)
    have hstop_q := r1_meas_dot hdb_m (r1_meas_mulVec hStop_m hdb_m)
    exact ((((measurable_const.sub (((r1_meas_dot hu_m hdb_m).pow_const 2).div (hscore_m iStar))).sub
      (hstop_q.div (hscore_m iStar))).div (measurable_const.sub hpt_m)).sub
      (measurable_const.add (hα_m.mul ((r1_meas_dot huhat_m (hy_m b)).pow_const 2)))).add (hκ_m.div_const _)
  have hRbulk_m : Measurable (fun x : Ω => rankOneRbulk x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
      (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
      (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2) := by
    unfold rankOneRbulk
    have hfbar_m : Measurable (fun x : Ω => (Sᶜ.card : ℝ)⁻¹ * ∑ b : Fin Sᶜ.card,
        rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
          (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
          (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2 b) :=
      measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin Sᶜ.card)) fun b _ => hf_m b)
    have hβ_m : ∀ b : Fin Sᶜ.card, Measurable (fun x : Ω =>
        (gramSqMat (fun a : Fin Sᶜ.card => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 a)))⁻¹.mulVec
          (fun a => rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
              (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2 a -
            (Sᶜ.card : ℝ)⁻¹ * ∑ c : Fin Sᶜ.card, rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
              (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2 c) b) := fun b => by
      show Measurable (fun x : Ω => ∑ a : Fin Sᶜ.card,
        (gramSqMat (fun r : Fin Sᶜ.card => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 r)))⁻¹ b a *
          (rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
              (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2 a -
            (Sᶜ.card : ℝ)⁻¹ * ∑ c : Fin Sᶜ.card, rankOneBulkF x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
              (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
              (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2 c))
      exact Finset.measurable_sum Finset.univ fun a _ => ((r1_mat_meas_iff.mp hGinv_m) b a).mul ((hf_m a).sub hfbar_m)
    refine r1_meas_add (r1_meas_add (r1_meas_smul (measurable_const.add ((hκ_m.neg.div_const _).add hfbar_m)) measurable_const)
      (r1_meas_smul hα_m (r1_meas_rankOne huhat_m)))
      (r1_meas_sum Finset.univ fun b _ => r1_meas_smul (hβ_m b) (r1_meas_rankOne (hy_m b)))
  have h10 : MeasurableSet {x : Ω |
      (1 / 4 : ℝ) ≤ lambdaMin (rankOneRbulk x.2 (topSlackOn x.1 (rankOneMat x.2) S iStar)
        (atomScore x.1 (rankOneMat x.2) iStar) (splitCoordsEquiv S x.1).1
        (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) (splitCoordsEquiv S x.1).2)} :=
    measurableSet_le measurable_const ((lambdaMin_of_continuous q).measurable.comp hRbulk_m)
  have h11 : MeasurableSet {x : Ω | |x.2 ⬝ᵥ (rankOneDualCert p k x).mulVec x.2| ≤ δ0 * (Real.log (p : ℝ) / (p : ℝ))} :=
    measurableSet_le (continuous_abs.measurable.comp hT_quad_m) measurable_const
  convert ((((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h6b).inter h7).inter h8).inter h9).inter h10).inter h11 using 1
  ext x; simp only [Set.mem_inter_iff]; dsimp only [Ω, iStar, q, Set.mem_ofPred_eq]; tauto

lemma rankOneGoodCertJoint_implies {p k : ℕ} {δ0 : ℝ} (hp : 20 ≤ p)
    {x : (Fin k → Fin p → ℝ) × (Fin p → ℝ)} (hx : x ∈ rankOneGoodCertJoint p k δ0) :
    UniquelyRecoversTop x.1 (rankOneMat x.2) ∧
      IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p k x) ∧
      |x.2 ⬝ᵥ (rankOneDualCert p k x).mulVec x.2| ≤ δ0 * (Real.log (p : ℝ) / (p : ℝ)) := by
  rcases x with ⟨D, u⟩
  let G := rankOneMat u
  simp only [rankOneGoodCertJoint, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
  obtain ⟨S, aStar, hu, hS_iff, hm1, hSp_lt, hgram, hDpos_unit, haStar_lo, haStar_hi, haStar_str,
    hDneg_ok, hGinvR, hlam, huTu⟩ := hx
  have hp0 : 0 < p := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp
  have hL_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  let iStar : Fin k := S.orderEmbOfFin rfl aStar
  have hiStar : iStar ∈ S := Finset.orderEmbOfFin_mem S rfl aStar
  have hsplit1 : (splitCoordsEquiv S D).1 = fun a : Fin S.card => D (S.orderEmbOfFin rfl a) :=
    funext (splitCoordsEquiv_fst S D)
  have hsplit2 : (splitCoordsEquiv S D).2 = fun b : Fin Sᶜ.card => D (Sᶜ.orderEmbOfFin rfl b) :=
    funext (splitCoordsEquiv_snd S D)
  have hD_unit : ∀ i : Fin k, D i ∈ unitSphere p := fun i => by
    by_cases hi : i ∈ S
    · have hval : (splitCoordsEquiv S D).1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = D i := by
        rw [splitCoordsEquiv_fst]
        have : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        rw [this]
      rw [← hval]; exact hDpos_unit _
    · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      have hval : (splitCoordsEquiv S D).2 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩) = D i := by
        rw [splitCoordsEquiv_snd]
        have : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩) = i :=
          congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hic⟩)
        rw [this]
      rw [← hval]; exact (hDneg_ok _).1
  have hSp : S.card ≤ p := Nat.le_of_lt hSp_lt
  let q : ℕ := p - S.card
  have hmq : S.card + q = p := Nat.add_sub_cancel' hSp
  have htop_strict : ∀ j : Fin k, j ≠ iStar → atomScore D G j < atomScore D G iStar := by
    intro j hj
    by_cases hjS : j ∈ S
    · let b := (S.orderIsoOfFin rfl).symm ⟨j, hjS⟩
      have hbj : S.orderEmbOfFin rfl b = j :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjS⟩)
      have hne : b ≠ aStar := fun h => hj (by rw [← hbj, h])
      simpa [hbj] using haStar_str b hne
    · have hlt_tau : (p : ℝ) * atomScore D G j < rankOneTau p := not_le.mp (mt (hS_iff j).mpr hjS)
      have htau_lt : rankOneTau p < 1.5 * Real.log (p : ℝ) := by unfold rankOneTau; linarith
      have hi_p : 1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * atomScore D G iStar := by
        have := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mp haStar_lo; linarith
      exact lt_of_mul_lt_mul_left (hlt_tau.trans (htau_lt.trans_le hi_p)) (by linarith)
  have hcStar_pos : 0 < atomScore D G iStar := lt_of_lt_of_le (by positivity) haStar_lo
  have hR_pd : (rankOneRbulk u (topSlackOn D G S iStar) (atomScore D G iStar)
      (splitCoordsEquiv S D).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1))
      (splitCoordsEquiv S D).2).PosDef :=
    posDef_of_hermitian_quadForm_ge (rankOneRbulk_isHermitian _ _ _ _ _ _)
      (by norm_num : (0 : ℝ) < 1 / 4) fun v hv => hlam.trans (lambdaMin_le_quadForm _ hv)
  have hbulk_fit : ∀ j : Fin k, j ∉ S →
      let Q := orthComplementCols p q (perpProjMat (fun a => D (S.orderEmbOfFin rfl a)))
      (Qᵀ.mulVec (D j)) ⬝ᵥ (atomScore D G iStar •
        rankOneRbulk u (topSlackOn D G S iStar) (atomScore D G iStar)
          (splitCoordsEquiv S D).1 Q (splitCoordsEquiv S D).2).mulVec (Qᵀ.mulVec (D j)) =
      atomScore D G iStar - atomScore D G j - D j ⬝ᵥ (topSlackOn D G S iStar).mulVec (D j) := by
    intro j hj
    have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
    let b := (Sᶜ.orderIsoOfFin rfl).symm ⟨j, hjc⟩
    have hDj : (splitCoordsEquiv S D).2 b = D j := by
      rw [splitCoordsEquiv_snd]
      have : Sᶜ.orderEmbOfFin rfl b = j := congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjc⟩)
      rw [this]
    have hfit := rankOneRbulk_fit (by omega) hmq u (topSlackOn D G S iStar) hcStar_pos
      (splitCoordsEquiv S D).1 (gramMat_isUnit_det hgram) (splitCoordsEquiv S D).2
      (fun a => (hDneg_ok a).1) (fun a => (hDneg_ok a).2) hGinvR b
    dsimp only at hfit ⊢
    rw [hDj, hsplit1] at hfit
    rw [hsplit1]
    have hsc_j : atomScore D G j = (u ⬝ᵥ D j) ^ 2 := quadForm_rankOneMat_comm u (D j)
    rw [hsc_j]; exact hfit
  have htwo := twoStageSlack_from_Rbulk hD_unit hmq hiStar htop_strict
    (hsplit1 ▸ hgram) hcStar_pos (by rwa [← hsplit1]) hbulk_fit
  have hcert_eq := rankOneDualCert_eq_on_active hS_iff hiStar (fun j _ hj => htop_strict j hj) hSp
  rw [hcert_eq] at huTu ⊢
  rw [hsplit1, hsplit2] at htwo
  exact ⟨htwo.1, htwo.2, huTu⟩

/-! ## 5. Uniform joint theorem for Section 5 → C3 (.rankOne), C10 (.rankOne), C12 -/

/-- Under `RankOneSliceParams p ε δ0`, for fixed `u ∈ S^{p-1}` and `k ∈ recoveryRange .rankOne p`,
    the `atomsMeasure p k`
    measure of `{D | (D, u) ∉ rankOneGoodCertJoint p k δ0} ∩ GoodScoreU` is at most `ε / 2`. -/
lemma atomsMeasure_rankOne_fixedU_bad_le {p k : ℕ} {ε δ0 : ℝ} (hP : RankOneSliceParams p ε δ0)
    (hk : k ∈ recoveryRange .rankOne p) {u : Fin p → ℝ} (hu : u ∈ unitSphere p) :
    let G := rankOneMat u
    let GoodScoreU : Set (Fin k → Fin p → ℝ) :=
      {D | 1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D G ∧
        (p : ℝ) * sMax D G ≤ 5 * Real.log (p : ℝ) ∧
        ∀ i j : Fin k, i ≠ j → atomScore D G i ≠ atomScore D G j}
    atomsMeasure p k ({D : Fin k → Fin p → ℝ | (D, u) ∉ rankOneGoodCertJoint p k δ0} ∩ GoodScoreU) ≤
      ENNReal.ofReal (ε / 2) := by
  intro G GoodScoreU
  have hp0 : 0 < p := by have := hP.hp; omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  set L : ℝ := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith [hP.hL_big]
  obtain ⟨hpk, hk_hi⟩ := hk
  have hk1 : 1 ≤ k := by omega
  have hk_hi' : (k : ℝ) ≤ recConst * (p : ℝ) * L ^ 2 := by simpa [ObjectiveLaw.a] using hk_hi
  have hk_le_pL2 : (k : ℝ) ≤ (p : ℝ) * L ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (sq_nonneg L)]
  have hk_le_p2 : k ≤ p ^ 2 := by
    have : (k : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith [hP.hlog_p_sq]
    exact_mod_cast this
  let F := rankOneBulkSet p u
  have hF_m : MeasurableSet F := rankOneBulkSet_measurableSet p u
  have hpτ_le : 1 - (sphereMeasure p F).toReal ≤ Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma) := by
    rw [← sphereMeasure_compl_toReal hF_m]
    have hFc : Fᶜ = {d : Fin p → ℝ | rankOneTau p ≤ (p : ℝ) * (u ⬝ᵥ d) ^ 2} := by ext d; simp [F, rankOneBulkSet]
    rw [hFc]
    have ht := spherical_coord_sq_tail hp0 hu (t := rankOneTau p) (by unfold rankOneTau; positivity)
    have hexp : Real.exp (-2 * rankOneTau p / 5) = (p : ℝ) ^ (-rankOneGamma) := by
      rw [show -2 * rankOneTau p / 5 = Real.log (p : ℝ) * (-rankOneGamma) by unfold rankOneTau rankOneGamma; ring,
        Real.rpow_def_of_pos (by linarith)]
    rw [hexp] at ht
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hpτ_half : 1 - (sphereMeasure p F).toReal ≤ 1 / 2 := hpτ_le.trans hP.hpτ_half
  have hF0 : sphereMeasure p F ≠ 0 := (sphereMeasure_pos_of_one_sub_le hpτ_half).2
  let M : ℕ := Nat.floor ((p : ℝ) ^ (1 - rankOneGamma / 2))
  have hM_le_r : (M : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2) := Nat.floor_le (by positivity)
  have hM_le_gram : (M : ℝ) ≤ (p : ℝ) / (20000 * L) := hM_le_r.trans hP.hM_le_gram
  let BadCard : Set (Fin k → Fin p → ℝ) :=
    {D | M < (Finset.univ.filter fun i : Fin k => rankOneTau p ≤ (p : ℝ) * atomScore D G i).card}
  have hBadCard_le : atomsMeasure p k BadCard ≤
      ENNReal.ofReal ((p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2)) := by
    classical
    have hM_gt : (p : ℝ) ^ (1 - rankOneGamma / 2) < ((M + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((p : ℝ) ^ (1 - rankOneGamma / 2))
    have hsub : BadCard ⊆ {D | (p : ℝ) ^ (1 - rankOneGamma / 2) < ((Finset.univ.filter fun i : Fin k => D i ∈ Fᶜ).card : ℝ)} := by
      intro D hD
      have hcard_eq : (Finset.univ.filter fun i : Fin k => rankOneTau p ≤ (p : ℝ) * atomScore D G i) =
          Finset.univ.filter fun i : Fin k => D i ∈ Fᶜ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [F, G, rankOneBulkSet, atomScore, quadForm_rankOneMat_comm]
      have hD' : M + 1 ≤ (Finset.univ.filter fun i : Fin k => rankOneTau p ≤ (p : ℝ) * atomScore D G i).card := hD
      rw [hcard_eq] at hD'; exact hM_gt.trans_le (by exact_mod_cast hD')
    have htail := atomsMeasure_filter_card_tail (p := p) (k := k) (A := Fᶜ) hF_m.compl
      (M := (p : ℝ) ^ (1 - rankOneGamma / 2)) (by positivity)
    refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [sphereMeasure_compl_toReal hF_m]
    exact div_le_div_of_nonneg_right (mul_le_mul hk_le_pL2 hpτ_le (by
      have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      simp only [ENNReal.toReal_one] at this; linarith) (by positivity)) (by positivity)
  let BadGram : Set (Fin k → Fin p → ℝ) :=
    {D | let S := Finset.univ.filter fun i : Fin k => rankOneTau p ≤ (p : ℝ) * atomScore D G i
      S.card ≤ M ∧ (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)}
  have hBadGram_le : atomsMeasure p k BadGram ≤
      ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * L))) := by
    have hG_p : ((p : ℝ) • G).IsHermitian := (rankOneMat_isHermitian u).smul (IsSelfAdjoint.all _)
    have htg := topGram_concentration (by have := hP.hp; omega) hk_le_p2 ((p : ℝ) • G) hG_p (rankOneTau p) hM_le_gram
    have heq : BadGram = {D : Fin k → Fin p → ℝ |
        let S := Finset.univ.filter fun i : Fin k => rankOneTau p ≤ atomScore D ((p : ℝ) • G) i
        S.card ≤ M ∧ (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)} := by
      ext D
      have hsc : ∀ i, atomScore D ((p : ℝ) • G) i = (p : ℝ) * atomScore D G i := fun i => by
        unfold atomScore; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hS_eq : (Finset.univ.filter fun i : Fin k => rankOneTau p ≤ (p : ℝ) * atomScore D G i) =
          (Finset.univ.filter fun i : Fin k => rankOneTau p ≤ atomScore D ((p : ℝ) • G) i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsc]
      let P : Finset (Fin k) → Prop := fun S =>
        S.card ≤ M ∧ (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)
      change P _ ↔ P _
      rw [hS_eq]
    rw [heq]; exact htg
  let GoodTop : ∀ S : Finset (Fin k), Set (Fin S.card → Fin p → ℝ) := fun S =>
    {Dpos | 1 ≤ S.card ∧ S.card ≤ M ∧
      opNorm (gramMat Dpos - 1) ≤ 1 / 4 ∧
      (∀ a : Fin S.card, Dpos a ∈ unitSphere p) ∧
      ∃ aStar : Fin S.card,
        1.5 * L / (p : ℝ) ≤ (u ⬝ᵥ Dpos aStar) ^ 2 ∧
        (u ⬝ᵥ Dpos aStar) ^ 2 ≤ 5 * L / (p : ℝ) ∧
        ∀ b : Fin S.card, b ≠ aStar → (u ⬝ᵥ Dpos b) ^ 2 < (u ⬝ᵥ Dpos aStar) ^ 2}
  have hGoodTop_m : ∀ S : Finset (Fin k), MeasurableSet (GoodTop S) := by
    intro S
    have h1 : MeasurableSet {Dpos : Fin S.card → Fin p → ℝ | 1 ≤ S.card ∧ S.card ≤ M} := MeasurableSet.const _
    have h2 : MeasurableSet {Dpos : Fin S.card → Fin p → ℝ | opNorm (gramMat Dpos - 1) ≤ 1 / 4} := by
      have hc : Continuous (fun Dpos : Fin S.card → Fin p → ℝ => gramMat Dpos - 1) := by
        have hrows : Continuous (fun Dpos : Fin S.card → Fin p → ℝ => rowsMat Dpos) :=
          continuous_pi fun a => continuous_pi fun r => (continuous_apply r).comp (continuous_apply a)
        exact (hrows.matrix_mul hrows.matrix_transpose).sub continuous_const
      exact measurableSet_le ((opNorm_continuous S.card).comp hc).measurable measurable_const
    have h3 : MeasurableSet {Dpos : Fin S.card → Fin p → ℝ | ∀ a : Fin S.card, Dpos a ∈ unitSphere p} := by
      have heq : {Dpos : Fin S.card → Fin p → ℝ | ∀ a : Fin S.card, Dpos a ∈ unitSphere p} =
          ⋂ a : Fin S.card, (fun Dpos : Fin S.card → Fin p → ℝ => euclidNorm (Dpos a)) ⁻¹' {1} := by ext D; simp [unitSphere]
      rw [heq]; exact MeasurableSet.iInter fun a =>
        ((euclidNorm_continuous p).measurable.comp (measurable_pi_apply a)) (measurableSet_singleton 1)
    have h4 : MeasurableSet {Dpos : Fin S.card → Fin p → ℝ | ∃ aStar : Fin S.card,
        1.5 * L / (p : ℝ) ≤ (u ⬝ᵥ Dpos aStar) ^ 2 ∧ (u ⬝ᵥ Dpos aStar) ^ 2 ≤ 5 * L / (p : ℝ) ∧
        ∀ b : Fin S.card, b ≠ aStar → (u ⬝ᵥ Dpos b) ^ 2 < (u ⬝ᵥ Dpos aStar) ^ 2} := by
      have hsc : ∀ a : Fin S.card, Continuous (fun Dpos : Fin S.card → Fin p → ℝ => (u ⬝ᵥ Dpos a) ^ 2) := fun a =>
        (continuous_const.dotProduct (continuous_apply a)).pow 2
      have heq : {Dpos : Fin S.card → Fin p → ℝ | ∃ aStar : Fin S.card,
          1.5 * L / (p : ℝ) ≤ (u ⬝ᵥ Dpos aStar) ^ 2 ∧ (u ⬝ᵥ Dpos aStar) ^ 2 ≤ 5 * L / (p : ℝ) ∧
          ∀ b : Fin S.card, b ≠ aStar → (u ⬝ᵥ Dpos b) ^ 2 < (u ⬝ᵥ Dpos aStar) ^ 2} =
          ⋃ aStar : Fin S.card, ({Dpos | 1.5 * L / (p : ℝ) ≤ (u ⬝ᵥ Dpos aStar) ^ 2} ∩
            {Dpos | (u ⬝ᵥ Dpos aStar) ^ 2 ≤ 5 * L / (p : ℝ)} ∩
            ⋂ b : Fin S.card, ⋂ (_ : b ≠ aStar), {Dpos | (u ⬝ᵥ Dpos b) ^ 2 < (u ⬝ᵥ Dpos aStar) ^ 2}) := by
        ext D; simp [and_assoc]
      rw [heq]; exact MeasurableSet.iUnion fun aStar =>
        ((measurableSet_le measurable_const (hsc aStar).measurable).inter
          (measurableSet_le (hsc aStar).measurable measurable_const)).inter
        (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_lt (hsc b).measurable (hsc aStar).measurable)
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext D; simp only [GoodTop, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  let BadCert : Set (Fin k → Fin p → ℝ) := {D | (D, u) ∉ rankOneGoodCertJoint p k δ0}
  have hBadCert_m : MeasurableSet BadCert :=
    measurable_prodMk_right (rankOneGoodCertJoint_measurableSet p k δ0).compl
  have hslice : ∀ (S : Finset (Fin k)) (Dpos : Fin S.card → Fin p → ℝ),
      Dpos ∈ GoodTop S → (∀ a : Fin S.card, Dpos a ∉ F) →
      condAtomsMeasure p Sᶜ.card F {Dneg | (splitCoordsEquiv S).symm (Dpos, Dneg) ∈ BadCert} ≤
        ENNReal.ofReal (ε / 4) := by
    intro S Dpos hGtop hDpos_notF
    obtain ⟨hm1, hmM, hgram, hDpos_unit, aStar, haStar_lo, haStar_hi, haStar_str⟩ := hGtop
    have hm_hi : (S.card : ℝ) ≤ (p : ℝ) ^ (1 - rankOneGamma / 2) := (by exact_mod_cast hmM : (S.card : ℝ) ≤ M).trans hM_le_r
    have hSp_lt : S.card < p := by
      have : (S.card : ℝ) < (p : ℝ) := by linarith [hm_hi, hP.hM_le_100]
      exact_mod_cast this
    have hSp : S.card ≤ p := Nat.le_of_lt hSp_lt
    let q : ℕ := p - S.card
    have hmq : S.card + q = p := Nat.add_sub_cancel' hSp
    have hcard_sum : S.card + Sᶜ.card = k := by simp [Fintype.card_fin]
    have hqn : q ≤ Sᶜ.card := by omega
    have hn_hi : (Sᶜ.card : ℝ) ≤ recConst * (p : ℝ) * L ^ 2 :=
      (by exact_mod_cast (by omega : Sᶜ.card ≤ k) : (Sᶜ.card : ℝ) ≤ k).trans hk_hi'
    let iStar : Fin k := S.orderEmbOfFin rfl aStar
    let cStar : ℝ := (u ⬝ᵥ Dpos aStar) ^ 2
    have hDpos_sc : ∀ a : Fin S.card, (u ⬝ᵥ Dpos a) ^ 2 ≤ cStar := fun a => by
      by_cases h : a = aStar
      · subst h; exact le_rfl
      · exact (haStar_str a h).le
    let Stop_pos : Matrix (Fin p) (Fin p) ℝ :=
      ∑ a ∈ (Finset.univ : Finset (Fin S.card)).erase aStar,
        ((u ⬝ᵥ Dpos aStar) ^ 2 - (u ⬝ᵥ Dpos a) ^ 2) • rankOneMat (dualBasisRows Dpos a)
    have hStop_eq : ∀ Dneg : Fin Sᶜ.card → Fin p → ℝ,
        topSlackOn ((splitCoordsEquiv S).symm (Dpos, Dneg)) G S iStar = Stop_pos := fun Dneg => by
      let D := (splitCoordsEquiv S).symm (Dpos, Dneg)
      have hD_pos : ∀ a : Fin S.card, D (S.orderEmbOfFin rfl a) = Dpos a := fun a =>
        (splitCoordsEquiv_fst S D a).symm.trans (congrFun (by simp [D] : (splitCoordsEquiv S D).1 = Dpos) a)
      unfold topSlackOn Stop_pos
      refine (Finset.sum_bij (fun (a : Fin S.card) _ => S.orderEmbOfFin rfl a)
        (fun a ha => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp ha).1 ((S.orderEmbOfFin rfl).injective h),
          Finset.orderEmbOfFin_mem S rfl a⟩)
        (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective h)
        (fun i hi => by
          have hiS := (Finset.mem_erase.mp hi).2
          let a := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
          have ha_eq : S.orderEmbOfFin rfl a = i := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiS⟩)
          exact ⟨a, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (by rw [← ha_eq, h]), Finset.mem_univ _⟩, ha_eq⟩)
        (fun a ha => ?_)).symm
      have hmem := Finset.orderEmbOfFin_mem S rfl a
      have hidx : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
        apply (S.orderIsoOfFin rfl).injective; rw [(S.orderIsoOfFin rfl).apply_symm_apply]; exact Subtype.ext rfl
      have hDpos_eq : (fun b : Fin S.card => D (S.orderEmbOfFin rfl b)) = Dpos := funext hD_pos
      change ((u ⬝ᵥ Dpos aStar) ^ 2 - (u ⬝ᵥ Dpos a) ^ 2) • rankOneMat (dualBasisRows Dpos a) =
        (atomScore D G iStar - atomScore D G (S.orderEmbOfFin rfl a)) • rankOneMat (dualVecsOn D S (S.orderEmbOfFin rfl a))
      simp only [dualVecsOn, hmem, ↓reduceDIte, hidx, atomScore, G, quadForm_rankOneMat_comm, iStar, hD_pos]
    have hStop_bd : ∀ d : Fin p → ℝ,
        0 ≤ d ⬝ᵥ Stop_pos.mulVec d ∧ d ⬝ᵥ Stop_pos.mulVec d ≤ (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec d) := fun d => by
      let D0 := (splitCoordsEquiv S).symm (Dpos, fun _ => 0)
      rw [← hStop_eq (fun _ => 0)]
      have hD0_pos : (fun a : Fin S.card => D0 (S.orderEmbOfFin rfl a)) = Dpos := funext fun a =>
        (splitCoordsEquiv_fst S D0 a).symm.trans (congrFun (by simp [D0] : (splitCoordsEquiv S D0).1 = Dpos) a)
      have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) haStar_lo
      have hgap_nn : ∀ i ∈ S, 0 ≤ atomScore D0 G iStar - atomScore D0 G i := fun i hi => by
        let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have ha_eq : S.orderEmbOfFin rfl a = i := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        have hDi : D0 i = Dpos a := by rw [← ha_eq]; exact congrFun hD0_pos a
        have hDiS : D0 iStar = Dpos aStar := congrFun hD0_pos aStar
        simp only [atomScore, G, quadForm_rankOneMat_comm, hDi, hDiS]
        linarith [hDpos_sc a]
      have hgap_le : ∀ i ∈ S, atomScore D0 G iStar - atomScore D0 G i ≤ cStar := fun i hi => by
        let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have ha_eq : S.orderEmbOfFin rfl a = i := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        have hDi : D0 i = Dpos a := by rw [← ha_eq]; exact congrFun hD0_pos a
        have hDiS : D0 iStar = Dpos aStar := congrFun hD0_pos aStar
        simp only [atomScore, G, quadForm_rankOneMat_comm, hDi, hDiS]; linarith [sq_nonneg (u ⬝ᵥ Dpos a)]
      have hbd := topSlackOn_quadForm_bounds (D := D0) (G := G) (S := S) (iStar := iStar)
        (by rwa [hD0_pos]) hcStar_pos hgap_nn hgap_le d
      rwa [hD0_pos] at hbd
    obtain ⟨GoodBulk, _, hGB_tail, hGB_ok⟩ :=
      rankOne_bulk_slice_bound hP hm1 hm_hi hmq hqn hn_hi hu hgram haStar_lo haStar_hi hDpos_sc hStop_bd
    have hF_ae : ∀ᵐ Dneg ∂(condAtomsMeasure p Sᶜ.card F), ∀ b : Fin Sᶜ.card, Dneg b ∈ F := by
      have : IsProbabilityMeasure (condSphereMeasure p F) := condSphereMeasure_isProbabilityMeasure hpτ_half
      rw [ae_all_iff]; intro b
      have hev := measurePreserving_eval (fun _ : Fin Sᶜ.card => condSphereMeasure p F) b
      have h0 : condSphereMeasure p F Fᶜ = 0 := by unfold condSphereMeasure ProbabilityTheory.cond; simp [Measure.restrict_apply hF_m.compl]
      change condAtomsMeasure p Sᶜ.card F (Function.eval b ⁻¹' Fᶜ) = 0
      unfold condAtomsMeasure; rw [hev.measure_preimage hF_m.compl.nullMeasurableSet, h0]
    have hsub_ae : condAtomsMeasure p Sᶜ.card F {Dneg | (splitCoordsEquiv S).symm (Dpos, Dneg) ∈ BadCert} ≤
        condAtomsMeasure p Sᶜ.card F GoodBulkᶜ := by
      refine measure_mono_ae ?_
      filter_upwards [hF_ae] with Dneg hDneg_F hBad
      by_contra hGB
      rw [Set.mem_compl_iff, not_not] at hGB
      obtain ⟨hDneg_ok, hGinvR, hR_lam, hR_u⟩ := hGB_ok Dneg hGB
      apply hBad
      simp only [rankOneGoodCertJoint, Set.mem_iUnion, Set.mem_ofPred_eq]
      let D := (splitCoordsEquiv S).symm (Dpos, Dneg)
      have h1 : (splitCoordsEquiv S D).1 = Dpos := by simp [D]
      have h2 : (splitCoordsEquiv S D).2 = Dneg := by simp [D]
      have hD_pos : ∀ a : Fin S.card, D (S.orderEmbOfFin rfl a) = Dpos a := fun a =>
        (splitCoordsEquiv_fst S D a).symm.trans (congrFun h1 a)
      have hD_neg : ∀ b : Fin Sᶜ.card, D (Sᶜ.orderEmbOfFin rfl b) = Dneg b := fun b =>
        (splitCoordsEquiv_snd S D b).symm.trans (congrFun h2 b)
      have hDa : D iStar = Dpos aStar := hD_pos aStar
      have hS_iff_D : ∀ i : Fin k, i ∈ S ↔ rankOneTau p ≤ (p : ℝ) * atomScore D G i := fun i => by
        by_cases hi : i ∈ S
        · simp only [hi, true_iff]
          let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
          have ha_eq : S.orderEmbOfFin rfl a = i := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
          have hDi : D i = Dpos a := by rw [← ha_eq]; exact hD_pos a
          have hnotF := hDpos_notF a
          simp only [F, rankOneBulkSet, Set.mem_ofPred_eq, not_lt] at hnotF
          rw [atomScore, quadForm_rankOneMat_comm, hDi]; exact hnotF
        · simp only [hi, false_iff, not_le]
          have hic := Finset.mem_compl.mpr hi
          let b := (Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩
          have hb_eq : Sᶜ.orderEmbOfFin rfl b = i := congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hic⟩)
          have hDi : D i = Dneg b := by rw [← hb_eq]; exact hD_neg b
          rw [atomScore, quadForm_rankOneMat_comm, hDi]; exact hDneg_F b
      have hstrict_S : ∀ j ∈ S, j ≠ iStar → atomScore D G j < atomScore D G iStar := fun j hj hne => by
        let b := (S.orderIsoOfFin rfl).symm ⟨j, hj⟩
        have hbj : S.orderEmbOfFin rfl b = j := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
        have hbne : b ≠ aStar := fun h => hne (by rw [← hbj, h])
        simp only [atomScore, G, quadForm_rankOneMat_comm, ← hbj, hD_pos b, hDa]
        exact haStar_str b hbne
      -- Prove `|u ⬝ᵥ (rankOneDualCert p k (D, u)).mulVec u| ≤ δ0 * (L / p)`
      have huTu_bd : |u ⬝ᵥ (rankOneDualCert p k (D, u)).mulVec u| ≤ δ0 * (L / (p : ℝ)) := by
        rw [rankOneDualCert_eq_on_active hS_iff_D (Finset.orderEmbOfFin_mem S rfl aStar) hstrict_S hSp]
        have hDpos_eq : (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) = Dpos := funext hD_pos
        have hDneg_eq : (fun b : Fin Sᶜ.card => D (Sᶜ.orderEmbOfFin rfl b)) = Dneg := funext hD_neg
        have hc_eq : atomScore D G iStar = cStar := by simp [atomScore, G, quadForm_rankOneMat_comm, hDa, cStar]
        rw [hDpos_eq, hDneg_eq, hc_eq, hStop_eq Dneg]
        let Q := orthComplementCols p q (perpProjMat Dpos)
        let Rbulk := rankOneRbulk u Stop_pos cStar Dpos Q Dneg
        have hdet := gramMat_isUnit_det hgram
        have hupar_norm : euclidNormSq ((topProjMat Dpos).mulVec u) ≤ 7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * L := by
          have hmp : (S.card : ℝ) / (p : ℝ) ≤ (p : ℝ) ^ (-(rankOneGamma / 2)) := by
            have h1' : (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(rankOneGamma / 2)) := by
              calc (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ)
                  = (p : ℝ) ^ (1 - rankOneGamma / 2) / (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (p : ℝ) ^ (1 - rankOneGamma / 2 - 1) := (Real.rpow_sub (by linarith) _ _).symm
                _ = (p : ℝ) ^ (-(rankOneGamma / 2)) := by congr 1; ring
            rw [← h1']; exact div_le_div_of_nonneg_right hm_hi (by linarith)
          have hsum : ∑ a : Fin S.card, (Dpos a ⬝ᵥ u) ^ 2 ≤ (S.card : ℝ) * cStar := by
            calc _ ≤ ∑ _a : Fin S.card, cStar := Finset.sum_le_sum fun a _ => by rw [dotProduct_comm]; exact hDpos_sc a
              _ = (S.card : ℝ) * cStar := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc euclidNormSq ((topProjMat Dpos).mulVec u)
              ≤ (4 / 3 : ℝ) * ((S.card : ℝ) * cStar) := (topProjMat_u_normSq_le hgram u).trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
            _ ≤ (4 / 3 : ℝ) * ((S.card : ℝ) * (5 * L / (p : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haStar_hi (Nat.cast_nonneg _)) (by norm_num)
            _ = (20 / 3 : ℝ) * ((S.card : ℝ) / (p : ℝ)) * L := by ring
            _ ≤ 7 * (p : ℝ) ^ (-(rankOneGamma / 2)) * L := by
                have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmp (by norm_num : (0 : ℝ) ≤ 20 / 3)) hL_pos.le
                have hnn : 0 ≤ (p : ℝ) ^ (-(rankOneGamma / 2)) * L := by positivity
                linarith only [h1', hnn]
        have huperp_eq : euclidNormSq (Qᵀ.mulVec u) = 1 - euclidNormSq ((topProjMat Dpos).mulVec u) := by
          have := euclidNormSq_perp_eq_sub_top hmq hdet u; rwa [mem_unitSphere_iff.mp hu] at this
        have huperp_pos : 0 < euclidNormSq (Qᵀ.mulVec u) := by linarith [hupar_norm, hP.hupar_c12, hP.hδ0_le]
        have hQ_ne : Qᵀ.mulVec u ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt huperp_pos)
        have hQu_eq : Qᵀ.mulVec u = euclidNorm (Qᵀ.mulVec u) • projUnit Q u := by
          unfold projUnit; rw [unitNormalize_of_ne_zero hQ_ne, smul_smul,
            mul_inv_cancel₀ (ne_of_gt (euclidNorm_pos_of_ne_zero hQ_ne)), one_smul]
        have hquad_QR : u ⬝ᵥ (Q * Rbulk * Qᵀ).mulVec u =
            euclidNormSq (Qᵀ.mulVec u) * (projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u)) := by
          have h1 : u ⬝ᵥ (Q * Rbulk * Qᵀ).mulVec u = (Qᵀ.mulVec u) ⬝ᵥ Rbulk.mulVec (Qᵀ.mulVec u) := by
            calc u ⬝ᵥ (Q * Rbulk * Qᵀ).mulVec u = (u ᵥ* Q) ⬝ᵥ (Rbulk * Qᵀ).mulVec u := by
                  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
              _ = (Qᵀ.mulVec u) ⬝ᵥ Rbulk.mulVec (Qᵀ.mulVec u) := by rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
          rw [h1]; conv_lhs => rw [hQu_eq]
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, euclidNorm_sq]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hu, mul_one, hquad_QR]
        have hsplit : cStar - (u ⬝ᵥ Stop_pos.mulVec u + cStar * (euclidNormSq (Qᵀ.mulVec u) * (projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u)))) =
            cStar * (euclidNormSq ((topProjMat Dpos).mulVec u) -
              euclidNormSq (Qᵀ.mulVec u) * (projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u) - 1)) -
            u ⬝ᵥ Stop_pos.mulVec u := by rw [huperp_eq]; ring
        rw [hsplit]
        have hSu := hStop_bd u
        have htri := abs_sub (cStar * (euclidNormSq ((topProjMat Dpos).mulVec u) -
          euclidNormSq (Qᵀ.mulVec u) * (projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u) - 1)))
          (u ⬝ᵥ Stop_pos.mulVec u)
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) haStar_lo), abs_of_nonneg hSu.1] at htri
        have htri2 := abs_sub (euclidNormSq ((topProjMat Dpos).mulVec u))
          (euclidNormSq (Qᵀ.mulVec u) * (projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u) - 1))
        rw [abs_of_nonneg (euclidNormSq_nonneg _), abs_mul, abs_of_nonneg (euclidNormSq_nonneg _)] at htri2
        have hup_le : euclidNormSq ((topProjMat Dpos).mulVec u) ≤ δ0 / 100 := hupar_norm.trans hP.hupar_c12
        have huperp_le1 : euclidNormSq (Qᵀ.mulVec u) ≤ 1 := by linarith [euclidNormSq_nonneg ((topProjMat Dpos).mulVec u)]
        have hR_term : euclidNormSq (Qᵀ.mulVec u) * |projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u) - 1| ≤ δ0 / 10 :=
          (mul_le_mul huperp_le1 hR_u (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hc_nn : 0 ≤ cStar := le_trans (by positivity) haStar_lo
        have hmain_le : cStar * |euclidNormSq ((topProjMat Dpos).mulVec u) -
            euclidNormSq (Qᵀ.mulVec u) * (projUnit Q u ⬝ᵥ Rbulk.mulVec (projUnit Q u) - 1)| ≤ cStar * (0.11 * δ0) :=
          mul_le_mul_of_nonneg_left (htri2.trans (by linarith only [hup_le, hR_term])) hc_nn
        have hSu_le : u ⬝ᵥ Stop_pos.mulVec u ≤ cStar * (0.02 * δ0) := by
          have h1 := hSu.2
          have h2 := mul_le_mul_of_nonneg_left hup_le (show 0 ≤ (4 / 3 : ℝ) * cStar by positivity)
          have h3 : 0 ≤ cStar * δ0 := mul_nonneg hc_nn hP.hδ0_pos.le
          linarith only [h1, h2, h3,
            show (4 / 3 : ℝ) * cStar * (δ0 / 100) = (4 / 300 : ℝ) * (cStar * δ0) by ring,
            show cStar * (0.02 * δ0) = 0.02 * (cStar * δ0) by ring]
        have htot : cStar * (0.11 * δ0) + cStar * (0.02 * δ0) ≤ δ0 * (L / (p : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right haStar_hi (show 0 ≤ 0.13 * δ0 by linarith [hP.hδ0_pos])
          have hnn : 0 ≤ δ0 * (L / (p : ℝ)) := by have := hP.hδ0_pos; positivity
          linarith only [h1, hnn,
            show cStar * (0.11 * δ0) + cStar * (0.02 * δ0) = cStar * (0.13 * δ0) by ring,
            show 5 * L / (p : ℝ) * (0.13 * δ0) = 0.65 * (δ0 * (L / (p : ℝ))) by ring]
        linarith only [htri, hmain_le, hSu_le, htot]
      refine ⟨S, aStar, hu, hS_iff_D, hm1, hSp_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, huTu_bd⟩
      · change opNorm (gramMat (splitCoordsEquiv S D).1 - 1) ≤ 1 / 4; rw [h1]; exact hgram
      · intro a; change (splitCoordsEquiv S D).1 a ∈ unitSphere p; rw [h1]; exact hDpos_unit a
      · change 1.5 * L / (p : ℝ) ≤ atomScore D G iStar; rw [atomScore, quadForm_rankOneMat_comm, hDa]; exact haStar_lo
      · change atomScore D G iStar ≤ 5 * L / (p : ℝ); rw [atomScore, quadForm_rankOneMat_comm, hDa]; exact haStar_hi
      · intro b hb
        change atomScore D G (S.orderEmbOfFin rfl b) < atomScore D G iStar
        simp only [atomScore, G, quadForm_rankOneMat_comm, hD_pos b, hDa]
        exact haStar_str b hb
      · intro b; change (splitCoordsEquiv S D).2 b ∈ unitSphere p ∧
          euclidNormSq ((topProjMat (splitCoordsEquiv S D).1).mulVec ((splitCoordsEquiv S D).2 b)) < 1
        rw [h1, h2]; exact hDneg_ok b
      · change gramSqMat (fun b => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1)) ((splitCoordsEquiv S D).2 b)) *
          (gramSqMat (fun b => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1)) ((splitCoordsEquiv S D).2 b)))⁻¹ = 1
        rw [h1, h2]; exact hGinvR
      · change (1 / 4 : ℝ) ≤ lambdaMin (rankOneRbulk u (topSlackOn D G S iStar) (atomScore D G iStar)
          (splitCoordsEquiv S D).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1)) (splitCoordsEquiv S D).2)
        have hc_eq : atomScore D G iStar = cStar := by simp [atomScore, G, quadForm_rankOneMat_comm, hDa, cStar]
        rw [h1, h2, hStop_eq Dneg, hc_eq]; exact hR_lam
    exact hsub_ae.trans hGB_tail
  -- Combine `BadCard ∪ BadGram ∪ NullSph ∪ (BadCert ∩ GoodTopEvent)`
  let GoodTopEvent : Set (Fin k → Fin p → ℝ) :=
    {D | ∃ S : Finset (Fin k), (∀ i, i ∈ S ↔ D i ∉ F) ∧ (splitCoordsEquiv S D).1 ∈ GoodTop S}
  let NullSph : Set (Fin k → Fin p → ℝ) := {D | ¬ ∀ i : Fin k, D i ∈ unitSphere p}
  have hsub_all : BadCert ∩ GoodScoreU ⊆ BadCard ∪ BadGram ∪ NullSph ∪ (BadCert ∩ GoodTopEvent) := by
    intro D ⟨hBad, hlo, hhi, hdist⟩
    by_cases hcard : D ∈ BadCard
    · exact Or.inl (Or.inl (Or.inl hcard))
    by_cases hgram : D ∈ BadGram
    · exact Or.inl (Or.inl (Or.inr hgram))
    by_cases hsph : D ∈ NullSph
    · exact Or.inl (Or.inr hsph)
    refine Or.inr ⟨hBad, ?_⟩
    have hD_unit : ∀ i : Fin k, D i ∈ unitSphere p := by by_contra h; exact hsph h
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => rankOneTau p ≤ (p : ℝ) * atomScore D G i
    have hS_iff : ∀ i : Fin k, i ∈ S ↔ D i ∉ F := by
      intro i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [F, G, rankOneBulkSet, atomScore, quadForm_rankOneMat_comm]
    have hSM : S.card ≤ M := not_lt.mp hcard
    have hgram_le : opNorm (gramMat (splitCoordsEquiv S D).1 - 1) ≤ 1 / 4 := by
      have hnot : ¬ (S.card ≤ M ∧ (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)) := hgram
      push Not at hnot
      rw [show (splitCoordsEquiv S D).1 = fun a => D (S.orderEmbOfFin rfl a) from funext (splitCoordsEquiv_fst S D)]
      exact hnot hSM
    obtain ⟨iStar, hiStar_eq⟩ := sMax_exists_attained hk1 D G
    have htau_lt : rankOneTau p < 1.5 * L := by unfold rankOneTau; linarith
    have hiStar_S : iStar ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hiStar_eq]; linarith
    have hm1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨iStar, hiStar_S⟩
    let aStar : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨iStar, hiStar_S⟩
    have haStar_eq : S.orderEmbOfFin rfl aStar = iStar := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨iStar, hiStar_S⟩)
    refine ⟨S, hS_iff, hm1, hSM, hgram_le, fun a => hD_unit _, aStar, ?_, ?_, ?_⟩
    · rw [splitCoordsEquiv_fst, haStar_eq, ← quadForm_rankOneMat_comm]
      change 1.5 * L / (p : ℝ) ≤ atomScore D G iStar
      rw [hiStar_eq, div_le_iff₀ (by linarith)]; linarith
    · rw [splitCoordsEquiv_fst, haStar_eq, ← quadForm_rankOneMat_comm]
      change atomScore D G iStar ≤ 5 * L / (p : ℝ)
      rw [hiStar_eq, le_div_iff₀ (by linarith)]; linarith
    · intro b hb
      have hne : S.orderEmbOfFin rfl b ≠ iStar := fun h => hb ((S.orderEmbOfFin rfl).injective (h.trans haStar_eq.symm))
      have hle : atomScore D G (S.orderEmbOfFin rfl b) ≤ atomScore D G iStar := by
        rw [hiStar_eq]; exact atomScore_le_sMax D G _
      have hlt := lt_of_le_of_ne hle (hdist _ _ hne)
      rw [splitCoordsEquiv_fst, splitCoordsEquiv_fst, haStar_eq, ← quadForm_rankOneMat_comm, ← quadForm_rankOneMat_comm]
      exact hlt
  have hNull_zero : atomsMeasure p k NullSph = 0 := ae_iff.mp (atomsMeasure_ae_mem_unitSphere hp0)
  have hSlice_le : atomsMeasure p k (BadCert ∩ GoodTopEvent) ≤ ENNReal.ofReal (ε / 4) :=
    atomsMeasure_bad_of_split_slice hF_m hF0 GoodTop hGoodTop_m hBadCert_m hslice
  calc atomsMeasure p k (BadCert ∩ GoodScoreU)
      ≤ atomsMeasure p k (BadCard ∪ BadGram ∪ NullSph ∪ (BadCert ∩ GoodTopEvent)) := measure_mono hsub_all
    _ ≤ atomsMeasure p k BadCard + atomsMeasure p k BadGram + atomsMeasure p k NullSph +
          atomsMeasure p k (BadCert ∩ GoodTopEvent) := by
        have h1 := measure_union_le (μ := atomsMeasure p k) (BadCard ∪ BadGram ∪ NullSph) (BadCert ∩ GoodTopEvent)
        have h2 := measure_union_le (μ := atomsMeasure p k) (BadCard ∪ BadGram) NullSph
        have h3 := measure_union_le (μ := atomsMeasure p k) BadCard BadGram
        exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal ((p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2)) +
        ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * L))) + 0 + ENNReal.ofReal (ε / 4) := by
        rw [hNull_zero]; exact add_le_add (add_le_add (add_le_add hBadCard_le hBadGram_le) le_rfl) hSlice_le
    _ = ENNReal.ofReal (((p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2) +
          (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * L)))) + ε / 4) := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by
            have h1 := hP.hprob_top
            have hnn : 0 ≤ (p : ℝ) * L ^ 2 * (Real.sqrt 5 * (p : ℝ) ^ (-rankOneGamma)) / (p : ℝ) ^ (1 - rankOneGamma / 2) +
                Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * L)) := by positivity
            linarith)]
    _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by linarith only [hP.hprob_top])

/-- **Section 5 + Lemma 5.1 main uniform theorem.** For each `ε > 0` and `δ0 > 0`,
    for all sufficiently large `p` and uniformly over `k ∈ recoveryRange .rankOne p`,
    with probability at least `1 - ε`, Program (13) uniquely recovers the top atom, the explicit
    measurable `rankOneDualCert p k (D, u)` is a valid dual certificate, and
    `|uᵀ T u| ≤ δ0 * (log p / p)`. -/
theorem jointRankOneMeasure_recovery_and_cert_uniform :
    ∀ ε δ0 : ℝ, 0 < ε → 0 < δ0 → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ k ∈ recoveryRange .rankOne p,
      jointRankOneMeasure p k {x | ¬ (UniquelyRecoversTop x.1 (rankOneMat x.2) ∧
        IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p k x) ∧
        |x.2 ⬝ᵥ (rankOneDualCert p k x).mulVec x.2| ≤ δ0 * (Real.log (p : ℝ) / (p : ℝ)))} ≤
        ENNReal.ofReal ε := by
  intro ε δ0_raw hε hδ0_raw
  let δ0 : ℝ := min δ0_raw (1 / 4)
  have hδ0_pos : 0 < δ0 := lt_min hδ0_raw (by norm_num)
  have hδ0_le : δ0 ≤ 1 / 4 := min_le_right _ _
  have hδ0_raw_le : δ0 ≤ δ0_raw := min_le_left _ _
  obtain ⟨p₁, hp₁⟩ := atomsMeasure_step51_uniform (ε / 2) (half_pos hε)
  have hev := eventually_rankOneSliceParams hε hδ0_pos hδ0_le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨p₂, hp₂⟩ := hev
  refine ⟨max p₁ p₂, fun p hp k hk => ?_⟩
  have hP := hp₂ p (le_of_max_le_right hp)
  have hp0 : 0 < p := by have := hP.hp; omega
  have hStep51_e0 := hp₁ p (le_of_max_le_left hp) hp0 k hk
  -- Measurable orthogonally invariant Step 5.1 event on `(D, u)`
  let Good51 : Set ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | x.2 ∈ unitSphere p ∧
      1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax x.1 (rankOneMat x.2) ∧
      (p : ℝ) * sMax x.1 (rankOneMat x.2) ≤ 5 * Real.log (p : ℝ) ∧
      ∀ i j : Fin k, i ≠ j → atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j}
  have hGood51_m : MeasurableSet Good51 := by
    let Ω := (Fin k → Fin p → ℝ) × (Fin p → ℝ)
    have hsc : ∀ i : Fin k, Continuous (fun x : Ω => atomScore x.1 (rankOneMat x.2) i) := fun i => by
      have hrew : (fun x : Ω => atomScore x.1 (rankOneMat x.2) i) = fun x => (x.2 ⬝ᵥ x.1 i) ^ 2 := by
        funext x; exact quadForm_rankOneMat_comm x.2 (x.1 i)
      rw [hrew]; exact (continuous_snd.dotProduct ((continuous_apply i).comp continuous_fst)).pow 2
    have hsmax_m : Measurable (fun x : Ω => sMax x.1 (rankOneMat x.2)) := Measurable.iSup fun i => (hsc i).measurable
    have h1 : MeasurableSet {x : Ω | x.2 ∈ unitSphere p} := ((euclidNorm_continuous p).measurable.comp measurable_snd) (measurableSet_singleton 1)
    have h2 : MeasurableSet {x : Ω | 1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax x.1 (rankOneMat x.2)} :=
      measurableSet_le measurable_const (measurable_const.mul hsmax_m)
    have h3 : MeasurableSet {x : Ω | (p : ℝ) * sMax x.1 (rankOneMat x.2) ≤ 5 * Real.log (p : ℝ)} :=
      measurableSet_le (measurable_const.mul hsmax_m) measurable_const
    have h4 : MeasurableSet {x : Ω | ∀ i j : Fin k, i ≠ j → atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j} := by
      have heq : {x : Ω | ∀ i j : Fin k, i ≠ j → atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j} =
          ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≠ j), {x : Ω | atomScore x.1 (rankOneMat x.2) i = atomScore x.1 (rankOneMat x.2) j}ᶜ := by
        ext x; simp
      rw [heq]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (hsc i).measurable (hsc j).measurable).compl
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext x; simp only [Good51, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hStep51_joint : jointRankOneMeasure p k Good51ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    have hrot : ∀ (O : Matrix (Fin p) (Fin p) ℝ), Oᵀ * O = 1 →
        ∀ (D : Fin k → Fin p → ℝ) (u : Fin p → ℝ), ((fun i => O.mulVec (D i)), O.mulVec u) ∈ Good51ᶜ ↔ (D, u) ∈ Good51ᶜ := by
      intro O hO D u
      have hdot : ∀ a b : Fin p → ℝ, O.mulVec a ⬝ᵥ O.mulVec b = a ⬝ᵥ b := fun a b => by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
      have hu_eq : O.mulVec u ∈ unitSphere p ↔ u ∈ unitSphere p := by
        simp only [mem_unitSphere_iff, euclidNormSq_eq_dotProduct, hdot]
      have hsc_eq : ∀ i, atomScore (fun j => O.mulVec (D j)) (rankOneMat (O.mulVec u)) i = atomScore D (rankOneMat u) i := fun i => by
        simp only [atomScore, quadForm_rankOneMat_comm, hdot]
      have hsmax_eq : sMax (fun j => O.mulVec (D j)) (rankOneMat (O.mulVec u)) = sMax D (rankOneMat u) := by
        unfold sMax; simp_rw [hsc_eq]
      simp only [Set.mem_compl_iff, Good51, Set.mem_ofPred_eq, hu_eq, hsc_eq, hsmax_eq]
    rw [jointRankOneMeasure_rot_invariant hp0 hGood51_m.compl hrot]
    have he0 : Pi.single ⟨0, hp0⟩ (1 : ℝ) ∈ unitSphere p := piSingle_one_mem_unitSphere ⟨0, hp0⟩
    have heq : {D : Fin k → Fin p → ℝ | (D, Pi.single ⟨0, hp0⟩ 1) ∈ Good51ᶜ} =
        {D | ¬ (1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ∧
          (p : ℝ) * sMax D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) ≤ 5 * Real.log (p : ℝ) ∧
          ∀ i j : Fin k, i ≠ j → atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) i ≠
            atomScore D (rankOneMat (Pi.single ⟨0, hp0⟩ 1)) j)} := by
      ext D; simp [Good51, he0]
    rw [heq]; exact hStep51_e0
  have hsub : {x : (Fin k → Fin p → ℝ) × (Fin p → ℝ) | ¬ (UniquelyRecoversTop x.1 (rankOneMat x.2) ∧
      IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p k x) ∧
      |x.2 ⬝ᵥ (rankOneDualCert p k x).mulVec x.2| ≤ δ0_raw * (Real.log (p : ℝ) / (p : ℝ)))} ⊆
      Good51ᶜ ∪ ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51) := by
    intro x hx
    by_cases h51 : x ∈ Good51
    · refine Or.inr ⟨?_, h51⟩
      intro hgood
      have ⟨h1, h2, h3⟩ := rankOneGoodCertJoint_implies (by have := hP.hp; omega) hgood
      have hL_nn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by have := hP.hL_big; positivity
      exact hx ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hδ0_raw_le hL_nn)⟩
    · exact Or.inl h51
  have hslice_int : jointRankOneMeasure p k ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51) ≤ ENNReal.ofReal (ε / 2) := by
    unfold jointRankOneMeasure
    rw [Measure.prod_apply_symm ((rankOneGoodCertJoint_measurableSet p k δ0).compl.inter hGood51_m)]
    calc ∫⁻ u, atomsMeasure p k ((fun D => (D, u)) ⁻¹' ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51)) ∂(sphereMeasure p)
        ≤ ∫⁻ _u, ENNReal.ofReal (ε / 2) ∂(sphereMeasure p) := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ unitSphere p
          · have heq : ((fun D : Fin k → Fin p → ℝ => (D, u)) ⁻¹' ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51)) =
                {D : Fin k → Fin p → ℝ | (D, u) ∉ rankOneGoodCertJoint p k δ0} ∩
                {D : Fin k → Fin p → ℝ | 1.5 * Real.log (p : ℝ) ≤ (p : ℝ) * sMax D (rankOneMat u) ∧
                  (p : ℝ) * sMax D (rankOneMat u) ≤ 5 * Real.log (p : ℝ) ∧
                  ∀ i j : Fin k, i ≠ j → atomScore D (rankOneMat u) i ≠ atomScore D (rankOneMat u) j} := by
              ext D; simp [Good51, hu]
            rw [heq]; exact atomsMeasure_rankOne_fixedU_bad_le hP hk hu
          · have hempty : ((fun D : Fin k → Fin p → ℝ => (D, u)) ⁻¹' ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51)) = ∅ := by
              ext D; simp [Good51, hu]
            rw [hempty, measure_empty]; exact bot_le
      _ = ENNReal.ofReal (ε / 2) := by rw [lintegral_const, measure_univ, mul_one]
  calc jointRankOneMeasure p k _
      ≤ jointRankOneMeasure p k (Good51ᶜ ∪ ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51)) := measure_mono hsub
    _ ≤ jointRankOneMeasure p k Good51ᶜ + jointRankOneMeasure p k ((rankOneGoodCertJoint p k δ0)ᶜ ∩ Good51) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hStep51_joint hslice_int
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **C3 (.rankOne):** Part 1 unique recovery for the rank-one objective law. -/
theorem part1_unique_recovery_rankOne :
    ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange .rankOne p).Nonempty) ∧
      Tendsto (fun p : ℕ => ⨅ k : recoveryRange .rankOne p, probU .rankOne p k) atTop (𝓝 1) ∧
      ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange .rankOne p) →
        Tendsto (fun p => probU .rankOne p (kseq p)) atTop (𝓝 1) := by
  refine part1_of_uniform_bound .rankOne fun ε hε => ?_
  obtain ⟨p₀, hp₀⟩ := jointRankOneMeasure_recovery_and_cert_uniform ε (1 / 4) hε (by norm_num)
  refine ⟨p₀, fun p hp k hk => ?_⟩
  have hbad := hp₀ p hp k hk
  let Egood : Set ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) := {x | UniquelyRecoversTop x.1 (rankOneMat x.2)}
  have hsub : Egoodᶜ ⊆ {x | ¬ (UniquelyRecoversTop x.1 (rankOneMat x.2) ∧
      IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p k x) ∧
      |x.2 ⬝ᵥ (rankOneDualCert p k x).mulVec x.2| ≤ (1 / 4 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)))} := by
    intro x hx h; exact hx h.1
  have hcomp : jointRankOneMeasure p k Egoodᶜ ≤ ENNReal.ofReal ε := (measure_mono hsub).trans hbad
  have h1 : (1 : ENNReal) ≤ jointRankOneMeasure p k Egood + jointRankOneMeasure p k Egoodᶜ := by
    rw [← measure_univ (μ := jointRankOneMeasure p k)]
    exact (measure_mono (by intro x _; exact em (x ∈ Egood))).trans (measure_union_le _ _)
  have h1r : (1 : ℝ) ≤ (jointRankOneMeasure p k Egood).toReal + (jointRankOneMeasure p k Egoodᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this; exact this
  have hcr : (jointRankOneMeasure p k Egoodᶜ).toReal ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp).trans_eq (ENNReal.toReal_ofReal hε.le)
  change 1 - ε ≤ (jointRankOneMeasure p k Egood).toReal; linarith

/-- **C12** (Dual statements, `a = 2`). For `p < k ≤ c_2 p (log p)²`,
    `p uᵀ Π_W(uuᵀ) u = 2k/p + k/(p+k) + o_Pr(1)`, and a measurable matrix `T(D, u)` satisfies
    the dual certificate conditions with probability tending to one and `uᵀ T u = o_Pr((log p)/p)`. -/
theorem dual_rankOne_estimates (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .rankOne p) :
    TendstoZeroInProb (fun p => jointRankOneMeasure p (kseq p)) (fun p x =>
      (p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) -
        2 * (kseq p : ℝ) / (p : ℝ) - (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ))) ∧
    ∃ T : (p : ℕ) → (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ,
      (∀ p, Measurable (T p)) ∧
      Tendsto (fun p => (jointRankOneMeasure p (kseq p)
        {x | IsDualCertificate x.1 (rankOneMat x.2) (T p x)}).toReal) atTop (𝓝 1) ∧
      TendstoZeroInProb (fun p => jointRankOneMeasure p (kseq p)) (fun p x =>
        (x.2 ⬝ᵥ (T p x).mulVec x.2) / (Real.log (p : ℝ) / (p : ℝ))) := by
  refine ⟨dual_rankOne_proj_estimate kseq hk, fun p => rankOneDualCert p (kseq p),
    fun p => rankOneDualCert_measurable p (kseq p), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨p₀, hp₀⟩ := jointRankOneMeasure_recovery_and_cert_uniform (ε / 2) (1 / 4) (half_pos hε) (by norm_num)
    rw [Filter.eventually_atTop] at hk; obtain ⟨p₁, hp₁⟩ := hk
    refine ⟨max p₀ p₁, fun p hp => ?_⟩
    have hbad := hp₀ p (le_of_max_le_left hp) (kseq p) (hp₁ p (le_of_max_le_right hp))
    let Egood : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) :=
      {x | IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p (kseq p) x)}
    have hsub : Egoodᶜ ⊆ {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) |
        ¬ (UniquelyRecoversTop x.1 (rankOneMat x.2) ∧
          IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p (kseq p) x) ∧
          |x.2 ⬝ᵥ (rankOneDualCert p (kseq p) x).mulVec x.2| ≤ (1 / 4 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)))} :=
      fun x hx h => hx h.2.1
    have hcomp : jointRankOneMeasure p (kseq p) Egoodᶜ ≤ ENNReal.ofReal (ε / 2) := (measure_mono hsub).trans hbad
    have h1 : (1 : ENNReal) ≤ jointRankOneMeasure p (kseq p) Egood + jointRankOneMeasure p (kseq p) Egoodᶜ := by
      rw [← measure_univ (μ := jointRankOneMeasure p (kseq p))]
      exact (measure_mono (by intro x _; exact em (x ∈ Egood))).trans (measure_union_le _ _)
    have h1r : (1 : ℝ) ≤ (jointRankOneMeasure p (kseq p) Egood).toReal + (jointRankOneMeasure p (kseq p) Egoodᶜ).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this; exact this
    have hcr : (jointRankOneMeasure p (kseq p) Egoodᶜ).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hle1 : (jointRankOneMeasure p (kseq p) Egood).toReal ≤ 1 := by
      calc _ ≤ (jointRankOneMeasure p (kseq p) Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp [measure_univ]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · intro δ hδ
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨p₀, hp₀⟩ := jointRankOneMeasure_recovery_and_cert_uniform (ε / 2) (δ / 2) (half_pos hε) (half_pos hδ)
    rw [Filter.eventually_atTop] at hk; obtain ⟨p₁, hp₁⟩ := hk
    refine ⟨max (max p₀ p₁) 4, fun p hp => ?_⟩
    have hbad := hp₀ p (le_trans (le_max_left _ _) (le_of_max_le_left hp)) (kseq p)
      (hp₁ p (le_trans (le_max_right _ _) (le_of_max_le_left hp)))
    have hp4 : 4 ≤ p := le_of_max_le_right hp
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp4
    have hLp_pos : 0 < Real.log (p : ℝ) / (p : ℝ) := div_pos (Real.log_pos (by linarith)) (by linarith)
    have hsub : {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) |
        δ ≤ |(x.2 ⬝ᵥ (rankOneDualCert p (kseq p) x).mulVec x.2) / (Real.log (p : ℝ) / (p : ℝ))|} ⊆
        {x | ¬ (UniquelyRecoversTop x.1 (rankOneMat x.2) ∧
          IsDualCertificate x.1 (rankOneMat x.2) (rankOneDualCert p (kseq p) x) ∧
          |x.2 ⬝ᵥ (rankOneDualCert p (kseq p) x).mulVec x.2| ≤ (δ / 2) * (Real.log (p : ℝ) / (p : ℝ)))} := by
      intro x hx hgood
      have h1 : δ ≤ |x.2 ⬝ᵥ (rankOneDualCert p (kseq p) x).mulVec x.2| / (Real.log (p : ℝ) / (p : ℝ)) := by
        simpa [abs_div, abs_of_pos hLp_pos] using hx
      have h2 := (le_div_iff₀ hLp_pos).mp h1
      have h3 := hgood.2.2
      nlinarith only [h2, h3, hδ, hLp_pos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : (jointRankOneMeasure p (kseq p) _).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hbad)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    linarith

/-- **C10 (.rankOne):** Existence of a dual certificate with probability tending to one. -/
theorem dual_certificate_exists_rankOne (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .rankOne p) :
    Tendsto (fun p => lawProb .rankOne p (kseq p) HasDualCertificate) atTop (𝓝 1) := by
  obtain ⟨_, T, _, hT, _⟩ := dual_rankOne_estimates kseq hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hT tendsto_const_nhds (fun p => ?_) (fun p => ?_)
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ⟨T p x, hx⟩)
  · exact lawProb_le_one .rankOne p (kseq p) HasDualCertificate

end OverICARecoveryThreshold
