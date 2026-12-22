/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GaussianBulkSlice
public import OverICARecoveryThreshold.Corollaries

/-!
# Section 4: Uniform recovery and measurable dual certificate for the Gaussian law

Completes Section 4 of `evidence/proof.md`:
1. Gaussian tail parameter bounds (`gauss_tail_params`) for `p_τ`, `p_τ'`, and `Pr_cond(|h| > 5)`.
2. Conditional bulk slice bound (`gauss_bulk_slice_bound`) combining Lemma 3.3, Lemma 3.4,
   Lemma 3.5, `pi_mean_chebyshev`, and `GaussianBulkSlice`.
3. Explicit measurable dual certificate `gaussDualCert` and `gaussDualCert_measurable`.
4. Uniform joint recovery and dual-certificate theorem `jointGaussMeasure_recovery_and_cert_uniform`,
   yielding Part 1 (**C3**) and the measurable dual certificate (**C10**) for `.gaussian`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Gaussian tail parameters for `F_G = {d : dᵀ Ĝ d < τ₁(p)}` -/

/-- For `G ∈ GoodGaussObj p` and `p` large enough, bounds `p_τ`, `p_τ'`, and `Pr_cond(|c/c_*| > 5)`. -/
lemma gauss_tail_params {p : ℕ} (hp : 64 ≤ p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    (hp_log : 3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ))
    (hexp_tau : Real.exp (-(p : ℝ) / 2048) ≤ (p : ℝ) ^ (-gaussGamma))
    (hexp_h5 : Real.exp (-(p : ℝ) / 2048) ≤ (2 * (p : ℝ) ^ 4)⁻¹)
    (hpτ_half : 4 * (p : ℝ) ^ (-gaussGamma) ≤ 1 / 2) :
    let F := gaussBulkSet p G
    let pτ := 1 - (sphereMeasure p F).toReal
    let pτ' := (sphereMeasure p {d : Fin p → ℝ | gaussTau p ≤ |d ⬝ᵥ (normG G).mulVec d|}).toReal
    pτ ≤ 2 * (p : ℝ) ^ (-gaussGamma) ∧
    pτ ≤ 1 / 2 ∧
    pτ' ≤ 4 * (p : ℝ) ^ (-gaussGamma) ∧
    ∀ {cStar : ℝ}, 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ cStar →
      condSphereMeasure p F {d : Fin p → ℝ | 5 < |-(d ⬝ᵥ (normG G).mulVec d) / cStar|} ≤
        ENNReal.ofReal (8 / (p : ℝ) ^ 4) := by
  intro F pτ pτ'
  have hp0 : 0 < p := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (p : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  obtain ⟨_, _, _, hopG, hfrobG⟩ := goodGaussObj_props (by omega) hG
  have hH_herm : (normG G).IsHermitian := normG_isHermitian G
  have hH_tr : (normG G).trace = 0 := normG_trace hp0 G
  have hneg_herm : (-normG G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg]; congr 1
  have hneg_tr : (-normG G).trace = 0 := by rw [Matrix.trace_neg, hH_tr, neg_zero]
  have hneg_frob : frobNormSq (-normG G) = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
    unfold frobNormSq frobInner
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact hfrobG
  have hneg_op : opNorm (-normG G) ≤ 10 * Real.sqrt (p : ℝ) := by
    have heq : opNorm (-normG G) = opNorm (normG G) := by
      unfold opNorm; congr 1; ext r
      constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
      · rw [Matrix.neg_mulVec, euclidNorm_neg]
      · rw [Matrix.neg_mulVec, euclidNorm_neg]
    rw [heq]; exact hopG
  -- Upper tail at `τ = √(log p) / 120`
  have htau_pos : 0 < gaussTau p := by unfold gaussTau; positivity
  have htau_hi : gaussTau p ≤ 5 * Real.sqrt (Real.log (p : ℝ)) := by
    unfold gaussTau; linarith
  have hexp_t : Real.exp (-(3 / 8 : ℝ) * (gaussTau p) ^ 2) = (p : ℝ) ^ (-gaussGamma) := by
    have h1 : -(3 / 8 : ℝ) * (gaussTau p) ^ 2 = Real.log (p : ℝ) * (-gaussGamma) := by
      unfold gaussTau gaussGamma
      rw [div_pow, Real.sq_sqrt hlog_pos.le]; ring
    rw [h1, Real.rpow_def_of_pos (by linarith)]
  have hup_pos : sphereMeasure p {d : Fin p → ℝ | gaussTau p ≤ d ⬝ᵥ (normG G).mulVec d} ≤
      ENNReal.ofReal (2 * (p : ℝ) ^ (-gaussGamma)) := by
    refine (spherical_quadForm_sharp_upper_tail (by omega) hH_herm hH_tr hfrobG hopG
      htau_pos htau_hi hp_log).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hexp_t]; linarith
  have hup_neg : sphereMeasure p {d : Fin p → ℝ | gaussTau p ≤ -(d ⬝ᵥ (normG G).mulVec d)} ≤
      ENNReal.ofReal (2 * (p : ℝ) ^ (-gaussGamma)) := by
    have hrew : {d : Fin p → ℝ | gaussTau p ≤ -(d ⬝ᵥ (normG G).mulVec d)} =
        {d : Fin p → ℝ | gaussTau p ≤ d ⬝ᵥ (-normG G).mulVec d} := by
      ext d; simp [Matrix.neg_mulVec]
    rw [hrew]
    refine (spherical_quadForm_sharp_upper_tail (by omega) hneg_herm hneg_tr hneg_frob hneg_op
      htau_pos htau_hi hp_log).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hexp_t]; linarith
  have hFc_eq : Fᶜ = {d : Fin p → ℝ | gaussTau p ≤ d ⬝ᵥ (normG G).mulVec d} := by
    ext d; simp [F, gaussBulkSet]
  have hpτ_eq : pτ = (sphereMeasure p Fᶜ).toReal := (sphereMeasure_compl_toReal (gaussBulkSet_measurableSet p G)).symm
  have hpτ_le : pτ ≤ 2 * (p : ℝ) ^ (-gaussGamma) := by
    rw [hpτ_eq, hFc_eq]
    calc (sphereMeasure p {d | gaussTau p ≤ d ⬝ᵥ (normG G).mulVec d}).toReal
        ≤ (ENNReal.ofReal (2 * (p : ℝ) ^ (-gaussGamma))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_pos
      _ = 2 * (p : ℝ) ^ (-gaussGamma) := ENNReal.toReal_ofReal (by positivity)
  have hpτ_le_half : pτ ≤ 1 / 2 := by
    have : 0 ≤ (p : ℝ) ^ (-gaussGamma) := Real.rpow_nonneg (by linarith) _
    linarith
  have hpτ'_le : pτ' ≤ 4 * (p : ℝ) ^ (-gaussGamma) := by
    have hsub : {d : Fin p → ℝ | gaussTau p ≤ |d ⬝ᵥ (normG G).mulVec d|} ⊆
        {d | gaussTau p ≤ d ⬝ᵥ (normG G).mulVec d} ∪
        {d | gaussTau p ≤ -(d ⬝ᵥ (normG G).mulVec d)} := by
      intro d hd; exact le_abs.mp (show gaussTau p ≤ |d ⬝ᵥ (normG G).mulVec d| from hd)
    have hm : sphereMeasure p {d | gaussTau p ≤ |d ⬝ᵥ (normG G).mulVec d|} ≤
        ENNReal.ofReal (4 * (p : ℝ) ^ (-gaussGamma)) := by
      calc sphereMeasure p _
          ≤ sphereMeasure p {d | gaussTau p ≤ d ⬝ᵥ (normG G).mulVec d} +
              sphereMeasure p {d | gaussTau p ≤ -(d ⬝ᵥ (normG G).mulVec d)} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (2 * (p : ℝ) ^ (-gaussGamma)) +
              ENNReal.ofReal (2 * (p : ℝ) ^ (-gaussGamma)) := add_le_add hup_pos hup_neg
        _ = ENNReal.ofReal (4 * (p : ℝ) ^ (-gaussGamma)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    calc pτ' ≤ (ENNReal.ofReal (4 * (p : ℝ) ^ (-gaussGamma))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      _ = 4 * (p : ℝ) ^ (-gaussGamma) := ENNReal.toReal_ofReal (by positivity)
  refine ⟨hpτ_le, hpτ_le_half, hpτ'_le, ?_⟩
  intro cStar hcStar
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hcStar
  let t5 : ℝ := 4.5 * Real.sqrt (Real.log (p : ℝ))
  have ht5_pos : 0 < t5 := by dsimp only [t5]; positivity
  have ht5_hi : t5 ≤ 5 * Real.sqrt (Real.log (p : ℝ)) := by dsimp only [t5]; linarith
  have hexp_t5 : Real.exp (-(3 / 8 : ℝ) * t5 ^ 2) ≤ (2 * (p : ℝ) ^ 4)⁻¹ := by
    have h1 : -(3 / 8 : ℝ) * t5 ^ 2 ≤ -(5 * Real.log (p : ℝ)) := by
      dsimp only [t5]; rw [mul_pow, Real.sq_sqrt hlog_pos.le]; nlinarith
    calc Real.exp (-(3 / 8 : ℝ) * t5 ^ 2)
        ≤ Real.exp (-(5 * Real.log (p : ℝ))) := Real.exp_le_exp.mpr h1
      _ = ((p : ℝ) ^ 5)⁻¹ := by
          rw [Real.exp_neg, show (5 : ℝ) * Real.log (p : ℝ) = ((5 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ (2 * (p : ℝ) ^ 4)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ p by linarith) 4])
  have h5_pos : sphereMeasure p {d | t5 ≤ d ⬝ᵥ (normG G).mulVec d} ≤
      ENNReal.ofReal (2 / (p : ℝ) ^ 4) := by
    refine (spherical_quadForm_sharp_upper_tail (by omega) hH_herm hH_tr hfrobG hopG
      ht5_pos ht5_hi hp_log).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : (2 * (p : ℝ) ^ 4)⁻¹ + (2 * (p : ℝ) ^ 4)⁻¹ = ((p : ℝ) ^ 4)⁻¹ := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (p : ℝ) ^ 4)]; ring
    calc Real.exp (-(3 / 8 : ℝ) * t5 ^ 2) + Real.exp (-(p : ℝ) / 2048)
        ≤ (2 * (p : ℝ) ^ 4)⁻¹ + (2 * (p : ℝ) ^ 4)⁻¹ := add_le_add hexp_t5 hexp_h5
      _ = ((p : ℝ) ^ 4)⁻¹ := hsum
      _ ≤ 2 / (p : ℝ) ^ 4 := by
          rw [div_eq_mul_inv]; linarith only [show (0 : ℝ) ≤ ((p : ℝ) ^ 4)⁻¹ by positivity]
  have h5_neg : sphereMeasure p {d | t5 ≤ -(d ⬝ᵥ (normG G).mulVec d)} ≤
      ENNReal.ofReal (2 / (p : ℝ) ^ 4) := by
    have hrew : {d : Fin p → ℝ | t5 ≤ -(d ⬝ᵥ (normG G).mulVec d)} =
        {d : Fin p → ℝ | t5 ≤ d ⬝ᵥ (-normG G).mulVec d} := by
      ext d; simp [Matrix.neg_mulVec]
    rw [hrew]
    refine (spherical_quadForm_sharp_upper_tail (by omega) hneg_herm hneg_tr hneg_frob hneg_op
      ht5_pos ht5_hi hp_log).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : (2 * (p : ℝ) ^ 4)⁻¹ + (2 * (p : ℝ) ^ 4)⁻¹ = ((p : ℝ) ^ 4)⁻¹ := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (p : ℝ) ^ 4)]; ring
    calc Real.exp (-(3 / 8 : ℝ) * t5 ^ 2) + Real.exp (-(p : ℝ) / 2048)
        ≤ (2 * (p : ℝ) ^ 4)⁻¹ + (2 * (p : ℝ) ^ 4)⁻¹ := add_le_add hexp_t5 hexp_h5
      _ = ((p : ℝ) ^ 4)⁻¹ := hsum
      _ ≤ 2 / (p : ℝ) ^ 4 := by
          rw [div_eq_mul_inv]; linarith only [show (0 : ℝ) ≤ ((p : ℝ) ^ 4)⁻¹ by positivity]
  have hsub5 : {d : Fin p → ℝ | 5 < |-(d ⬝ᵥ (normG G).mulVec d) / cStar|} ⊆
      {d | t5 ≤ d ⬝ᵥ (normG G).mulVec d} ∪ {d | t5 ≤ -(d ⬝ᵥ (normG G).mulVec d)} := by
    intro d hd
    have hd' : 5 < |-(d ⬝ᵥ (normG G).mulVec d) / cStar| := hd
    rw [abs_div, abs_neg, abs_of_pos hcStar_pos, lt_div_iff₀ hcStar_pos] at hd'
    have hle5 : t5 ≤ |d ⬝ᵥ (normG G).mulVec d| := by dsimp only [t5]; linarith
    exact le_abs.mp hle5
  have h1 := condSphereMeasure_le_two_mul (gaussBulkSet_measurableSet p G) hpτ_le_half
    {d : Fin p → ℝ | 5 < |-(d ⬝ᵥ (normG G).mulVec d) / cStar|}
  have h2 : sphereMeasure p {d : Fin p → ℝ | 5 < |-(d ⬝ᵥ (normG G).mulVec d) / cStar|} ≤
      ENNReal.ofReal (4 / (p : ℝ) ^ 4) := by
    calc sphereMeasure p _
        ≤ sphereMeasure p {d | t5 ≤ d ⬝ᵥ (normG G).mulVec d} +
            sphereMeasure p {d | t5 ≤ -(d ⬝ᵥ (normG G).mulVec d)} :=
          (measure_mono hsub5).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (2 / (p : ℝ) ^ 4) + ENNReal.ofReal (2 / (p : ℝ) ^ 4) :=
          add_le_add h5_pos h5_neg
      _ = ENNReal.ofReal (4 / (p : ℝ) ^ 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  calc condSphereMeasure p F _
      ≤ 2 * ENNReal.ofReal (4 / (p : ℝ) ^ 4) := h1.trans (mul_le_mul_right h2 2)
    _ = ENNReal.ofReal (8 / (p : ℝ) ^ 4) := by
        rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-! ## 2. Conditional bulk slice event and probability bound (Step 4.3) -/

/-- Uniform projection-norm bound on `n` bulk atoms onto an `m`-dimensional top subspace:
    `Pr_cond(∃ b, 10 m log p / p < ‖P_top d_b‖₂²) ≤ 2 √5 n m / p⁴`. -/
lemma condAtomsMeasure_topProj_tail {p m n : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hmp : m ≤ p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    condAtomsMeasure p n F
        {Dneg : Fin n → Fin p → ℝ |
          ∃ b : Fin n, 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) <
            euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) * (m : ℝ) / (p : ℝ) ^ 4) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  let Utop := orthComplementCols p m (topProjMat Dpos)
  obtain ⟨hUTU, _, hnorm_eq⟩ := topProjCols_props hmp hdet
  have hcol_sph : ∀ r : Fin m, (fun a : Fin p => Utop a r) ∈ unitSphere p := fun r => by
    rw [mem_unitSphere_iff]
    have h1 := congrFun (congrFun hUTU r) r
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, euclidNormSq, sq] using h1
  have hsub : {Dneg : Fin n → Fin p → ℝ |
        ∃ b : Fin n, 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) <
          euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))} ⊆
      ⋃ b : Fin n, ⋃ r : Fin m,
        {Dneg : Fin n → Fin p → ℝ |
          10 * Real.log (p : ℝ) ≤ (p : ℝ) * ((fun a => Utop a r) ⬝ᵥ Dneg b) ^ 2} := by
    intro Dneg ⟨b, hb⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hle : euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤
        10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
      rw [← hnorm_eq (Dneg b)]
      unfold euclidNormSq
      have hterm : ∀ r : Fin m, (Utopᵀ.mulVec (Dneg b) r) ^ 2 ≤ 10 * Real.log (p : ℝ) / (p : ℝ) := fun r => by
        have hdot : Utopᵀ.mulVec (Dneg b) r = (fun a => Utop a r) ⬝ᵥ Dneg b := rfl
        rw [hdot, le_div_iff₀ hpR, mul_comm]
        exact (hnot b r).le
      calc ∑ r : Fin m, (Utopᵀ.mulVec (Dneg b) r) ^ 2
          ≤ ∑ _r : Fin m, (10 * Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun r _ => hterm r
        _ = (m : ℝ) * (10 * Real.log (p : ℝ) / (p : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by ring
    linarith
  have hsingle : ∀ (b : Fin n) (r : Fin m),
      condAtomsMeasure p n F {Dneg : Fin n → Fin p → ℝ |
        10 * Real.log (p : ℝ) ≤ (p : ℝ) * ((fun a => Utop a r) ⬝ᵥ Dneg b) ^ 2} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
    intro b r
    have : IsProbabilityMeasure (condSphereMeasure p F) :=
      condSphereMeasure_isProbabilityMeasure hpτ
    have hev := measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) b
    let A : Set (Fin p → ℝ) := {d | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * ((fun a => Utop a r) ⬝ᵥ d) ^ 2}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const
        (measurable_const.mul (((continuous_const.dotProduct continuous_id).pow 2).measurable))
    have hpre : {Dneg : Fin n → Fin p → ℝ |
        10 * Real.log (p : ℝ) ≤ (p : ℝ) * ((fun a => Utop a r) ⬝ᵥ Dneg b) ^ 2} =
        Function.eval b ⁻¹' A := rfl
    rw [hpre]
    unfold condAtomsMeasure
    rw [hev.measure_preimage hA_meas.nullMeasurableSet]
    have h1 := condSphereMeasure_le_two_mul hF hpτ A
    have ht := spherical_coord_sq_tail hp0 (hcol_sph r) (t := 10 * Real.log (p : ℝ)) (by positivity)
    have hexp : Real.exp (-2 * (10 * Real.log (p : ℝ)) / 5) = ((p : ℝ) ^ 4)⁻¹ := by
      rw [show -2 * (10 * Real.log (p : ℝ)) / 5 = -((4 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpR]
    rw [hexp] at ht
    calc condSphereMeasure p F A ≤ 2 * sphereMeasure p A := h1
      _ ≤ 2 * ENNReal.ofReal (Real.sqrt 5 * ((p : ℝ) ^ 4)⁻¹) := mul_le_mul_right ht 2
      _ = ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  calc condAtomsMeasure p n F _
      ≤ condAtomsMeasure p n F (⋃ b : Fin n, ⋃ r : Fin m,
          {Dneg | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * ((fun a => Utop a r) ⬝ᵥ Dneg b) ^ 2}) :=
          measure_mono hsub
    _ ≤ ∑ b : Fin n, ∑ r : Fin m,
          condAtomsMeasure p n F {Dneg | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * ((fun a => Utop a r) ⬝ᵥ Dneg b) ^ 2} :=
          (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _b : Fin n, ∑ _r : Fin m, ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun r _ => hsingle b r
    _ = ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) * (m : ℝ) / (p : ℝ) ^ 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- Parameter bundle capturing the explicit large-`p` inequalities needed for Section 4's
    uniform bulk slice bound (independent of `k ∈ recoveryRange .gaussian p`, `G`, `S`, `D_+`). -/
structure GaussSliceParams (p : ℕ) (ε : ℝ) : Prop where
  hp : 256 ≤ p
  hp_log : 3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ)
  hexp_tau : Real.exp (-(p : ℝ) / 2048) ≤ (p : ℝ) ^ (-gaussGamma)
  hexp_h5 : Real.exp (-(p : ℝ) / 2048) ≤ (2 * (p : ℝ) ^ 4)⁻¹
  hpτ_half : 4 * (p : ℝ) ^ (-gaussGamma) ≤ 1 / 2
  hM_pos : (1 : ℝ) ≤ (p : ℝ) ^ (1 - gaussGamma / 2)
  hM_le_gram : (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ))
  hM_le_q : (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / 10
  hbig_E : 132 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ)
  hE_small : 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 4
  hproj_small : 10 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) ≤ 1 / 4
  hmean_small :
    (2 * ((p : ℝ) * Real.log (p : ℝ)) / (0.9 * Real.sqrt (Real.log (p : ℝ)))) *
      (20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
        16 * Real.sqrt (4 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4)) ≤ 1 / 16
  hη_small :
    let ηmax : ℝ := 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ)
    let fbarMax : ℝ := ηmax + 2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4))
    fbarMax ≤ 1 / 32 ∧
    (ηmax + fbarMax) * (32 * ((p : ℝ) * Real.log (p : ℝ)) / (3 * (p : ℝ) / 4)) ≤ 1 / 32
  hδ_small :
    let L : ℝ := Real.log (p : ℝ)
    let ηmax : ℝ := 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ)
    let fbarMax : ℝ := ηmax + 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4))
    let μeh : ℝ := (2 / (0.9 * Real.sqrt L)) *
      (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
        8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4))
    let BEh : ℝ := ((p : ℝ) * L) * (μeh + (4 / (3 * (p : ℝ) / 4)) * (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt (((p : ℝ) * L) * L) / (3 * (p : ℝ) / 4)
    (32 * ((p : ℝ) * L) / (3 * (p : ℝ) / 4)) *
      (8 * BEh + 32 * (((p : ℝ) * L) / (3 * (p : ℝ) / 4)) * (ηmax + fbarMax) +
        768 * (((p : ℝ) * L) / (3 * (p : ℝ) / 4)) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))) ≤ 1 / 32
  hprob_slice :
    let L : ℝ := Real.log (p : ℝ)
    let nHi : ℝ := (p : ℝ) * L
    2 * Real.exp (-(3 * (p : ℝ) / 4) / 4) +
    2 * Real.sqrt 5 * nHi * (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ 4 +
    nHi * (8 / (p : ℝ) ^ 4) +
    (2 / (0.9 * Real.sqrt L) ^ 2) / ((3 * (p : ℝ) / 4) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2) +
    ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ) +
    4 * Real.sqrt 5 * nHi ^ 2 / (p : ℝ) ^ 4 +
    nHi * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * L ^ 2))) +
    Real.exp (-0.7 * (3 * (p : ℝ) / 4)) +
    2 * nHi * Real.exp (-min (16 * L) (2 * Real.sqrt ((3 * (p : ℝ) / 4) * L))) ≤ ε / 4
  hprob_top :
    (p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) / (p : ℝ) ^ (1 - gaussGamma / 2) +
    Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ ε / 4
  hlog_p_sq : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ)

/-- Asymptotic inequalities needed to instantiate `GaussSliceParams p ε`. -/
private lemma eventually_gaussSliceParams_raw {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop,
      256 ≤ p ∧
      3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ) ∧
      Real.exp (-(p : ℝ) / 2048) ≤ (p : ℝ) ^ (-gaussGamma) ∧
      Real.exp (-(p : ℝ) / 2048) ≤ (2 * (p : ℝ) ^ 4)⁻¹ ∧
      4 * (p : ℝ) ^ (-gaussGamma) ≤ 1 / 2 ∧
      (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ)) ∧
      (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / 10 ∧
      132 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ) ∧
      Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ∧
      (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10) ∧
      Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10) ∧
      ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4)
        (3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2))) ≤ ε / 64 ∧
      2 * ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min (16 * Real.log (p : ℝ))
        (2 * Real.sqrt ((3 * (p : ℝ) / 4) * Real.log (p : ℝ)))) ≤ ε / 64 ∧
      2000000 * Real.log (p : ℝ) ^ 6 * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 64 := by
  -- Helper: `C * (log p)^r ≤ p^a` eventually for any `r : ℕ`, `a > 0`
  have hlog_pow : ∀ (C a : ℝ) (r : ℕ), 0 ≤ C → 0 < a → ∀ᶠ p : ℕ in atTop,
      C * Real.log (p : ℝ) ^ r ≤ (p : ℝ) ^ a := by
    intro C a r hC ha
    rcases eq_or_ne r 0 with rfl | hr
    · have ht := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (Filter.eventually_ge_atTop C)] with p hp
      simpa using hp
    · have ha' : 0 < a / (r : ℝ) := div_pos ha (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
      have ht := isLittleO_log_rpow_atTop ha'
      rw [Asymptotics.isLittleO_iff] at ht
      have hδ : 0 < ((max 1 C) ^ (1 / (r : ℝ)))⁻¹ := by positivity
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (ht hδ),
        Filter.eventually_ge_atTop 4] with p hp h4
      have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hle : Real.log (p : ℝ) ≤ ((max 1 C) ^ (1 / (r : ℝ)))⁻¹ * (p : ℝ) ^ (a / (r : ℝ)) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hp
        exact hp
      have hpow := pow_le_pow_left₀ hlog_nn hle r
      rw [mul_pow, inv_pow] at hpow
      have hM : ((max 1 C) ^ (1 / (r : ℝ))) ^ r = max 1 C := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [le_max_left (1 : ℝ) C]),
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hr), Real.rpow_one]
      have hpa : ((p : ℝ) ^ (a / (r : ℝ))) ^ r = (p : ℝ) ^ a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          div_mul_cancel₀ a (Nat.cast_ne_zero.mpr hr)]
      rw [hM, hpa] at hpow
      calc C * Real.log (p : ℝ) ^ r ≤ C * ((max 1 C)⁻¹ * (p : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left hpow hC
        _ = (C * (max 1 C)⁻¹) * (p : ℝ) ^ a := by ring
        _ ≤ 1 * (p : ℝ) ^ a := mul_le_mul_of_nonneg_right
            (by rw [mul_inv_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))]
                simpa only [one_mul] using le_max_right (1 : ℝ) C)
            (Real.rpow_nonneg (by linarith) _)
        _ = (p : ℝ) ^ a := one_mul _
  -- Helper: `exp(-c * p) ≤ C * p^(-a)` eventually for `c > 0`, `a ≥ 0`
  have hexp_poly : ∀ (c a : ℝ) (K : ℝ), 0 < c → 0 ≤ a → 0 < K →
      ∀ᶠ p : ℕ in atTop, Real.exp (-c * (p : ℝ)) ≤ K * (p : ℝ) ^ (-a) := by
    intro c a K hc ha hK
    let m : ℕ := Nat.ceil a + 1
    have hm_gt : a < (m : ℝ) := by
      have := Nat.le_ceil a; dsimp only [m]; push_cast; linarith
    have ht := (tendsto_rpow_atTop (show 0 < (m : ℝ) - a by linarith)).comp tendsto_natCast_atTop_atTop
    let B : ℝ := ((m.factorial : ℝ) / c ^ m) / K
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop B),
      Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hfac := pow_div_factorial_le_exp (show 0 ≤ c * (p : ℝ) by positivity) m
    have hinv : Real.exp (-c * (p : ℝ)) ≤ (m.factorial : ℝ) / (c * (p : ℝ)) ^ m := by
      rw [show -c * (p : ℝ) = -(c * (p : ℝ)) by ring, Real.exp_neg]
      calc (Real.exp (c * (p : ℝ)))⁻¹ ≤ ((c * (p : ℝ)) ^ m / (m.factorial : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) hfac
        _ = (m.factorial : ℝ) / (c * (p : ℝ)) ^ m := inv_div _ _
    refine hinv.trans ?_
    rw [mul_pow, Real.rpow_neg (by linarith), ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by linarith) _)]
    have hpow_m : (p : ℝ) ^ a * (p : ℝ) ^ ((m : ℝ) - a) = (p : ℝ) ^ m := by
      rw [← Real.rpow_add (by linarith), show a + ((m : ℝ) - a) = (m : ℝ) by ring, Real.rpow_natCast]
    have hB' : (m.factorial : ℝ) / c ^ m ≤ K * (p : ℝ) ^ ((m : ℝ) - a) := by
      have hmul := mul_le_mul_of_nonneg_left hp hK.le
      dsimp only [B] at hmul
      rwa [mul_div_cancel₀ _ (ne_of_gt hK)] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hB' (show 0 ≤ c ^ m * (p : ℝ) ^ a by positivity)
    calc (m.factorial : ℝ) * (p : ℝ) ^ a
        = c ^ m * (p : ℝ) ^ a * ((m.factorial : ℝ) / c ^ m) := by
          field_simp [ne_of_gt (pow_pos hc m)]
      _ ≤ c ^ m * (p : ℝ) ^ a * (K * (p : ℝ) ^ ((m : ℝ) - a)) := hmul2
      _ = K * (c ^ m * ((p : ℝ) ^ a * (p : ℝ) ^ ((m : ℝ) - a))) := by ring
      _ = K * (c ^ m * (p : ℝ) ^ m) := by rw [hpow_m]
  -- Helper: `p^(-b) * (log p)^r → 0` eventually `≤ δ` for `b > 0`, `δ > 0`
  have hrpow_log_small : ∀ (C b δ : ℝ) (r : ℕ), 0 ≤ C → 0 < b → 0 < δ →
      ∀ᶠ p : ℕ in atTop, C * Real.log (p : ℝ) ^ r * (p : ℝ) ^ (-b) ≤ δ := by
    intro C b δ r hC hb hδ
    filter_upwards [hlog_pow (C / δ) b r (by positivity) hb, Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    rw [Real.rpow_neg (by linarith), mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have hmul := mul_le_mul_of_nonneg_left hp hδ.le
    have hsimp : δ * (C / δ * Real.log (p : ℝ) ^ r) = C * Real.log (p : ℝ) ^ r := by
      field_simp [ne_of_gt hδ]
    linarith
  have hg_pos : 0 < gaussGamma := by unfold gaussGamma; norm_num
  have hg_lt : gaussGamma < 1 / 4 := by unfold gaussGamma; norm_num
  have h1 : ∀ᶠ p : ℕ in atTop, 3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
    filter_upwards [hlog_pow (3200 ^ 2) 1 1 (by norm_num) one_pos, Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.rpow_one, pow_one] at hp
    have hsq : (3200 * Real.sqrt (Real.log (p : ℝ))) ^ 2 ≤ (Real.sqrt (p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt (by linarith)]; exact hp
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  have h2 : ∀ᶠ p : ℕ in atTop, Real.exp (-(p : ℝ) / 2048) ≤ (p : ℝ) ^ (-gaussGamma) := by
    filter_upwards [hexp_poly (1 / 2048) gaussGamma 1 (by norm_num) hg_pos.le one_pos] with p hp
    simpa [div_eq_mul_inv, neg_mul, mul_comm] using hp
  have h3 : ∀ᶠ p : ℕ in atTop, Real.exp (-(p : ℝ) / 2048) ≤ (2 * (p : ℝ) ^ 4)⁻¹ := by
    filter_upwards [hexp_poly (1 / 2048) 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num),
      Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    rw [Real.rpow_neg (by linarith), show (p : ℝ) ^ (4 : ℝ) = (p : ℝ) ^ 4 by exact_mod_cast Real.rpow_natCast (p : ℝ) 4] at hp
    have hrew : (1 / 2 : ℝ) * ((p : ℝ) ^ 4)⁻¹ = (2 * (p : ℝ) ^ 4)⁻¹ := by
      rw [one_div, mul_inv]
    simpa [div_eq_mul_inv, neg_mul, mul_comm, hrew] using hp
  have h4_ev : ∀ᶠ p : ℕ in atTop, 4 * (p : ℝ) ^ (-gaussGamma) ≤ 1 / 2 := by
    filter_upwards [hrpow_log_small 4 gaussGamma (1 / 2) 0 (by norm_num) hg_pos (by norm_num)] with p hp
    simpa using hp
  have hM_gram : ∀ᶠ p : ℕ in atTop, (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ)) := by
    filter_upwards [hlog_pow 20000 (gaussGamma / 2) 1 (by norm_num) (by positivity),
      Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    rw [pow_one] at hp
    rw [le_div_iff₀ (by positivity)]
    calc (p : ℝ) ^ (1 - gaussGamma / 2) * (20000 * Real.log (p : ℝ))
        ≤ (p : ℝ) ^ (1 - gaussGamma / 2) * (p : ℝ) ^ (gaussGamma / 2) :=
          mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by linarith) _)
      _ = (p : ℝ) := by rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
  have hM_q : ∀ᶠ p : ℕ in atTop, (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / 10 := by
    filter_upwards [hlog_pow 10 (gaussGamma / 2) 0 (by norm_num) (by positivity),
      Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    rw [pow_zero, mul_one] at hp
    rw [le_div_iff₀ (by norm_num)]
    calc (p : ℝ) ^ (1 - gaussGamma / 2) * 10
        ≤ (p : ℝ) ^ (1 - gaussGamma / 2) * (p : ℝ) ^ (gaussGamma / 2) :=
          mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by linarith) _)
      _ = (p : ℝ) := by rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
  -- Combine all polynomial/logarithmic decay bounds cleanly via one unified threshold `p^(-gaussGamma / 4)`
  have hdec1 : ∀ᶠ p : ℕ in atTop, (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 ≤
      min (1 / 10 ^ 10) (ε / 10 ^ 10) := by
    filter_upwards [hrpow_log_small 1 (gaussGamma / 4) (min (1 / 10 ^ 10) (ε / 10 ^ 10)) 3
      zero_le_one (by positivity) (lt_min (by norm_num) (by positivity))] with p hp
    linarith [show 1 * Real.log (p : ℝ) ^ 3 * (p : ℝ) ^ (-(gaussGamma / 4)) =
      (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 by ring]
  have hdec_exp_p : ∀ᶠ p : ℕ in atTop,
      Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10) := by
    let δ0 := min (1 / 10 ^ 10) (ε / 10 ^ 10)
    have hδ0 : 0 < δ0 := lt_min (by norm_num) (by positivity)
    filter_upwards [hlog_pow (12000 * (max 1 (Real.log (δ0⁻¹) + 1))) 1 1
      (by have : (0 : ℝ) ≤ max 1 (Real.log (δ0⁻¹) + 1) := le_trans zero_le_one (le_max_left _ _); positivity)
      one_pos, Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    rw [pow_one, Real.rpow_one] at hp
    have harg : Real.log (δ0⁻¹) ≤ (p : ℝ) / (12000 * Real.log (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hm : Real.log (δ0⁻¹) ≤ max 1 (Real.log (δ0⁻¹) + 1) :=
        (by linarith : Real.log (δ0⁻¹) ≤ Real.log (δ0⁻¹) + 1).trans (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hm (show 0 ≤ 12000 * Real.log (p : ℝ) by positivity)
      linarith [show max 1 (Real.log (δ0⁻¹) + 1) * (12000 * Real.log (p : ℝ)) =
        12000 * max 1 (Real.log (δ0⁻¹) + 1) * Real.log (p : ℝ) by ring]
    calc Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))
        = Real.exp (-((p : ℝ) / (12000 * Real.log (p : ℝ)))) := by rw [neg_div]
      _ ≤ Real.exp (-Real.log (δ0⁻¹)) := Real.exp_le_exp.mpr (neg_le_neg harg)
      _ = δ0 := by rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hδ0), inv_inv]
  have hdec_exp_n : ∀ᶠ p : ℕ in atTop,
      ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2))) ≤ ε / 64 := by
    have h1' : ∀ᶠ p : ℕ in atTop,
        50 * Real.log (p : ℝ) ^ 2 * (3 * Real.log (p : ℝ) + max 1 (Real.log (64 / ε) + 1)) ≤ 9 * (p : ℝ) / 4 := by
      filter_upwards [hlog_pow (400 + 200 * max 1 (Real.log (64 / ε) + 1)) 1 3
        (by have : (0 : ℝ) ≤ max 1 (Real.log (64 / ε) + 1) := le_trans zero_le_one (le_max_left _ _); positivity)
        one_pos, Filter.eventually_ge_atTop 20] with p hp h20
      have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
      have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
      rw [Real.rpow_one] at hp
      have hM0 : 0 ≤ max 1 (Real.log (64 / ε) + 1) := le_trans zero_le_one (le_max_left _ _)
      have hlog23 : Real.log (p : ℝ) ^ 2 ≤ Real.log (p : ℝ) ^ 3 := by nlinarith [sq_nonneg (Real.log (p : ℝ))]
      have h1'' : 50 * Real.log (p : ℝ) ^ 2 * max 1 (Real.log (64 / ε) + 1) ≤
          50 * Real.log (p : ℝ) ^ 3 * max 1 (Real.log (64 / ε) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog23 (by norm_num)) hM0
      have h2'' : 4 * (50 * Real.log (p : ℝ) ^ 2 * (3 * Real.log (p : ℝ) + max 1 (Real.log (64 / ε) + 1))) ≤
          9 * ((400 + 200 * max 1 (Real.log (64 / ε) + 1)) * Real.log (p : ℝ) ^ 3) := by
        have h3 := pow_nonneg (show 0 ≤ Real.log (p : ℝ) by linarith) 3
        nlinarith only [h1'', hM0, h3]
      linarith only [hp, h2'']
    filter_upwards [h1', Filter.eventually_ge_atTop 20, hlog_pow 200 1 2 (by norm_num) one_pos] with p hp1 h20 hlp2
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
    have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hmin_ge : 3 * Real.log (p : ℝ) + Real.log (64 / ε) ≤
        min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2)) := by
      have hM : Real.log (64 / ε) ≤ max 1 (Real.log (64 / ε) + 1) :=
        (by linarith : Real.log (64 / ε) ≤ Real.log (64 / ε) + 1).trans (le_max_right _ _)
      have h2' : 3 * Real.log (p : ℝ) + Real.log (64 / ε) ≤
          3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hstep := mul_le_mul_of_nonneg_left (show 3 * Real.log (p : ℝ) + Real.log (64 / ε) ≤
          3 * Real.log (p : ℝ) + max 1 (Real.log (64 / ε) + 1) by linarith)
          (show 0 ≤ 50 * Real.log (p : ℝ) ^ 2 by positivity)
        linarith
      have hle_min : 3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2) ≤ (3 * (p : ℝ) / 4) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq1 : (1 : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
        nlinarith only [hpR, hsq1]
      exact le_min (h2'.trans hle_min) h2'
    have hlog_p : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min _ _)
        ≤ (p : ℝ) ^ 2 * Real.exp (-(3 * Real.log (p : ℝ) + Real.log (64 / ε))) :=
          mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (Real.exp_nonneg _) (by positivity)
      _ = (p : ℝ) ^ 2 * (((p : ℝ) ^ 3)⁻¹ * (ε / 64)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
            show (3 : ℝ) * Real.log (p : ℝ) = ((3 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log (by positivity), inv_div]
      _ = (ε / 64) / (p : ℝ) := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]
      _ ≤ ε / 64 := div_le_self (by positivity) (by linarith)
  have hdec_exp_b : ∀ᶠ p : ℕ in atTop,
      2 * ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min (16 * Real.log (p : ℝ))
        (2 * Real.sqrt ((3 * (p : ℝ) / 4) * Real.log (p : ℝ)))) ≤ ε / 64 := by
    filter_upwards [Filter.eventually_ge_atTop 20,
      hlog_pow 256 1 1 (by norm_num) one_pos,
      hrpow_log_small (2 * 64 / ε) 14 1 1 (by positivity) (by norm_num) one_pos] with p h20 h256 h14
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
    have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    rw [pow_one, Real.rpow_one] at h256
    have hmin_eq : 16 * Real.log (p : ℝ) ≤ 2 * Real.sqrt ((3 * (p : ℝ) / 4) * Real.log (p : ℝ)) := by
      have hsq : (16 * Real.log (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((3 * (p : ℝ) / 4) * Real.log (p : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    rw [min_eq_left hmin_eq, show -(16 * Real.log (p : ℝ)) = -((16 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [pow_one, Real.rpow_neg (by linarith), show (p : ℝ) ^ (14 : ℝ) = (p : ℝ) ^ 14 by exact_mod_cast Real.rpow_natCast (p : ℝ) 14] at h14
    have h14' : 2 * Real.log (p : ℝ) * ((p : ℝ) ^ 14)⁻¹ ≤ ε / 64 := by
      have hmul := mul_le_mul_of_nonneg_left h14 (show 0 ≤ ε / 64 by positivity)
      have hl : ε / 64 * (2 * 64 / ε * Real.log (p : ℝ) * ((p : ℝ) ^ 14)⁻¹) =
          2 * Real.log (p : ℝ) * ((p : ℝ) ^ 14)⁻¹ := by field_simp [ne_of_gt hε]
      linarith
    have hp15 : (p : ℝ) * ((p : ℝ) ^ 16)⁻¹ ≤ ((p : ℝ) ^ 14)⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity), mul_comm, le_mul_inv_iff₀ (by positivity)]
      calc (p : ℝ) * (p : ℝ) ^ 14 = (p : ℝ) ^ 15 := by ring
        _ ≤ (p : ℝ) ^ 15 * (p : ℝ) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = (p : ℝ) ^ 16 := by ring
    calc 2 * ((p : ℝ) * Real.log (p : ℝ)) * ((p : ℝ) ^ 16)⁻¹
        = 2 * Real.log (p : ℝ) * ((p : ℝ) * ((p : ℝ) ^ 16)⁻¹) := by ring
      _ ≤ 2 * Real.log (p : ℝ) * ((p : ℝ) ^ 14)⁻¹ := mul_le_mul_of_nonneg_left hp15 (by positivity)
      _ ≤ ε / 64 := h14'
  filter_upwards [Filter.eventually_ge_atTop 256, h1, h2, h3, h4_ev, hM_gram, hM_q,
    hlog_pow 132 (5 / 8) 2 (by norm_num) (by norm_num),
    hlog_pow 1 1 2 zero_le_one one_pos,
    hdec1, hdec_exp_p, hdec_exp_n, hdec_exp_b,
    hrpow_log_small 2000000 (1 / 2) (ε / 64) 6 (by norm_num) (by norm_num) (by positivity)]
    with p h256 hp_log hexp_tau hexp_h5 hpτ_half hM_gram hM_q hbig_E hlog_p_sq hdec1 hdec_exp_p hdec_exp_n hdec_exp_b h2m6
  exact ⟨h256, hp_log, hexp_tau, hexp_h5, hpτ_half, hM_gram, hM_q, hbig_E, by simpa using hlog_p_sq,
    hdec1, hdec_exp_p, hdec_exp_n, hdec_exp_b, h2m6⟩

private lemma matrix_measurable_iff {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin m) (Fin n) ℝ} :
    Measurable f ↔ ∀ r c, Measurable (fun x => f x r c) := by
  constructor
  · intro hf r c
    exact ((measurable_pi_apply c).comp (measurable_pi_apply r)).comp hf
  · intro h
    exact measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => h r c

private lemma measurable_matrix_mul {a b c : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Matrix (Fin b) (Fin c) ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x * g x) := by
  rw [matrix_measurable_iff] at hf hg ⊢
  intro r s
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun t _ => (hf r t).mul (hg t s)

private lemma measurable_matrix_transpose {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) :
    Measurable (fun x => (f x)ᵀ) := by
  rw [matrix_measurable_iff] at hf ⊢
  intro r s; exact hf s r

private lemma measurable_matrix_smul {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {c : α → ℝ} {f : α → Matrix (Fin a) (Fin b) ℝ} (hc : Measurable c) (hf : Measurable f) :
    Measurable (fun x => c x • f x) := by
  rw [matrix_measurable_iff] at hf ⊢
  intro r s; exact hc.mul (hf r s)

private lemma measurable_matrix_add {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x + g x) := by
  rw [matrix_measurable_iff] at hf hg ⊢
  intro r s; exact (hf r s).add (hg r s)

private lemma measurable_matrix_sub {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x - g x) := by
  rw [matrix_measurable_iff] at hf hg ⊢
  intro r s; exact (hf r s).sub (hg r s)

private lemma measurable_matrix_sum {ι : Type*} {a b : ℕ} {α : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → Matrix (Fin a) (Fin b) ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  rw [matrix_measurable_iff]
  intro r c
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum s fun i hi => (matrix_measurable_iff.mp (hf i hi)) r c

private lemma measurable_quadForm_vec {p : ℕ} {α : Type*} [MeasurableSpace α]
    {v : α → Fin p → ℝ} {M : α → Matrix (Fin p) (Fin p) ℝ}
    (hv : Measurable v) (hM : Measurable M) :
    Measurable (fun x => v x ⬝ᵥ (M x).mulVec (v x)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum _ fun r _ => ?_
  have hvr : Measurable (fun x => v x r) := (measurable_pi_apply r).comp hv
  have hsum : Measurable (fun x => ∑ c : Fin p, M x r c * v x c) :=
    Finset.measurable_sum _ fun c _ =>
      ((matrix_measurable_iff.mp hM) r c).mul ((measurable_pi_apply c).comp hv)
  exact hvr.mul hsum

private lemma measurable_euclidNormSq_mulVec {p : ℕ} {α : Type*} [MeasurableSpace α]
    {v : α → Fin p → ℝ} {M : α → Matrix (Fin p) (Fin p) ℝ}
    (hv : Measurable v) (hM : Measurable M) :
    Measurable (fun x => euclidNormSq ((M x).mulVec (v x))) := by
  unfold euclidNormSq
  refine Finset.measurable_sum _ fun r _ => ?_
  have hsum : Measurable (fun x => ∑ c : Fin p, M x r c * v x c) :=
    Finset.measurable_sum _ fun c _ =>
      ((matrix_measurable_iff.mp hM) r c).mul ((measurable_pi_apply c).comp hv)
  exact hsum.pow_const 2

private lemma gaussSliceParams_hδ {p : ℕ} {ε : ℝ}
    (hpR : (256 : ℝ) ≤ p)
    (hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ))
    (hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (p : ℝ)))
    (hp_g2 : (p : ℝ) ^ (-(gaussGamma / 2)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hp_18 : (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hM_over_p : (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(gaussGamma / 2)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-gaussGamma)) = (p : ℝ) ^ (-(gaussGamma / 2)))
    (h1_over_sqrtp : 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hdec1 : (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10)) :
    let L := Real.log (p : ℝ)
    let ηmax := 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ)
    let fbarMax := ηmax + 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4))
    let μeh := (2 / (0.9 * Real.sqrt L)) *
      (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
        8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4))
    let BEh := ((p : ℝ) * L) * (μeh + (4 / (3 * (p : ℝ) / 4)) * (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt (((p : ℝ) * L) * L) / (3 * (p : ℝ) / 4)
    (32 * ((p : ℝ) * L) / (3 * (p : ℝ) / 4)) *
      (8 * BEh + 32 * (((p : ℝ) * L) / (3 * (p : ℝ) / 4)) * (ηmax + fbarMax) +
        768 * (((p : ℝ) * L) / (3 * (p : ℝ) / 4)) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))) ≤ 1 / 32 := by
  dsimp only
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hlog_le_log2 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
  set δ0 : ℝ := min (1 / 10 ^ 10) (ε / 10 ^ 10)
  have hδ0_1 : δ0 ≤ 1 / 10 ^ 10 := min_le_left _ _
  set L := Real.log (p : ℝ)
  have hrat_n : ((p : ℝ) * L) / (3 * (p : ℝ) / 4) = (4 / 3 : ℝ) * L := by
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]
  have hrat_32 : 32 * ((p : ℝ) * L) / (3 * (p : ℝ) / 4) = (128 / 3 : ℝ) * L := by
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; norm_num
  have hμeh_bd : (2 / (0.9 * Real.sqrt L)) *
      (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
        8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4)) ≤
      300 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
    have hc2 : 2 / (0.9 * Real.sqrt L) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hsqrt_log_ge1]
    have ha : 40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ 40 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
      have h1' : Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ (1 / Real.sqrt (p : ℝ)) / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_div, inv_mul_eq_div,
          le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
        calc Real.sqrt (p : ℝ) * (p : ℝ) * Real.sqrt (p : ℝ)
            = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * (p : ℝ) := by ring
          _ = (p : ℝ) * (p : ℝ) := by rw [Real.mul_self_sqrt (by linarith)]
          _ ≤ (p : ℝ) * ((p : ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      calc 40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2))
          = 40 * (Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2))) := by ring
        _ ≤ 40 * ((1 / Real.sqrt (p : ℝ)) / (p : ℝ)) := mul_le_mul_of_nonneg_left h1' (by norm_num)
        _ ≤ 40 * ((p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1_over_sqrtp (by linarith)) (by norm_num)
        _ = 40 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by ring
    have hb : 16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) ≤
        22 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
      have hrew : 16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) =
          (64 / 3 : ℝ) * ((p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ)) / (p : ℝ) := by ring
      rw [hrew, hM_over_p]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (by norm_num) hp_g2 (Real.rpow_nonneg (by linarith) _) (by norm_num))) (by linarith)
    have hc' : 8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4) ≤
        20 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), hsp_g]
      have hs2 : Real.sqrt 2 ≤ 1.5 := by
        have hsq : Real.sqrt 2 ^ 2 ≤ (1.5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have hrew : 8 * (Real.sqrt 2 * (p : ℝ) ^ (-(gaussGamma / 2))) / (3 * (p : ℝ) / 4) =
          (32 / 3 : ℝ) * Real.sqrt 2 * (p : ℝ) ^ (-(gaussGamma / 2)) / (p : ℝ) := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have h1' : (32 / 3 : ℝ) * Real.sqrt 2 ≤ 20 := by linarith
      exact mul_le_mul h1' hp_g2 (Real.rpow_nonneg (by linarith) _) (by norm_num)
    calc _ ≤ 3 * (40 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) +
            22 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) +
            20 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ)) :=
          mul_le_mul hc2 (by linarith only [ha, hb, hc']) (by positivity) (by norm_num)
      _ = 246 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by ring
      _ ≤ 300 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _))
            (by linarith)
  have hrem_bd : (4 / (3 * (p : ℝ) / 4)) * (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) *
      Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) ≤
      100 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
    have h30 : (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) ≤ 3 := by
      have hle : 30 / (0.9 * Real.sqrt L) ^ 4 ≤ (3 : ℝ) ^ 4 := by
        rw [div_le_iff₀ (by positivity)]
        have hge : (0.9 : ℝ) ^ 4 ≤ (0.9 * Real.sqrt L) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 4
        nlinarith
      calc _ ≤ ((3 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hs5 : Real.sqrt 5 ≤ 3 := by
      have hsq : Real.sqrt 5 ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hsq_p : Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) ≤ 4 / (p : ℝ) ^ 2 := by
      have hsq : 8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4 ≤ (4 / (p : ℝ) ^ 2) ^ 2 := by
        rw [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, show ((p : ℝ) ^ 2) ^ 2 = (p : ℝ) ^ 4 by ring,
          ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ Real.sqrt ((4 / (p : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 4 / (p : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
    have h1' : (4 / (3 * (p : ℝ) / 4)) * 3 * (4 / (p : ℝ) ^ 2) ≤ 100 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
      have hrew : (4 / (3 * (p : ℝ) / 4)) * 3 * (4 / (p : ℝ) ^ 2) = 64 / (p : ℝ) ^ 3 := by ring
      rw [hrew]
      have hp2_le : 1 / (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (-(gaussGamma / 4)) := by
        have : 1 / (p : ℝ) ^ 2 ≤ 1 / Real.sqrt (p : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by linarith))]
          have hsp : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
            have hsq : Real.sqrt (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
            exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq
          nlinarith
        exact this.trans h1_over_sqrtp
      calc 64 / (p : ℝ) ^ 3 = 64 * (1 / (p : ℝ) ^ 2) / (p : ℝ) := by ring
        _ ≤ 100 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ p) (-(gaussGamma / 4))]) (by linarith)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h30 (by positivity)) hsq_p (Real.sqrt_nonneg _) (by positivity)).trans h1'
  have hdev_bd : 400 * L * Real.sqrt (((p : ℝ) * L) * L) / (3 * (p : ℝ) / 4) ≤
      600 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 := by
    have hsq : Real.sqrt (((p : ℝ) * L) * L) = Real.sqrt (p : ℝ) * L := by
      rw [mul_assoc, Real.sqrt_mul (by linarith), Real.sqrt_mul_self hlog_pos.le]
    rw [hsq]
    have hrew : 400 * L * (Real.sqrt (p : ℝ) * L) / (3 * (p : ℝ) / 4) =
        (1600 / 3 : ℝ) * (1 / Real.sqrt (p : ℝ)) * L ^ 2 := by
      have hsp_pos : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      have hp_eq : 400 * L * (Real.sqrt (p : ℝ) * L) / (3 * (p : ℝ) / 4) =
          (1600 / 3 : ℝ) * (Real.sqrt (p : ℝ) / (p : ℝ)) * L ^ 2 := by ring
      have hdiv : Real.sqrt (p : ℝ) / (p : ℝ) = 1 / Real.sqrt (p : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt (by linarith)) hsp_pos, one_mul, Real.mul_self_sqrt (by linarith)]
      rw [hp_eq, hdiv]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) h1_over_sqrtp (by positivity) (by norm_num)) (sq_nonneg L)
  have hBEh_bd : ((p : ℝ) * L) * ((2 / (0.9 * Real.sqrt L)) *
        (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
          16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
          8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4)) +
        (4 / (3 * (p : ℝ) / 4)) * (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) *
          Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt (((p : ℝ) * L) * L) / (3 * (p : ℝ) / 4) ≤
      1000 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 := by
    have h1' : ((p : ℝ) * L) * (300 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) +
        100 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ)) = 400 * (p : ℝ) ^ (-(gaussGamma / 4)) * L := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; ring
    have h2' : 400 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ≤ 400 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_le_log2 (by positivity)
    have h3' := mul_le_mul_of_nonneg_left (add_le_add hμeh_bd hrem_bd) (by positivity : 0 ≤ (p : ℝ) * L)
    linarith only [h1', h2', h3', hdev_bd]
  have hηf_bd : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) +
      (150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) +
        2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
        (p : ℝ) ^ (-(gaussGamma / 4))) ≤ 305 * (p : ℝ) ^ (-(gaussGamma / 4)) * L := by
    have hη_b : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) ≤
        150 * (p : ℝ) ^ (-(gaussGamma / 4)) * L := by
      have h1' : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) =
          150 * (p : ℝ) ^ (-(gaussGamma / 2)) * L := by rw [← hM_over_p]; ring
      rw [h1']; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_g2 (by norm_num)) hlog_pos.le
    have hmid_b : 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) ≤
        4 * (p : ℝ) ^ (-(gaussGamma / 4)) := by
      rw [Real.sqrt_mul (by norm_num), hsp_g]
      have hs2 : Real.sqrt 2 ≤ 1.5 := by
        have hsq : Real.sqrt 2 ^ 2 ≤ (1.5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have hdiv : 2 / (0.9 * Real.sqrt L) ≤ 2 / 0.9 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      calc _ ≤ (2 / 0.9) * (1.5 * (p : ℝ) ^ (-(gaussGamma / 4))) :=
            mul_le_mul hdiv (mul_le_mul hs2 hp_g2 (Real.rpow_nonneg (by linarith) _) (by norm_num))
              (by positivity) (by norm_num)
        _ ≤ 4 * (p : ℝ) ^ (-(gaussGamma / 4)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith only [hpR]) _)
    have h1' : (p : ℝ) ^ (-(gaussGamma / 4)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * L :=
      le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hlog_gt1.le
    linarith only [hη_b, hmid_b, h1']
  rw [hrat_32, hrat_n]
  have hinner : 8 * (((p : ℝ) * L) * ((2 / (0.9 * Real.sqrt L)) *
        (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
          16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
          8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4)) +
        (4 / (3 * (p : ℝ) / 4)) * (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) *
          Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * L * Real.sqrt (((p : ℝ) * L) * L) / (3 * (p : ℝ) / 4)) +
      32 * (4 / 3 * L) * (150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) +
        (150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) +
          2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
          (p : ℝ) ^ (-(gaussGamma / 4)))) +
      768 * (4 / 3 * L) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) ≤
      30000 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left hBEh_bd (by norm_num : (0 : ℝ) ≤ 8)
    have hb_raw := mul_le_mul_of_nonneg_left hηf_bd (by positivity : 0 ≤ 32 * (4 / 3 * L))
    have hb_rew : 32 * (4 / 3 * L) * (305 * (p : ℝ) ^ (-(gaussGamma / 4)) * L) =
        (32 * 4 * 305 / 3 : ℝ) * ((p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2) := by ring
    have hc' : 768 * (4 / 3 * L) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) ≤
        3000 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 := by
      have h1' : (p : ℝ) ^ (-(1 / 8 : ℝ)) * L ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 :=
        mul_le_mul hp_18 hlog_le_log2 hlog_pos.le (Real.rpow_nonneg (by linarith) _)
      have hnn : 0 ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 := by positivity
      linarith only [h1', hnn,
        show 768 * (4 / 3 * L) * (2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) = 2048 * ((p : ℝ) ^ (-(1 / 8 : ℝ)) * L) by ring]
    have hnn : 0 ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2 := by positivity
    linarith only [ha, hb_raw, hb_rew, hc', hnn]
  calc _ ≤ (128 / 3 : ℝ) * L * (30000 * (p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 1280000 * ((p : ℝ) ^ (-(gaussGamma / 4)) * L ^ 3) := by ring
    _ ≤ 1280000 * δ0 := mul_le_mul_of_nonneg_left hdec1 (by norm_num)
    _ ≤ 1 / 32 := by linarith only [hδ0_1]

private lemma gaussSliceParams_hprob {p : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hpR : (256 : ℝ) ≤ p)
    (hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ))
    (hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (p : ℝ)))
    (hM_q : (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / 10)
    (hlog_p_sq : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ))
    (hp_g4 : (p : ℝ) ^ (-(gaussGamma / 4)) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10))
    (hp_12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hdec_exp_p : Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10))
    (hdec_exp_n : ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4)
      (3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2))) ≤ ε / 64)
    (hdec_exp_b : 2 * ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min (16 * Real.log (p : ℝ))
      (2 * Real.sqrt ((3 * (p : ℝ) / 4) * Real.log (p : ℝ)))) ≤ ε / 64)
    (h2m6 : 2000000 * Real.log (p : ℝ) ^ 6 * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 64) :
    let L := Real.log (p : ℝ)
    2 * Real.exp (-(3 * (p : ℝ) / 4) / 4) +
      2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ 4 +
      ((p : ℝ) * L) * (8 / (p : ℝ) ^ 4) +
      (2 / (0.9 * Real.sqrt L) ^ 2) / ((3 * (p : ℝ) / 4) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2) +
      ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ) +
      4 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 +
      ((p : ℝ) * L) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * L ^ 2))) +
      Real.exp (-0.7 * (3 * (p : ℝ) / 4)) +
      2 * ((p : ℝ) * L) * Real.exp (-min (16 * L) (2 * Real.sqrt ((3 * (p : ℝ) / 4) * L))) ≤ ε / 4 := by
  dsimp only
  set δ0 : ℝ := min (1 / 10 ^ 10) (ε / 10 ^ 10)
  have hδ0_ε : δ0 ≤ ε / 10 ^ 10 := min_le_right _ _
  set L := Real.log (p : ℝ)
  have hlog_pos : 0 < L := by linarith
  have hsp_inv_le : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ δ0 := by
    rw [← Real.rpow_neg (by linarith)]; exact hp_12.trans hp_g4
  have hexp_q4 : Real.exp (-(3 * (p : ℝ) / 4) / 4) ≤ δ0 := by
    refine (Real.exp_le_exp.mpr ?_).trans hdec_exp_p
    have h1' : (p : ℝ) / (12000 * L) ≤ (3 * (p : ℝ) / 4) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [neg_div, neg_div]; linarith
  have hexp_q07 : Real.exp (-0.7 * (3 * (p : ℝ) / 4)) ≤ δ0 := by
    refine (Real.exp_le_exp.mpr ?_).trans hdec_exp_p
    have h1' : (p : ℝ) / (12000 * L) ≤ 0.7 * (3 * (p : ℝ) / 4) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [neg_div, neg_mul]; linarith
  have hs5 : Real.sqrt 5 ≤ 3 := by
    have hsq : Real.sqrt 5 ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  have hp_inv_le : 1 / (p : ℝ) ≤ δ0 := by
    have h1' : 1 / (p : ℝ) ≤ ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (by rw [← Real.sqrt_eq_rpow]
            have hsq : Real.sqrt (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
            exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq)
    exact h1'.trans hsp_inv_le
  have ht_proj : 2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ 4 ≤ 6 * δ0 := by
    have hMle : (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) := by linarith
    have hlog_p : L ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1' : 2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ 4 ≤ 6 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have h2' : ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) ^ 3 := by
        have ha : (p : ℝ) * L ≤ (p : ℝ) ^ 2 := by nlinarith
        calc ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2)
            ≤ (p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul ha hMle (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = (p : ℝ) ^ 3 := by ring
      calc 2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) * (p : ℝ)
          ≤ 2 * 3 * (p : ℝ) ^ 3 * (p : ℝ) := by
            have h3' := mul_le_mul (show 2 * Real.sqrt 5 ≤ 2 * 3 by linarith) h2' (by positivity) (by norm_num)
            have := mul_le_mul_of_nonneg_right h3' (by linarith : (0 : ℝ) ≤ p)
            linarith only [this,
              show 2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) * (p : ℝ) =
                2 * Real.sqrt 5 * (((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2)) * (p : ℝ) by ring]
        _ = 6 * (p : ℝ) ^ 4 := by ring
    calc _ ≤ 6 * (1 / (p : ℝ)) := by linarith only [h1', show 6 / (p : ℝ) = 6 * (1 / (p : ℝ)) by ring]
      _ ≤ 6 * δ0 := mul_le_mul_of_nonneg_left hp_inv_le (by norm_num)
  have ht_h5 : ((p : ℝ) * L) * (8 / (p : ℝ) ^ 4) ≤ 8 * δ0 := by
    have hlog_p : L ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1' : ((p : ℝ) * L) * (8 / (p : ℝ) ^ 4) ≤ 8 / (p : ℝ) := by
      rw [show ((p : ℝ) * L) * (8 / (p : ℝ) ^ 4) = 8 * ((p : ℝ) * L) / (p : ℝ) ^ 4 by ring,
        div_le_div_iff₀ (by positivity) (by linarith)]
      have hpl : (p : ℝ) * L ≤ (p : ℝ) ^ 2 := by nlinarith
      calc 8 * ((p : ℝ) * L) * (p : ℝ) ≤ 8 * (p : ℝ) ^ 2 * (p : ℝ) := by nlinarith
        _ ≤ 8 * (p : ℝ) ^ 4 := by
            have hp3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ 4 := by
              have : (p : ℝ) ^ 3 * 1 ≤ (p : ℝ) ^ 3 * (p : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith only [this, show (p : ℝ) ^ 3 * (p : ℝ) = (p : ℝ) ^ 4 by ring]
            linarith only [hp3, show 8 * (p : ℝ) ^ 2 * (p : ℝ) = 8 * (p : ℝ) ^ 3 by ring]
    calc _ ≤ 8 * (1 / (p : ℝ)) := by linarith only [h1', show 8 / (p : ℝ) = 8 * (1 / (p : ℝ)) by ring]
      _ ≤ 8 * δ0 := mul_le_mul_of_nonneg_left hp_inv_le (by norm_num)
  have ht_cheb : 2 / (0.9 * Real.sqrt L) ^ 2 / (3 * (p : ℝ) / 4 * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2) ≤ 4 * δ0 := by
    have hnum : 2 / (0.9 * Real.sqrt L) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h09 : (0.9 : ℝ) ≤ 0.9 * Real.sqrt L := by nlinarith [hsqrt_log_ge1]
      have : (0.9 : ℝ) ^ 2 ≤ (0.9 * Real.sqrt L) ^ 2 := pow_le_pow_left₀ (by norm_num) h09 2
      linarith
    have hden_ge : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      calc (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 + -(gaussGamma / 4) * 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold gaussGamma; norm_num)
        _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(gaussGamma / 4) * 2) := Real.rpow_add (by linarith) _ _
        _ = (p : ℝ) * (p : ℝ) ^ (-(gaussGamma / 4) * 2) := by rw [Real.rpow_one]
    have h1' : 2 / (0.9 * Real.sqrt L) ^ 2 / (3 * (p : ℝ) / 4 * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2) ≤
        4 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      have hrew : 3 * (p : ℝ) / 4 * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2 =
          (3 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2) := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have h2' : (3 : ℝ) ≤ 4 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((3 / 4 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
        have hp12_ne : (p : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
        field_simp [hp12_ne]; norm_num
      have h3' : 4 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((3 / 4 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) ≤
          4 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((3 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge (by norm_num)) (by positivity)
      linarith only [hnum, h2', h3']
    exact h1'.trans (mul_le_mul_of_nonneg_left hsp_inv_le (by norm_num))
  have ht_pair : 4 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 ≤ 12 * δ0 := by
    have h1' : 2 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 ≤ 6 / (p : ℝ) := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by linarith)]
      have h2' : (p : ℝ) ^ 2 * L ^ 2 ≤ (p : ℝ) ^ 3 := by
        calc (p : ℝ) ^ 2 * L ^ 2 ≤ (p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_left hlog_p_sq (by positivity)
          _ = (p : ℝ) ^ 3 := by ring
      have h3' := mul_le_mul (show 2 * Real.sqrt 5 ≤ 6 by linarith) h2' (by positivity) (by norm_num)
      have h4' := mul_le_mul_of_nonneg_right h3' (by linarith : (0 : ℝ) ≤ p)
      linarith only [h4', show 6 * (p : ℝ) ^ 3 * (p : ℝ) = 6 * (p : ℝ) ^ 4 by ring]
    have h2' : 4 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 =
        2 * (2 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4) := by ring
    calc _ ≤ 12 * (1 / (p : ℝ)) := by linarith only [h1', h2', show 12 * (1 / (p : ℝ)) = 2 * (6 / (p : ℝ)) by ring]
      _ ≤ 12 * δ0 := mul_le_mul_of_nonneg_left hp_inv_le (by norm_num)
  have ht_2m6 : 2000000 * L ^ 6 / Real.sqrt (p : ℝ) ≤ ε / 64 := by
    simpa [div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg (by linarith : (0 : ℝ) ≤ p)] using h2m6
  linarith only [hexp_q4, ht_proj, ht_h5, ht_cheb, hsp_inv_le, ht_2m6, ht_pair,
    hdec_exp_n, hexp_q07, hdec_exp_b, hδ0_ε, hε]

private lemma gaussSliceParams_hη {p : ℕ} {ε : ℝ}
    (hpR : (256 : ℝ) ≤ p)
    (hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ))
    (hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (p : ℝ)))
    (hp_g2 : (p : ℝ) ^ (-(gaussGamma / 2)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hM_over_p : (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(gaussGamma / 2)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-gaussGamma)) = (p : ℝ) ^ (-(gaussGamma / 2)))
    (hp_g4_log : (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 2 ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10)) :
    let L := Real.log (p : ℝ)
    let ηmax := 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ)
    let fbarMax := ηmax + 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4))
    fbarMax ≤ 1 / 32 ∧ (ηmax + fbarMax) * (32 * ((p : ℝ) * L) / (3 * (p : ℝ) / 4)) ≤ 1 / 32 := by
  dsimp only
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hlog_le_log2 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
  set δ0 : ℝ := min (1 / 10 ^ 10) (ε / 10 ^ 10)
  have hδ0_1 : δ0 ≤ 1 / 10 ^ 10 := min_le_left _ _
  have hη_bd : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) ≤
      150 * ((p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ)) := by
    have h1' : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) =
        150 * ((p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ)) := by rw [← hM_over_p]; ring
    rw [h1']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_g2 hlog_pos.le) (by norm_num)
  have hmid_bd : 2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) ≤
      4 * (p : ℝ) ^ (-(gaussGamma / 4)) := by
    rw [Real.sqrt_mul (by norm_num), hsp_g]
    have hs2 : Real.sqrt 2 ≤ 1.5 := by
      have hsq : Real.sqrt 2 ^ 2 ≤ (1.5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hdiv : 2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) ≤ 2 / 0.9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    calc 2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) * (Real.sqrt 2 * (p : ℝ) ^ (-(gaussGamma / 2)))
        ≤ (2 / 0.9) * (1.5 * (p : ℝ) ^ (-(gaussGamma / 4))) :=
          mul_le_mul hdiv (mul_le_mul hs2 hp_g2 (Real.rpow_nonneg (by linarith) _) (by norm_num))
            (by positivity) (by norm_num)
      _ ≤ 4 * (p : ℝ) ^ (-(gaussGamma / 4)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith only [hpR]) _)
  have hfbar_bd : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) +
      2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4)) ≤ 155 * ((p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ)) := by
    have h1' : (p : ℝ) ^ (-(gaussGamma / 4)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) :=
      le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hlog_gt1.le
    linarith only [hη_bd, hmid_bd, h1']
  have hfbar_δ : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) +
      2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4)) ≤ 155 * δ0 :=
    hfbar_bd.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hlog_le_log2 (Real.rpow_nonneg (by linarith) _)).trans hp_g4_log)
      (by norm_num))
  refine ⟨by linarith only [hfbar_δ, hδ0_1], ?_⟩
  have hrat : 32 * ((p : ℝ) * Real.log (p : ℝ)) / (3 * (p : ℝ) / 4) = (128 / 3 : ℝ) * Real.log (p : ℝ) := by
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]; norm_num
  rw [hrat]
  have hsum2 : 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) +
      (150 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) +
      2 / (0.9 * Real.sqrt (Real.log (p : ℝ))) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
      (p : ℝ) ^ (-(gaussGamma / 4))) ≤ 305 * ((p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ)) := by
    linarith only [hη_bd, hfbar_bd]
  calc _ ≤ 305 * ((p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ)) * ((128 / 3 : ℝ) * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum2 (by positivity)
    _ = (305 * 128 / 3 : ℝ) * ((p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 2) := by ring
    _ ≤ (305 * 128 / 3 : ℝ) * δ0 := mul_le_mul_of_nonneg_left hp_g4_log (by norm_num)
    _ ≤ 1 / 32 := by linarith only [hδ0_1]

private lemma gaussSliceParams_hmean {p : ℕ} {ε : ℝ}
    (hpR : (256 : ℝ) ≤ p)
    (hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ))
    (hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (p : ℝ)))
    (hp_g2 : (p : ℝ) ^ (-(gaussGamma / 2)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hM_over_p : (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(gaussGamma / 2)))
    (hsp_g : Real.sqrt ((p : ℝ) ^ (-gaussGamma)) = (p : ℝ) ^ (-(gaussGamma / 2)))
    (h1_over_sqrtp : 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hp_g4_log : (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 2 ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10)) :
    (2 * ((p : ℝ) * Real.log (p : ℝ)) / (0.9 * Real.sqrt (Real.log (p : ℝ)))) *
      (20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
        16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
        16 * Real.sqrt (4 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4)) ≤ 1 / 16 := by
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hlog_le_log2 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
  set δ0 : ℝ := min (1 / 10 ^ 10) (ε / 10 ^ 10)
  have hδ0_1 : δ0 ≤ 1 / 10 ^ 10 := min_le_left _ _
  have hcoef : 2 * ((p : ℝ) * Real.log (p : ℝ)) / (0.9 * Real.sqrt (Real.log (p : ℝ))) ≤
      3 * (p : ℝ) * Real.log (p : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h09 : (0.9 : ℝ) ≤ 0.9 * Real.sqrt (Real.log (p : ℝ)) := by linarith only [hsqrt_log_ge1]
    have hpl : 0 ≤ (p : ℝ) * Real.log (p : ℝ) := by positivity
    have h1' := mul_le_mul_of_nonneg_left h09 (show 0 ≤ 3 * ((p : ℝ) * Real.log (p : ℝ)) by positivity)
    linarith only [h1', hpl,
      show 3 * ((p : ℝ) * Real.log (p : ℝ)) * (0.9 * Real.sqrt (Real.log (p : ℝ))) =
        3 * (p : ℝ) * Real.log (p : ℝ) * (0.9 * Real.sqrt (Real.log (p : ℝ))) by ring]
  have ht1 : 20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ 20 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
    have h1' : Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ (1 / Real.sqrt (p : ℝ)) / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsp2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
      have hlt : Real.sqrt (p : ℝ) * (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) * ((p : ℝ) * ((p : ℝ) + 2)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
        calc Real.sqrt (p : ℝ) * (p : ℝ) * Real.sqrt (p : ℝ)
            = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * (p : ℝ) := by ring
          _ = (p : ℝ) * (p : ℝ) := by rw [hsp2]
          _ ≤ (p : ℝ) * ((p : ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact hlt
    calc 20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2))
        = 20 * (Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2))) := by ring
      _ ≤ 20 * ((1 / Real.sqrt (p : ℝ)) / (p : ℝ)) := mul_le_mul_of_nonneg_left h1' (by norm_num)
      _ ≤ 20 * ((p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1_over_sqrtp (by linarith)) (by norm_num)
      _ = 20 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by ring
  have ht2 : 16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) ≤
      22 * (p : ℝ) ^ (-(gaussGamma / 2)) / (p : ℝ) := by
    have hrew : 16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) =
        (64 / 3 : ℝ) * ((p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ)) / (p : ℝ) := by ring
    rw [hrew, hM_over_p]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (by linarith)
  have ht3 : 16 * Real.sqrt (4 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4) ≤
      43 * (p : ℝ) ^ (-(gaussGamma / 2)) / (p : ℝ) := by
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), hs4, hsp_g]
    have hrew : 16 * (2 * (p : ℝ) ^ (-(gaussGamma / 2))) / (3 * (p : ℝ) / 4) =
        (128 / 3 : ℝ) * (p : ℝ) ^ (-(gaussGamma / 2)) / (p : ℝ) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith only [hpR]) _))
      (by linarith only [hpR])
  have hsum_in : 20 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
      16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
      16 * Real.sqrt (4 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4) ≤
      85 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) := by
    have h2' : 22 * (p : ℝ) ^ (-(gaussGamma / 2)) / (p : ℝ) ≤ 22 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_g2 (by norm_num)) (by linarith only [hpR])
    have h3' : 43 * (p : ℝ) ^ (-(gaussGamma / 2)) / (p : ℝ) ≤ 43 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_g2 (by norm_num)) (by linarith only [hpR])
    linarith only [ht1, ht2, ht3, h2', h3',
      show 20 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) + 22 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) +
        43 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) = 85 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ) by ring]
  calc _ ≤ (3 * (p : ℝ) * Real.log (p : ℝ)) * (85 * (p : ℝ) ^ (-(gaussGamma / 4)) / (p : ℝ)) :=
        mul_le_mul hcoef hsum_in (by positivity) (by positivity)
    _ = 255 * ((p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ)) := by
        field_simp [ne_of_gt (by linarith only [hpR] : (0 : ℝ) < p)]; ring
    _ ≤ 255 * δ0 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hlog_le_log2 (Real.rpow_nonneg (by linarith only [hpR]) _)).trans hp_g4_log)
        (by norm_num)
    _ ≤ 1 / 16 := by linarith only [hδ0_1]

private lemma gaussSliceParams_hprob_top {p : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hpR : (256 : ℝ) ≤ p)
    (hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ))
    (hp_g4 : (p : ℝ) ^ (-(gaussGamma / 4)) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10))
    (hp_12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)))
    (hp_g2_log : (p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ) ^ 2 ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10))
    (hdec_exp_p : Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10)) :
    (p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) / (p : ℝ) ^ (1 - gaussGamma / 2) +
    Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ ε / 4 := by
  set δ0 : ℝ := min (1 / 10 ^ 10) (ε / 10 ^ 10)
  have hδ0_ε : δ0 ≤ ε / 10 ^ 10 := min_le_right _ _
  have hlog_le_log2 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
  have hs5 : Real.sqrt 5 ≤ 3 := by
    have hsq : Real.sqrt 5 ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  have h1' : (p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) / (p : ℝ) ^ (1 - gaussGamma / 2) =
      2 * ((p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ)) := by
    have hpow : (p : ℝ) * (p : ℝ) ^ (-gaussGamma) / (p : ℝ) ^ (1 - gaussGamma / 2) =
        (p : ℝ) ^ (-(gaussGamma / 2)) := by
      calc (p : ℝ) * (p : ℝ) ^ (-gaussGamma) / (p : ℝ) ^ (1 - gaussGamma / 2)
          = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-gaussGamma) / (p : ℝ) ^ (1 - gaussGamma / 2) := by
            rw [Real.rpow_one]
        _ = (p : ℝ) ^ (1 + -gaussGamma) / (p : ℝ) ^ (1 - gaussGamma / 2) := by
            rw [← Real.rpow_add (by linarith)]
        _ = (p : ℝ) ^ (1 + -gaussGamma - (1 - gaussGamma / 2)) := (Real.rpow_sub (by linarith) _ _).symm
        _ = (p : ℝ) ^ (-(gaussGamma / 2)) := by congr 1; ring
    calc (p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) / (p : ℝ) ^ (1 - gaussGamma / 2)
        = 2 * (((p : ℝ) * (p : ℝ) ^ (-gaussGamma) / (p : ℝ) ^ (1 - gaussGamma / 2)) * Real.log (p : ℝ)) := by ring
      _ = 2 * ((p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ)) := by rw [hpow]
  have h2' : (p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ) ≤ δ0 :=
    (mul_le_mul_of_nonneg_left hlog_le_log2 (Real.rpow_nonneg (by linarith) _)).trans hp_g2_log
  have h3' : Real.sqrt 5 / (p : ℝ) ≤ 3 * δ0 := by
    have hp_inv : 1 / (p : ℝ) ≤ δ0 := by
      have h1'' : 1 / (p : ℝ) ≤ ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (by rw [← Real.sqrt_eq_rpow]
              have hsq : Real.sqrt (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
              exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq)
      rw [← Real.rpow_neg (by linarith)] at h1''
      exact h1''.trans (hp_12.trans hp_g4)
    calc Real.sqrt 5 / (p : ℝ) = Real.sqrt 5 * (1 / (p : ℝ)) := by ring
      _ ≤ 3 * δ0 := mul_le_mul hs5 hp_inv (by positivity) (by norm_num)
  linarith only [h1', h2', h3', hdec_exp_p, hδ0_ε, hε]

private lemma gaussSliceParams_of_asymptotics {p : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h256 : 256 ≤ p)
    (hp_log : 3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ))
    (hexp_tau : Real.exp (-(p : ℝ) / 2048) ≤ (p : ℝ) ^ (-gaussGamma))
    (hexp_h5 : Real.exp (-(p : ℝ) / 2048) ≤ (2 * (p : ℝ) ^ 4)⁻¹)
    (hpτ_half : 4 * (p : ℝ) ^ (-gaussGamma) ≤ 1 / 2)
    (hM_gram : (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ)))
    (hM_q : (p : ℝ) ^ (1 - gaussGamma / 2) ≤ (p : ℝ) / 10)
    (hbig_E : 132 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ))
    (hlog_p_sq : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ))
    (hdec1 : (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10))
    (hdec_exp_p : Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) ≤ min (1 / 10 ^ 10) (ε / 10 ^ 10))
    (hdec_exp_n : ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4)
      (3 * (3 * (p : ℝ) / 4) / (50 * Real.log (p : ℝ) ^ 2))) ≤ ε / 64)
    (hdec_exp_b : 2 * ((p : ℝ) * Real.log (p : ℝ)) * Real.exp (-min (16 * Real.log (p : ℝ))
      (2 * Real.sqrt ((3 * (p : ℝ) / 4) * Real.log (p : ℝ)))) ≤ ε / 64)
    (h2m6 : 2000000 * Real.log (p : ℝ) ^ 6 * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 64) :
    GaussSliceParams p ε := by
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast h256
  have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (p : ℝ)) := by
    have hsq : (1 : ℝ) ^ 2 ≤ Real.sqrt (Real.log (p : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hlog_pos.le]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  set δ0 : ℝ := min (1 / 10 ^ 10) (ε / 10 ^ 10)
  have hδ0_1 : δ0 ≤ 1 / 10 ^ 10 := min_le_left _ _
  have hδ0_ε : δ0 ≤ ε / 10 ^ 10 := min_le_right _ _
  have hδ0_pos : 0 < δ0 := lt_min (by norm_num) (by positivity)
  have hp_g4 : (p : ℝ) ^ (-(gaussGamma / 4)) ≤ δ0 := by
    have h1' : (1 : ℝ) ≤ Real.log (p : ℝ) ^ 3 := one_le_pow₀ hlog_gt1.le
    calc (p : ℝ) ^ (-(gaussGamma / 4))
        ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 :=
          le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) h1'
      _ ≤ δ0 := hdec1
  have hp_g2 : (p : ℝ) ^ (-(gaussGamma / 2)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hpR]) (by unfold gaussGamma; norm_num)
  have hp_18 : (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold gaussGamma; norm_num)
  have hp_12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(gaussGamma / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold gaussGamma; norm_num)
  have hM_over_p : (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) = (p : ℝ) ^ (-(gaussGamma / 2)) := by
    calc (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ)
        = (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (p : ℝ) ^ (1 - gaussGamma / 2 - 1) := (Real.rpow_sub (by linarith) _ _).symm
      _ = (p : ℝ) ^ (-(gaussGamma / 2)) := by congr 1; ring
  have hsp_g : Real.sqrt ((p : ℝ) ^ (-gaussGamma)) = (p : ℝ) ^ (-(gaussGamma / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
  have hp_g2_log : (p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ) ^ 2 ≤ δ0 := by
    have hlog23 : Real.log (p : ℝ) ^ 2 ≤ Real.log (p : ℝ) ^ 3 := by nlinarith [sq_nonneg (Real.log (p : ℝ))]
    calc (p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ) ^ 2
        ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 :=
          mul_le_mul hp_g2 hlog23 (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ δ0 := hdec1
  have hp_g4_log : (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 2 ≤ δ0 := by
    have hlog23 : Real.log (p : ℝ) ^ 2 ≤ Real.log (p : ℝ) ^ 3 := by nlinarith [sq_nonneg (Real.log (p : ℝ))]
    calc (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 2
        ≤ (p : ℝ) ^ (-(gaussGamma / 4)) * Real.log (p : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hlog23 (Real.rpow_nonneg (by linarith) _)
      _ ≤ δ0 := hdec1
  have hp_18_log : (p : ℝ) ^ (-(1 / 8 : ℝ)) * Real.log (p : ℝ) ^ 2 ≤ δ0 :=
    (mul_le_mul_of_nonneg_right hp_18 (sq_nonneg _)).trans hp_g4_log
  have h1_over_sqrtp : 1 / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (-(gaussGamma / 4)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; exact hp_12
  have hlog_le_log2 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
  have hlog2_p' : Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by simpa using hlog_p_sq
  refine ⟨h256, hp_log, hexp_tau, hexp_h5, hpτ_half, ?_, hM_gram, hM_q, hbig_E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog2_p'⟩
  · exact Real.one_le_rpow (by linarith) (by unfold gaussGamma; norm_num)
  · linarith only [hp_18, hp_g4, hδ0_1]
  · have h1' : 10 * (p : ℝ) ^ (1 - gaussGamma / 2) * Real.log (p : ℝ) / (p : ℝ) =
        10 * ((p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ)) := by
      rw [← hM_over_p]; ring
    rw [h1']
    have h2' : (p : ℝ) ^ (-(gaussGamma / 2)) * Real.log (p : ℝ) ≤ δ0 :=
      (mul_le_mul_of_nonneg_left hlog_le_log2 (Real.rpow_nonneg (by linarith) _)).trans hp_g2_log
    linarith only [h2', hδ0_1]
  · exact gaussSliceParams_hmean hpR hlog_gt1 hsqrt_log_ge1 hp_g2 hM_over_p hsp_g h1_over_sqrtp hp_g4_log
  · exact gaussSliceParams_hη hpR hlog_gt1 hsqrt_log_ge1 hp_g2 hM_over_p hsp_g hp_g4_log
  · exact gaussSliceParams_hδ hpR hlog_gt1 hsqrt_log_ge1 hp_g2 hp_18 hM_over_p hsp_g h1_over_sqrtp hdec1
  · exact gaussSliceParams_hprob hε hpR hlog_gt1 hsqrt_log_ge1 hM_q hlog_p_sq hp_g4 hp_12 hdec_exp_p
      hdec_exp_n hdec_exp_b h2m6
  · exact gaussSliceParams_hprob_top hε hpR hlog_gt1 hp_g4 hp_12 hp_g2_log hdec_exp_p

/-- Every fixed `ε > 0` eventually satisfies `GaussSliceParams p ε` as `p → ∞`. -/
lemma eventually_gaussSliceParams {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, GaussSliceParams p ε := by
  filter_upwards [eventually_gaussSliceParams_raw hε] with p
    ⟨h256, hp_log, hexp_tau, hexp_h5, hpτ_half, hM_gram, hM_q, hbig_E, hlog_p_sq,
      hdec1, hdec_exp_p, hdec_exp_n, hdec_exp_b, h2m6⟩
  exact gaussSliceParams_of_asymptotics hε h256 hp_log hexp_tau hexp_h5 hpτ_half hM_gram hM_q
    hbig_E hlog_p_sq hdec1 hdec_exp_p hdec_exp_n hdec_exp_b h2m6

private lemma gauss_bulk_slice_det {p m q n : ℕ} {ε : ℝ} (hP : GaussSliceParams p ε)
    (hm : 1 ≤ m) (hm_hi : (m : ℝ) ≤ (p : ℝ) ^ (1 - gaussGamma / 2))
    (hmq : m + q = p) (hqn : q ≤ n)
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ))
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {Dpos : Fin m → Fin p → ℝ} (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4)
    {Stop : Matrix (Fin p) (Fin p) ℝ} {cStar : ℝ}
    (hc_lo : 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ cStar)
    (hStop : ∀ d : Fin p → ℝ,
      0 ≤ d ⬝ᵥ Stop.mulVec d ∧
      d ⬝ᵥ Stop.mulVec d ≤ (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec d))
    {Dneg : Fin n → Fin p → ℝ}
    (hunit : ∀ b : Fin n, Dneg b ∈ unitSphere p)
    (hproj_le : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤
      10 * (m : ℝ) * Real.log (p : ℝ) / (p : ℝ))
    (hh_le5 : ∀ b : Fin n, |-(Dneg b ⬝ᵥ (normG G).mulVec (Dneg b)) / cStar| ≤ 5)
    (hW_op : opNorm (weightedW (orthComplementCols p q (perpProjMat Dpos))
      (fun d => max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p) / cStar) (gaussBulkSet p G) Dneg) ≤ 1 / 2)
    (h4' : |(n : ℝ)⁻¹ * (∑ b : Fin n, -(Dneg b ⬝ᵥ (normG G).mulVec (Dneg b)) / cStar) -
      ∫ d, -(d ⬝ᵥ (normG G).mulVec d) / cStar ∂(condSphereMeasure p (gaussBulkSet p G))| ≤
      (p : ℝ) ^ (-(gaussGamma / 4)))
    (hE_op : opNorm (errE (fun b => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg b))) ≤
      2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))
    (hrow_l2 : ∀ i : Fin n,
      euclidNormSq (errE (fun j => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg j)) i) ≤
        16 * (n : ℝ) / (q : ℝ) ^ 2)
    (hCov : opNorm (∑ j : Fin n, rankOneMat (projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg j))) ≤
      32 * (n : ℝ) / (q : ℝ))
    (hEh_le : ∀ i : Fin n,
      |∑ j ∈ Finset.univ.erase i,
        errE (fun r => projUnit (orthComplementCols p q (perpProjMat Dpos)) (Dneg r)) i j *
          (-(Dneg j ⬝ᵥ (normG G).mulVec (Dneg j)) / cStar)| ≤
      (n : ℝ) * ((2 / cStar) *
          (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
            16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) +
            8 * Real.sqrt (1 - (sphereMeasure p (gaussBulkSet p G)).toReal) / (q : ℝ)) +
          (4 / (q : ℝ)) * (30 / cStar ^ 4) ^ (1 / 4 : ℝ) *
            Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * Real.log (p : ℝ) * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) / (q : ℝ)) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    (∀ b : Fin n, Dneg b ∈ unitSphere p ∧ euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1) ∧
    gramSqMat (fun b => projUnit Q (Dneg b)) * (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1 ∧
    (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk (normG G) Stop cStar Dpos Q Dneg) := by
  intro Q
  set F := gaussBulkSet p G
  set L : ℝ := Real.log (p : ℝ)
  set h : (Fin p → ℝ) → ℝ := fun d => -(d ⬝ᵥ (normG G).mulVec d) / cStar
  set w : (Fin p → ℝ) → ℝ := fun d => max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p) / cStar
  have hp0 : 0 < p := by have := hP.hp; omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  have hlog_gt1 : (1 : ℝ) < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < L := by linarith
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hq_lo34 : 3 * (p : ℝ) / 4 ≤ (q : ℝ) := by
    have hmqR : (m : ℝ) + (q : ℝ) = (p : ℝ) := by exact_mod_cast hmq
    linarith [hP.hM_le_q]
  have hq64 : 64 ≤ q := by
    have : (192 : ℝ) ≤ q := by linarith
    exact_mod_cast (by linarith : (64 : ℝ) ≤ q)
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_le_pL : (n : ℝ) ≤ (p : ℝ) * L := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) hlog_pos.le]
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  obtain ⟨hpτ_le, hpτ_half, hpτ'_le, _⟩ :=
    gauss_tail_params (by have := hP.hp; omega) hG hP.hp_log hP.hexp_tau hP.hexp_h5 hP.hpτ_half
  obtain ⟨_, _, _, hopG, hfrobG⟩ := goodGaussObj_props (by have := hP.hp; omega) hG
  have hc_cont : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ (normG G).mulVec d) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hh_meas : Measurable h := (hc_cont.measurable.neg).div_const cStar
  have hc4_unif : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 4) (sphereMeasure p) := by
    have hc_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |d ⬝ᵥ (normG G).mulVec d| ≤ 10 * Real.sqrt (p : ℝ) := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
      calc |d ⬝ᵥ (normG G).mulVec d| ≤ opNorm (normG G) * euclidNormSq d := abs_quadForm_le_opNorm _ d
        _ = opNorm (normG G) := by rw [mem_unitSphere_iff.mp hd, mul_one]
        _ ≤ 10 * Real.sqrt (p : ℝ) := hopG
    refine (integrable_const ((10 * Real.sqrt (p : ℝ)) ^ 4)).mono' (hc_cont.pow 4).aestronglyMeasurable ?_
    filter_upwards [hc_ae_bd] with d hd
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd 4
  have hproj_le14 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤ 1 / 4 := fun b =>
    (hproj_le b).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_hi (by norm_num)) hlog_pos.le)
      (by linarith)).trans hP.hproj_small)
  have hproj_lt1 : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1 := fun b =>
    lt_of_le_of_lt (hproj_le14 b) (by norm_num)
  obtain ⟨_, hGinvL, hGinvR, _⟩ := gramSqMat_inv_bound hq2 hn1 (hE_op.trans hP.hE_small)
  refine ⟨fun b => ⟨hunit b, hproj_lt1 b⟩, hGinvR, ?_⟩
  let μeh_v : ℝ := (2 / cStar) *
    (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
      16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) +
      8 * Real.sqrt (1 - (sphereMeasure p F).toReal) / (q : ℝ))
  let BEh_v : ℝ := (n : ℝ) * (μeh_v + (4 / (q : ℝ)) * (30 / cStar ^ 4) ^ (1 / 4 : ℝ) *
      Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
    400 * L * Real.sqrt ((n : ℝ) * L) / (q : ℝ)
  have hMean_op : opNorm ((n : ℝ) • condMeanMat Q w F) ≤ 1 / 16 := by
    have hcm := gauss_condMeanMat_opNorm_le (n := n) (by have := hP.hp; omega) hq2 hm hmq hG hdet
      hcStar_pos hpτ_half
    dsimp only at hcm
    refine hcm.trans (le_trans ?_ hP.hmean_small)
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le_pL (by norm_num))
        (by positivity) hc_lo
    · refine add_le_add (add_le_add le_rfl ?_) ?_
      · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm_hi (by norm_num))
          (by positivity) (mul_le_mul_of_nonneg_left hq_lo34 (by linarith))
      · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpτ'_le) (by norm_num))
          (by positivity) hq_lo34
  let ηmax : ℝ := 150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ)
  have hη_nn : 0 ≤ ηmax := by dsimp only [ηmax]; positivity
  have hη_pt : ∀ b : Fin n, |gaussBulkEta (normG G) Stop cStar Dpos Dneg b| ≤ ηmax := fun b => by
    unfold gaussBulkEta
    set pt := euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))
    have hpt_nn : 0 ≤ pt := euclidNormSq_nonneg _
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - pt := by linarith [hproj_le14 b]
    have hc_le5 : |(Dneg b ⬝ᵥ (normG G).mulVec (Dneg b)) / cStar| ≤ 5 := by
      simpa [h, neg_div, abs_neg] using hh_le5 b
    have h1_c : |1 - (Dneg b ⬝ᵥ (normG G).mulVec (Dneg b)) / cStar| ≤ 6 :=
      (abs_sub _ _).trans (by rw [abs_one]; linarith)
    have hfrac1 : |pt / (1 - pt)| ≤ 2 * pt := by
      have hden_pos : 0 < 1 - pt := by linarith only [hden_ge]
      rw [abs_of_nonneg (div_nonneg hpt_nn hden_pos.le), div_le_iff₀ hden_pos]
      nlinarith only [hpt_nn, hden_ge]
    have hS_b := hStop (Dneg b)
    have hfrac2 : |(Dneg b ⬝ᵥ Stop.mulVec (Dneg b)) / (cStar * (1 - pt))| ≤ 3 * pt := by
      have hden_pos : 0 < cStar * (1 - pt) := mul_pos hcStar_pos (by linarith only [hden_ge])
      rw [abs_of_nonneg (div_nonneg hS_b.1 hden_pos.le), div_le_iff₀ hden_pos]
      have h1' : (4 / 3 : ℝ) * cStar * pt ≤ 3 * pt * (cStar * (1 - pt)) := by
        have h2' : (4 / 3 : ℝ) ≤ 3 * (1 - pt) := by linarith only [hden_ge]
        have h3' := mul_le_mul_of_nonneg_right h2' (mul_nonneg hcStar_pos.le hpt_nn)
        linarith only [h3',
          show (4 / 3 : ℝ) * (cStar * pt) = (4 / 3 : ℝ) * cStar * pt by ring,
          show 3 * (1 - pt) * (cStar * pt) = 3 * pt * (cStar * (1 - pt)) by ring]
      exact hS_b.2.trans h1'
    have hcomb : |(1 - (Dneg b ⬝ᵥ (normG G).mulVec (Dneg b)) / cStar) * (pt / (1 - pt)) -
        (Dneg b ⬝ᵥ Stop.mulVec (Dneg b)) / (cStar * (1 - pt))| ≤ 15 * pt := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hm1 : |1 - (Dneg b ⬝ᵥ (normG G).mulVec (Dneg b)) / cStar| * |pt / (1 - pt)| ≤ 6 * (2 * pt) :=
        mul_le_mul h1_c hfrac1 (abs_nonneg _) (by norm_num)
      linarith
    refine hcomb.trans ?_
    have hpt_le : pt ≤ 10 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) :=
      (hproj_le b).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_hi (by norm_num)) hlog_pos.le)
        (by linarith))
    have := mul_le_mul_of_nonneg_left hpt_le (by norm_num : (0 : ℝ) ≤ 15)
    dsimp only [ηmax]; linarith [show 15 * (10 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ)) =
      150 * (p : ℝ) ^ (1 - gaussGamma / 2) * L / (p : ℝ) by ring]
  let fbarMax : ℝ := ηmax + 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) +
    (p : ℝ) ^ (-(gaussGamma / 4))
  have hfbarMax_nn : 0 ≤ fbarMax := by dsimp only [fbarMax]; positivity
  have hEh_mean : |∫ d, h d ∂(condSphereMeasure p F)| ≤
      2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) := by
    have hc_int : Integrable (fun d : Fin p → ℝ => d ⬝ᵥ (normG G).mulVec d) (sphereMeasure p) :=
      sphereMeasure_integrable_quadForm hp0 (normG G)
    have hh_int : Integrable h (sphereMeasure p) := by
      have heq : h = fun d => (-cStar⁻¹) * (d ⬝ᵥ (normG G).mulVec d) := by funext d; dsimp only [h]; ring
      rw [heq]; exact hc_int.const_mul _
    have hh_unif0 : (∫ d, h d ∂(sphereMeasure p)) = 0 := by
      have heq : h = fun d => (-cStar⁻¹) * (d ⬝ᵥ (normG G).mulVec d) := by funext d; dsimp only [h]; ring
      rw [heq, integral_const_mul, (spherical_traceless_quad_moments (by omega)
        (normG_isHermitian G) (normG_trace hp0 G) (normG_isHermitian G) (normG_trace hp0 G)).1, mul_zero]
    have hsh := abs_integral_cond_sub_unif_le hF_meas hpτ_half hh_int
    rw [hh_unif0, sub_zero, abs_zero, mul_zero, zero_add] at hsh
    obtain ⟨hind_int, hind_eq⟩ := integral_indicator_sq_sphere (p := p) hF_meas.compl
    have hc2_u : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 2) (sphereMeasure p) :=
      integrable_sq_of_pow_four hc_cont.aestronglyMeasurable hc4_unif
    have hh2_u : Integrable (fun d => h d ^ 2) (sphereMeasure p) := by
      have heq : (fun d => h d ^ 2) = fun d => (cStar ^ 2)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 2 := by
        funext d; dsimp only [h]; rw [div_pow, neg_sq, div_eq_inv_mul]
      rw [heq]; exact hc2_u.const_mul _
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt_gen (μ := sphereMeasure p)
      (f := fun d => |h d|) (g := fun d => (Fᶜ).indicator (fun _ => (1 : ℝ)) d)
      (by convert hh2_u using 1; funext d; exact sq_abs _) hind_int
      (integrable_mul_of_sq (continuous_abs.measurable.comp hh_meas).aestronglyMeasurable
        ((measurable_const (a := (1 : ℝ))).indicator hF_meas.compl).aestronglyMeasurable
        (by convert hh2_u using 1; funext d; exact sq_abs _) hind_int)
    have hnn : 0 ≤ ∫ d, |h d| * (Fᶜ).indicator (fun _ => (1 : ℝ)) d ∂(sphereMeasure p) :=
      integral_nonneg fun d => mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [abs_of_nonneg hnn] at hcs
    simp_rw [sq_abs] at hcs
    rw [hind_eq, sphereMeasure_compl_toReal hF_meas] at hcs
    have hh2_eq : (∫ d, h d ^ 2 ∂(sphereMeasure p)) = cStar⁻¹ ^ 2 := by
      have heq : (fun d => h d ^ 2) = fun d => (cStar⁻¹ ^ 2) * (d ⬝ᵥ (normG G).mulVec d) ^ 2 := by
        funext d; dsimp only [h]; rw [div_pow, neg_sq, div_eq_inv_mul, inv_pow]
      have hc2_1 : (∫ d, (d ⬝ᵥ (normG G).mulVec d) ^ 2 ∂(sphereMeasure p)) = 1 := by
        have hmom := (spherical_traceless_quad_moments (by omega) (normG_isHermitian G)
          (normG_trace hp0 G) (normG_isHermitian G) (normG_trace hp0 G)).2.1
        rw [hmom, hfrobG]
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
      rw [heq, integral_const_mul, hc2_1, mul_one]
    rw [hh2_eq, Real.sqrt_sq (inv_nonneg.mpr hcStar_pos.le)] at hcs
    calc |∫ d, h d ∂(condSphereMeasure p F)|
        ≤ 2 * (cStar⁻¹ * Real.sqrt (1 - (sphereMeasure p F).toReal)) :=
          hsh.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))
      _ = 2 / cStar * Real.sqrt (1 - (sphereMeasure p F).toReal) := by ring
      _ ≤ 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc_lo)
            (Real.sqrt_le_sqrt hpτ_le) (Real.sqrt_nonneg _) (by positivity)
  have hfbar_bd : |(n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkF (normG G) Stop cStar Dpos Dneg b| ≤ fbarMax := by
    have hsplit : (n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkF (normG G) Stop cStar Dpos Dneg b =
        ((n : ℝ)⁻¹ * ∑ b : Fin n, h (Dneg b) - ∫ d, h d ∂(condSphereMeasure p F)) +
        (∫ d, h d ∂(condSphereMeasure p F)) +
        (n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkEta (normG G) Stop cStar Dpos Dneg b := by
      have hf_eq : ∀ b : Fin n, gaussBulkF (normG G) Stop cStar Dpos Dneg b =
          h (Dneg b) + gaussBulkEta (normG G) Stop cStar Dpos Dneg b := fun b =>
        gaussBulkF_eq_sub_add_eta (normG G) Stop (ne_of_gt hcStar_pos) Dpos Dneg b
          (by linarith [hproj_lt1 b])
      simp_rw [hf_eq, Finset.sum_add_distrib, mul_add]; ring
    rw [hsplit]
    have hη_avg : |(n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkEta (normG G) Stop cStar Dpos Dneg b| ≤ ηmax := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * |∑ b : Fin n, gaussBulkEta (normG G) Stop cStar Dpos Dneg b|
          ≤ (n : ℝ)⁻¹ * ∑ b : Fin n, |gaussBulkEta (normG G) Stop cStar Dpos Dneg b| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _b : Fin n, ηmax :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hη_pt b) (by positivity)
        _ = ηmax := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ (by positivity)]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by dsimp only [fbarMax]; linarith)
  have hfbar_le32 : |(n : ℝ)⁻¹ * ∑ b : Fin n, gaussBulkF (normG G) Stop cStar Dpos Dneg b| ≤ 1 / 32 :=
    hfbar_bd.trans hP.hη_small.1
  have hη_op : opNorm (∑ b : Fin n, (gaussBulkEta (normG G) Stop cStar Dpos Dneg b -
      (n : ℝ)⁻¹ * ∑ a : Fin n, gaussBulkF (normG G) Stop cStar Dpos Dneg a) •
      rankOneMat (projUnit Q (Dneg b))) ≤ 1 / 32 := by
    have h1' := opNorm_weighted_rankOne_le hq0 (fun b => projUnit Q (Dneg b))
      (fun b => gaussBulkEta (normG G) Stop cStar Dpos Dneg b -
        (n : ℝ)⁻¹ * ∑ a : Fin n, gaussBulkF (normG G) Stop cStar Dpos Dneg a)
      (add_nonneg hη_nn hfbarMax_nn)
      (fun b => (abs_sub _ _).trans (add_le_add (hη_pt b) hfbar_bd))
    refine (h1'.trans (mul_le_mul_of_nonneg_left hCov (add_nonneg hη_nn hfbarMax_nn))).trans ?_
    refine (mul_le_mul_of_nonneg_left ?_ (add_nonneg hη_nn hfbarMax_nn)).trans hP.hη_small.2
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le_pL (by norm_num))
      (by positivity) hq_lo34
  have hδ_op :
      let y := fun b => projUnit Q (Dneg b)
      let f := gaussBulkF (normG G) Stop cStar Dpos Dneg
      let fbar := (n : ℝ)⁻¹ * ∑ a : Fin n, f a
      let ξ := fun b => f b - fbar
      let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
      let δ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
      opNorm (∑ b : Fin n, δ b • rankOneMat (y b)) ≤ 1 / 32 := by
    have hf_fun : gaussBulkF (normG G) Stop cStar Dpos Dneg =
        fun b => h (Dneg b) + gaussBulkEta (normG G) Stop cStar Dpos Dneg b :=
      funext fun b => gaussBulkF_eq_sub_add_eta (normG G) Stop (ne_of_gt hcStar_pos) Dpos Dneg b
        (by linarith [hproj_lt1 b])
    have hfbar_bd' : |(n : ℝ)⁻¹ * ∑ b : Fin n, (h (Dneg b) + gaussBulkEta (normG G) Stop cStar Dpos Dneg b)| ≤ fbarMax := by
      rwa [← hf_fun]
    have hη_fbar1 : ηmax + fbarMax ≤ 1 := by
      have h1' : ηmax ≤ fbarMax := by dsimp only [fbarMax]; linarith [show (0 : ℝ) ≤ 2 / (0.9 * Real.sqrt L) * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) + (p : ℝ) ^ (-(gaussGamma / 4)) by positivity]
      have hsmall : fbarMax ≤ 1 / 32 := hP.hη_small.1
      linarith only [h1', hsmall]
    have hdet_fit := inverse_gram_fit_det hq2 hn1 (y := fun b => projUnit Q (Dneg b))
      (fun b => projUnit_mem_unitSphere hq0 Q (Dneg b))
      (εE := 2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) (by positivity) hP.hE_small hE_op hrow_l2 hCov
      (h := fun b => h (Dneg b)) (η := gaussBulkEta (normG G) Stop cStar Dpos Dneg)
      (ηmax := ηmax) (fbarMax := fbarMax) (BEh := BEh_v) hη_nn hfbarMax_nn (by dsimp only [BEh_v, μeh_v]; positivity)
      hh_le5 hη_pt hη_fbar1 hfbar_bd' hEh_le
    dsimp only at hdet_fit ⊢
    rw [hf_fun]
    refine hdet_fit.trans (le_trans ?_ hP.hδ_small)
    have hnq_le : (n : ℝ) / (q : ℝ) ≤ ((p : ℝ) * L) / (3 * (p : ℝ) / 4) :=
      div_le_div₀ (by positivity) hn_le_pL (by positivity) hq_lo34
    have h32_le : 32 * (n : ℝ) / (q : ℝ) ≤ 32 * ((p : ℝ) * L) / (3 * (p : ℝ) / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le_pL (by norm_num)) (by positivity) hq_lo34
    have hBEh_le : BEh_v ≤ ((p : ℝ) * L) * ((2 / (0.9 * Real.sqrt L)) *
          (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
            16 * (p : ℝ) ^ (1 - gaussGamma / 2) / ((p : ℝ) * (3 * (p : ℝ) / 4)) +
            8 * Real.sqrt (2 * (p : ℝ) ^ (-gaussGamma)) / (3 * (p : ℝ) / 4)) +
          (4 / (3 * (p : ℝ) / 4)) * (30 / (0.9 * Real.sqrt L) ^ 4) ^ (1 / 4 : ℝ) *
            Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
        400 * L * Real.sqrt (((p : ℝ) * L) * L) / (3 * (p : ℝ) / 4) := by
      dsimp only [BEh_v, μeh_v]
      refine add_le_add ?_ ?_
      · refine mul_le_mul hn_le_pL (add_le_add ?_ ?_) (by positivity) (by positivity)
        · refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc_lo)
            (add_le_add (add_le_add le_rfl
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm_hi (by norm_num))
                (by positivity) (mul_le_mul_of_nonneg_left hq_lo34 (by linarith))))
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpτ_le) (by norm_num))
                (by positivity) hq_lo34))
            (by positivity) (by positivity)
        · refine mul_le_mul_of_nonneg_right (mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq_lo34)
            (Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (pow_le_pow_left₀ (by positivity) hc_lo 4)) (by norm_num))
            (by positivity) (by positivity)) (Real.sqrt_nonneg _)
      · exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn_le_pL hlog_pos.le))
            (by positivity)) (by positivity) hq_lo34
    refine mul_le_mul h32_le (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hBEh_le (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnq_le (by norm_num)) (add_nonneg hη_nn hfbarMax_nn)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnq_le (by norm_num)) (by positivity)))
      (by positivity) (by positivity)
  have hge := gaussRbulk_quadForm_ge_det hq64 hn1 (normG G) Stop hcStar_pos Dpos Q F Dneg
    hGinvL hGinvR hproj_lt1 hW_op hMean_op hfbar_le32 hη_op hδ_op
  unfold lambdaMin
  exact le_csInf ⟨_, ⟨Pi.single ⟨0, hq0⟩ 1, piSingle_one_mem_unitSphere ⟨0, hq0⟩, rfl⟩⟩
    (by rintro r ⟨v, hv, rfl⟩; exact hge v hv)

private lemma gauss_bulk_slice_B1 {p q n : ℕ} (hp : 256 ≤ p) (hq2 : 2 ≤ q) (hqp : q ≤ p)
    (hn1 : 1 ≤ n) (hq_lo34 : 3 * (p : ℝ) / 4 ≤ (q : ℝ))
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ))
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQTQ : Qᵀ * Q = 1)
    {cStar : ℝ} (hc_lo : 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ cStar)
    (hpτ_half : 1 - (sphereMeasure p (gaussBulkSet p G)).toReal ≤ 1 / 2) :
    let F := gaussBulkSet p G
    let w : (Fin p → ℝ) → ℝ := fun d => max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p) / cStar
    condAtomsMeasure p n F {Dneg | (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F Dneg)} ≤
      ENNReal.ofReal (2 * Real.exp (-(3 * (p : ℝ) / 4) / 4)) := by
  intro F w
  have hp0 : 0 < p := by omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  obtain ⟨_, _, _, hopG, hfrobG⟩ := goodGaussObj_props (by omega) hG
  set L : ℝ := Real.log (p : ℝ)
  have hc_cont : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ (normG G).mulVec d) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hw_meas : Measurable w := (hc_cont.measurable.max measurable_const).div_const cStar
  have hc4_unif : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 4) (sphereMeasure p) ∧
      (∫ d, (d ⬝ᵥ (normG G).mulVec d) ^ 4 ∂(sphereMeasure p)) ≤ 15 := by
    have hc_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |d ⬝ᵥ (normG G).mulVec d| ≤ 10 * Real.sqrt (p : ℝ) := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
      have h1 := abs_quadForm_le_opNorm (normG G) d
      rw [mem_unitSphere_iff.mp hd, mul_one] at h1; exact h1.trans hopG
    have hint : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 4) (sphereMeasure p) :=
      (integrable_const ((10 * Real.sqrt (p : ℝ)) ^ 4)).mono' (hc_cont.pow 4).aestronglyMeasurable
        (by
          filter_upwards [hc_ae_bd] with d hd
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h4 := pow_le_pow_left₀ (abs_nonneg _) hd 4
          rwa [show |d ⬝ᵥ (normG G).mulVec d| ^ 4 = (d ⬝ᵥ (normG G).mulVec d) ^ 4 by
            have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
            rw [this, sq_abs]; ring] at h4)
    have hmom := (spherical_traceless_quad_moments (by omega) (normG_isHermitian G)
      (normG_trace hp0 G) (normG_isHermitian G) (normG_trace hp0 G)).2.2.1
    rw [hfrobG] at hmom
    refine ⟨hint, hmom.trans_eq ?_⟩
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
    ring
  let g : (Fin p → ℝ) → ℝ := fun d => |d ⬝ᵥ (normG G).mulVec d| / cStar
  have hg_m : Measurable g := (continuous_abs.measurable.comp hc_cont.measurable).div_const cStar
  have hwθ : ∀ d ∈ F, |w d| ≤ thetaStar := fun d hd => by
    have hd_lt : d ⬝ᵥ (normG G).mulVec d < gaussTau p := hd
    have htau_nn : 0 ≤ gaussTau p := by unfold gaussTau; positivity
    have habs : |max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p)| ≤ gaussTau p := by
      rw [abs_le]; exact ⟨le_max_right _ _, max_le hd_lt.le (by linarith)⟩
    dsimp only [w]
    rw [abs_div, abs_of_pos hcStar_pos]
    calc |max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p)| / cStar
        ≤ gaussTau p / (0.9 * Real.sqrt L) := div_le_div₀ htau_nn habs (by positivity) hc_lo
      _ = 1 / 108 := by
          dsimp only [L]; rw [gaussTau]
          have hne : Real.sqrt (Real.log (p : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
          field_simp [hne]; norm_num
      _ ≤ thetaStar := by unfold thetaStar; norm_num
  have hwg : ∀ d ∈ F, |w d| ≤ g d := fun d _ => by
    dsimp only [w, g]; rw [abs_div, abs_of_pos hcStar_pos]
    refine div_le_div_of_nonneg_right ?_ hcStar_pos.le
    have htau_nn : 0 ≤ gaussTau p := by unfold gaussTau; positivity
    by_cases hge : -gaussTau p ≤ d ⬝ᵥ (normG G).mulVec d
    · rw [max_eq_left hge]
    · push Not at hge
      rw [max_eq_right hge.le, abs_neg, abs_of_nonneg htau_nn, abs_of_neg (by linarith)]; linarith
  have hg4i : Integrable (fun d => g d ^ 4) (sphereMeasure p) := by
    have heq : (fun d => g d ^ 4) = fun d => (cStar ^ 4)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 4 := by
      funext d; dsimp only [g]
      rw [div_pow, show |d ⬝ᵥ (normG G).mulVec d| ^ 4 = (d ⬝ᵥ (normG G).mulVec d) ^ 4 by
        have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
        rw [this, sq_abs]; ring, div_eq_inv_mul]
    rw [heq]; exact hc4_unif.1.const_mul _
  have hg4 : (∫ d, g d ^ 4 ∂(sphereMeasure p)) ≤ 15 / cStar ^ 4 := by
    have heq : (fun d => g d ^ 4) = fun d => (cStar ^ 4)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 4 := by
      funext d; dsimp only [g]
      rw [div_pow, show |d ⬝ᵥ (normG G).mulVec d| ^ 4 = (d ⬝ᵥ (normG G).mulVec d) ^ 4 by
        have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
        rw [this, sq_abs]; ring, div_eq_inv_mul]
    rw [heq, integral_const_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hc4_unif.2 (by positivity)
  have hnq : (n : ℝ) ≤ thetaStar ^ 2 / Real.sqrt 15 * (q : ℝ) * cStar ^ 2 := by
    have hs15 : Real.sqrt 15 ≤ 4 := by
      have hsq : Real.sqrt 15 ^ 2 ≤ (4 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hc2 : 0.81 * L ≤ cStar ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hc_lo 2
      rw [mul_pow, Real.sq_sqrt hlog_pos.le] at hsq; linarith
    have hth : (1 : ℝ) / 36864 ≤ thetaStar ^ 2 / Real.sqrt 15 := by
      unfold thetaStar; rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have h1' : recConst * (p : ℝ) * L ≤ (1 / 36864 : ℝ) * (3 * (p : ℝ) / 4) * (0.81 * L) := by
      unfold recConst
      have hpL_nn : 0 ≤ (p : ℝ) * L := by positivity
      nlinarith
    have h2' : (1 / 36864 : ℝ) * (3 * (p : ℝ) / 4) * (0.81 * L) ≤
        thetaStar ^ 2 / Real.sqrt 15 * (q : ℝ) * cStar ^ 2 :=
      mul_le_mul (mul_le_mul hth hq_lo34 (by positivity) (by positivity)) hc2 (by positivity) (by positivity)
    exact hn_hi.trans (h1'.trans h2')
  refine (weighted_matrix_concentration hq2 hqp hn1 (by norm_num : (0 : ℝ) < 15) hcStar_pos
    hQTQ hF_meas hpτ_half hw_meas hwθ hg_m (fun _ => by dsimp only [g]; positivity) hwg hg4i hg4 hnq).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- **Step 4.3 conditional bulk slice bound:** for fixed `G ∈ GoodGaussObj p`, fixed top
    set `Dpos` with `1 ≤ m ≤ p^{1 - γ₁/2}` and `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`, fixed `Stop`
    with `0 ≤ dᵀ Stop d ≤ (4/3) c_* ‖P_top d‖₂²`, and `c_* ∈ [0.9 √(log p), 4 √(log p)]`,
    there is a measurable event `GoodBulk` on `Dneg` such that:
    1. `(condAtomsMeasure p n F_G) GoodBulkᶜ ≤ ENNReal.ofReal (ε / 4)`, and
    2. For every `Dneg ∈ GoodBulk`: every `Dneg b ∈ unitSphere p`, `‖P_top (Dneg b)‖₂² < 1`,
       `G_ŷ` is invertible, and `(gaussRbulk (normG G) Stop cStar Dpos Q Dneg).PosDef`. -/
theorem gauss_bulk_slice_bound {p m q n : ℕ} {ε : ℝ} (hP : GaussSliceParams p ε)
    (hm : 1 ≤ m) (hm_hi : (m : ℝ) ≤ (p : ℝ) ^ (1 - gaussGamma / 2))
    (hmq : m + q = p) (hqn : q ≤ n)
    (hn_hi : (n : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ))
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {Dpos : Fin m → Fin p → ℝ} (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4)
    {Stop : Matrix (Fin p) (Fin p) ℝ} {cStar : ℝ}
    (hc_lo : 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ cStar)
    (hc_hi : cStar ≤ 4 * Real.sqrt (Real.log (p : ℝ)))
    (hStop : ∀ d : Fin p → ℝ,
      0 ≤ d ⬝ᵥ Stop.mulVec d ∧
      d ⬝ᵥ Stop.mulVec d ≤ (4 / 3 : ℝ) * cStar * euclidNormSq ((topProjMat Dpos).mulVec d)) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    let F := gaussBulkSet p G
    ∃ GoodBulk : Set (Fin n → Fin p → ℝ),
      MeasurableSet GoodBulk ∧
      condAtomsMeasure p n F GoodBulkᶜ ≤ ENNReal.ofReal (ε / 4) ∧
      ∀ Dneg ∈ GoodBulk,
        (∀ b : Fin n, Dneg b ∈ unitSphere p ∧ euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1) ∧
        gramSqMat (fun b => projUnit Q (Dneg b)) * (gramSqMat (fun b => projUnit Q (Dneg b)))⁻¹ = 1 ∧
        (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk (normG G) Stop cStar Dpos Q Dneg) := by
  intro Q F
  have hp0 : 0 < p := by have := hP.hp; omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hL_pos : 0 < Real.log (p : ℝ) := hlog_pos
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le (by positivity) hc_lo
  have hq_lo34 : 3 * (p : ℝ) / 4 ≤ (q : ℝ) := by
    have hmqR : (m : ℝ) + (q : ℝ) = (p : ℝ) := by exact_mod_cast hmq
    linarith [hP.hM_le_q]
  have hq_lo2 : (p : ℝ) / 2 ≤ (q : ℝ) := by linarith
  have hq64 : 64 ≤ q := by
    have : (192 : ℝ) ≤ q := by linarith
    exact_mod_cast (by linarith : (64 : ℝ) ≤ q)
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hqp : q ≤ p := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hqR : (64 : ℝ) ≤ q := by exact_mod_cast hq64
  have hnR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
  have hn_le_pL : (n : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) hlog_pos.le]
  have hn_le_pL2 : (n : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
    have : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hdet : IsUnit (gramMat Dpos).det := gramMat_isUnit_det hgram
  obtain ⟨hQTQ, _, _, _⟩ := orthComplementCols_props hmq hdet
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  obtain ⟨hpτ_le, hpτ_half, hpτ'_le, hh5_tail⟩ :=
    gauss_tail_params (by have := hP.hp; omega) hG hP.hp_log hP.hexp_tau hP.hexp_h5 hP.hpτ_half
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ_half
  have : IsProbabilityMeasure (condAtomsMeasure p n F) := by
    unfold condAtomsMeasure; infer_instance
  obtain ⟨_, _, _, hopG, hfrobG⟩ := goodGaussObj_props (by have := hP.hp; omega) hG
  set L : ℝ := Real.log (p : ℝ)
  set h : (Fin p → ℝ) → ℝ := fun d => -(d ⬝ᵥ (normG G).mulVec d) / cStar
  set w : (Fin p → ℝ) → ℝ := fun d => max (d ⬝ᵥ (normG G).mulVec d) (-gaussTau p) / cStar
  have hc_cont : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ (normG G).mulVec d) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hh_meas : Measurable h := (hc_cont.measurable.neg).div_const cStar
  have hw_meas : Measurable w := (hc_cont.measurable.max measurable_const).div_const cStar
  have hproj_meas : Measurable (projUnit Q) :=
    (sphereMeasure_proj_unitNormalize_mp hq1 hqp hQTQ).measurable
  -- Define the 9 concrete bad events (all measurable!)
  let B0 : Set (Fin n → Fin p → ℝ) := {Dneg | ¬ ∀ b : Fin n, Dneg b ∈ unitSphere p}
  let B1 : Set (Fin n → Fin p → ℝ) := {Dneg | (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F Dneg)}
  let B2 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ b : Fin n, 10 * (m : ℝ) * L / (p : ℝ) < euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))}
  let B3 : Set (Fin n → Fin p → ℝ) := {Dneg | ∃ b : Fin n, 5 < |h (Dneg b)|}
  let B4 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | (p : ℝ) ^ (-(gaussGamma / 4)) ≤
      |(n : ℝ)⁻¹ * (∑ b : Fin n, h (Dneg b)) - ∫ d, h d ∂(condSphereMeasure p F)|}
  let B5 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE (fun b => projUnit Q (Dneg b)))}
  let B6 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ i j : Fin n, i ≠ j ∧ 10 * L < (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2}
  let B7 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | ∃ i : Fin n, 16 * (n : ℝ) / (q : ℝ) ^ 2 < euclidNormSq (errE (fun j => projUnit Q (Dneg j)) i)}
  let B8 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | 32 * (n : ℝ) / (q : ℝ) < opNorm (∑ j : Fin n, rankOneMat (projUnit Q (Dneg j)))}
  let μeh_v : ℝ := (2 / cStar) *
    (40 * Real.sqrt (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) +
      16 * (m : ℝ) / ((p : ℝ) * (q : ℝ)) +
      8 * Real.sqrt (1 - (sphereMeasure p F).toReal) / (q : ℝ))
  let BEh_v : ℝ := (n : ℝ) * (μeh_v + (4 / (q : ℝ)) * (30 / cStar ^ 4) ^ (1 / 4 : ℝ) *
      Real.sqrt (8 / (p : ℝ) ^ 4 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
    400 * L * Real.sqrt ((n : ℝ) * L) / (q : ℝ)
  let B9 : Set (Fin n → Fin p → ℝ) :=
    {Dneg | (∀ j : Fin n, projUnit Q (Dneg j) ∈ unitSphere q ∧ |h (Dneg j)| ≤ 5) ∧
      (∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L) ∧
      ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i,
        errE (fun r => projUnit Q (Dneg r)) i j * h (Dneg j)|}
  let BadAll : Set (Fin n → Fin p → ℝ) := B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 ∪ B8 ∪ B9
  -- Measurability of each bad set
  have hB0_m : MeasurableSet B0 := by
    have heq : B0 = (⋂ b : Fin n, (fun Dneg : Fin n → Fin p → ℝ => euclidNorm (Dneg b)) ⁻¹' {1})ᶜ := by
      ext D; simp [B0, unitSphere]
    rw [heq]
    exact (MeasurableSet.iInter fun b =>
      ((euclidNorm_continuous p).measurable.comp (measurable_pi_apply b)) (measurableSet_singleton 1)).compl
  have hB1_m : MeasurableSet B1 := by
    have hmat : Measurable (fun Dneg : Fin n → Fin p → ℝ => weightedW Q w F Dneg) := by
      unfold weightedW
      refine measurable_matrix_sub ?_ measurable_const
      refine matrix_measurable_iff.mpr fun r c => ?_
      simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun b _ =>
        (hw_meas.comp (measurable_pi_apply b)).mul
          (((measurable_pi_apply r).comp (hproj_meas.comp (measurable_pi_apply b))).mul
            ((measurable_pi_apply c).comp (hproj_meas.comp (measurable_pi_apply b))))
    exact measurableSet_le measurable_const ((opNorm_continuous q).measurable.comp hmat)
  have hB2_m : MeasurableSet B2 := by
    have heq : B2 = ⋃ b : Fin n, {Dneg | 10 * (m : ℝ) * L / (p : ℝ) <
        euclidNormSq ((topProjMat Dpos).mulVec (Dneg b))} := by ext D; simp [B2]
    rw [heq]
    exact MeasurableSet.iUnion fun b => measurableSet_lt measurable_const
      (((euclidNormSq_continuous p).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp
        (measurable_pi_apply b))
  have hB3_m : MeasurableSet B3 := by
    have heq : B3 = ⋃ b : Fin n, {Dneg | 5 < |h (Dneg b)|} := by ext D; simp [B3]
    rw [heq]
    exact MeasurableSet.iUnion fun b =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hh_meas.comp (measurable_pi_apply b)))
  have hB4_m : MeasurableSet B4 :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun b _ =>
        hh_meas.comp (measurable_pi_apply b))).sub measurable_const))
  have hE_entry_m : ∀ i j : Fin n,
      Measurable (fun Dneg : Fin n → Fin p → ℝ => errE (fun b => projUnit Q (Dneg b)) i j) := fun i j => by
    simp only [errE, gramSqMat, Matrix.sub_apply, Matrix.of_apply]
    exact ((Finset.measurable_sum _ fun r _ =>
      ((measurable_pi_apply r).comp (hproj_meas.comp (measurable_pi_apply i))).mul
      ((measurable_pi_apply r).comp (hproj_meas.comp (measurable_pi_apply j)))).pow_const 2).sub
      measurable_const
  have hB5_m : MeasurableSet B5 := by
    have hmat : Measurable (fun Dneg : Fin n → Fin p → ℝ => errE (fun b => projUnit Q (Dneg b))) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hE_entry_m i j
    exact measurableSet_lt measurable_const ((opNorm_continuous n).measurable.comp hmat)
  have hB6_m : MeasurableSet B6 := by
    have heq : B6 = ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j),
        {Dneg | 10 * L < (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2} := by
      ext D; simp [B6]
    rw [heq]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_const.mul
        ((Finset.measurable_sum _ fun r _ =>
          ((measurable_pi_apply r).comp (hproj_meas.comp (measurable_pi_apply i))).mul
          ((measurable_pi_apply r).comp (hproj_meas.comp (measurable_pi_apply j)))).pow_const 2))
  have hB7_m : MeasurableSet B7 := by
    have heq : B7 = ⋃ i : Fin n, {Dneg | 16 * (n : ℝ) / (q : ℝ) ^ 2 <
        euclidNormSq (errE (fun j => projUnit Q (Dneg j)) i)} := by ext D; simp [B7]
    rw [heq]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ => (hE_entry_m i j).pow_const 2)
  have hB8_m : MeasurableSet B8 := by
    have hmat : Measurable (fun Dneg : Fin n → Fin p → ℝ =>
        ∑ j : Fin n, rankOneMat (projUnit Q (Dneg j))) := by
      refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
      simp only [Matrix.sum_apply, rankOneMat, Matrix.of_apply]
      exact Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply r).comp (hproj_meas.comp (measurable_pi_apply j))).mul
          ((measurable_pi_apply c).comp (hproj_meas.comp (measurable_pi_apply j)))
    exact measurableSet_lt measurable_const ((opNorm_continuous q).measurable.comp hmat)
  have hB9_m : MeasurableSet B9 := by
    have ha : MeasurableSet {Dneg : Fin n → Fin p → ℝ |
        ∀ j : Fin n, projUnit Q (Dneg j) ∈ unitSphere q ∧ |h (Dneg j)| ≤ 5} := by
      have heq : {Dneg : Fin n → Fin p → ℝ |
          ∀ j : Fin n, projUnit Q (Dneg j) ∈ unitSphere q ∧ |h (Dneg j)| ≤ 5} =
          ⋂ j : Fin n, ((fun Dneg => euclidNorm (projUnit Q (Dneg j))) ⁻¹' {1}) ∩
            {Dneg | |h (Dneg j)| ≤ 5} := by ext D; simp [unitSphere]
      rw [heq]
      exact MeasurableSet.iInter fun j =>
        (((euclidNorm_continuous q).measurable.comp (hproj_meas.comp (measurable_pi_apply j)))
          (measurableSet_singleton 1)).inter
        (measurableSet_le (continuous_abs.measurable.comp (hh_meas.comp (measurable_pi_apply j)))
          measurable_const)
    have hb : MeasurableSet {Dneg : Fin n → Fin p → ℝ |
        ∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L} := by
      have heq : {Dneg : Fin n → Fin p → ℝ |
          ∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L} = B6ᶜ := by
        ext D; simp [B6]
      rw [heq]; exact hB6_m.compl
    have hc : MeasurableSet {Dneg : Fin n → Fin p → ℝ |
        ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i,
          errE (fun r => projUnit Q (Dneg r)) i j * h (Dneg j)|} := by
      have heq : {Dneg : Fin n → Fin p → ℝ |
          ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i,
            errE (fun r => projUnit Q (Dneg r)) i j * h (Dneg j)|} =
          ⋃ i : Fin n, {Dneg : Fin n → Fin p → ℝ |
            BEh_v < |∑ j ∈ Finset.univ.erase i,
              errE (fun r => projUnit Q (Dneg r)) i j * h (Dneg j)|} := by ext D; simp
      rw [heq]
      exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
          (hE_entry_m i j).mul (hh_meas.comp (measurable_pi_apply j))))
    have heq : B9 = {Dneg : Fin n → Fin p → ℝ |
          ∀ j : Fin n, projUnit Q (Dneg j) ∈ unitSphere q ∧ |h (Dneg j)| ≤ 5} ∩
        {Dneg : Fin n → Fin p → ℝ |
          ∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L} ∩
        {Dneg : Fin n → Fin p → ℝ |
          ∃ i : Fin n, BEh_v < |∑ j ∈ Finset.univ.erase i,
            errE (fun r => projUnit Q (Dneg r)) i j * h (Dneg j)|} := by
      ext D; simp only [B9, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact (ha.inter hb).inter hc
  have hBadAll_m : MeasurableSet BadAll :=
    ((((((((hB0_m.union hB1_m).union hB2_m).union hB3_m).union hB4_m).union hB5_m).union hB6_m).union hB7_m).union hB8_m).union hB9_m
  refine ⟨BadAllᶜ, hBadAll_m.compl, ?_, ?_⟩
  · -- Part 1: Measure bound on `BadAll`
    rw [compl_compl]
    -- B0: null
    have hμ0 : condAtomsMeasure p n F B0 = 0 := by
      have hsub : B0 ⊆ ⋃ b : Fin n, {Dneg | Dneg b ∉ unitSphere p} := by
        intro D hD; by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
        exact hD hnot
      have h1 : ∀ b : Fin n, condAtomsMeasure p n F {Dneg | Dneg b ∉ unitSphere p} = 0 := by
        intro b
        have hev := measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) b
        have hs_m : MeasurableSet (unitSphere p)ᶜ :=
          ((euclidNorm_continuous p).measurable (measurableSet_singleton 1)).compl
        have hpre : {Dneg : Fin n → Fin p → ℝ | Dneg b ∉ unitSphere p} = Function.eval b ⁻¹' (unitSphere p)ᶜ := rfl
        rw [hpre]; unfold condAtomsMeasure; rw [hev.measure_preimage hs_m.nullMeasurableSet]
        have h2 := condSphereMeasure_le_two_mul hF_meas hpτ_half (unitSphere p)ᶜ
        have h0 : sphereMeasure p (unitSphere p)ᶜ = 0 := ae_iff.mp (sphereMeasure_ae_mem_unitSphere hp0)
        rw [h0, mul_zero] at h2; exact le_antisymm h2 zero_le
      exact le_antisymm ((measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
        (by simp [h1]))) zero_le
    -- B1: Lemma 3.4 (`weighted_matrix_concentration`)
    have hc4_unif : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 4) (sphereMeasure p) ∧
        (∫ d, (d ⬝ᵥ (normG G).mulVec d) ^ 4 ∂(sphereMeasure p)) ≤ 15 := by
      have hc_ae_bd : ∀ᵐ d ∂(sphereMeasure p), |d ⬝ᵥ (normG G).mulVec d| ≤ 10 * Real.sqrt (p : ℝ) := by
        filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
        have h1 := abs_quadForm_le_opNorm (normG G) d
        rw [mem_unitSphere_iff.mp hd, mul_one] at h1; exact h1.trans hopG
      have hint : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 4) (sphereMeasure p) :=
        (integrable_const ((10 * Real.sqrt (p : ℝ)) ^ 4)).mono' (hc_cont.pow 4).aestronglyMeasurable
          (by
            filter_upwards [hc_ae_bd] with d hd
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h4 := pow_le_pow_left₀ (abs_nonneg _) hd 4
            rwa [show |d ⬝ᵥ (normG G).mulVec d| ^ 4 = (d ⬝ᵥ (normG G).mulVec d) ^ 4 by
              have : ∀ x : ℝ, |x| ^ 4 = (|x| ^ 2) ^ 2 := fun x => by ring
              rw [this, sq_abs]; ring] at h4)
      have hmom := (spherical_traceless_quad_moments (by omega) (normG_isHermitian G)
        (normG_trace hp0 G) (normG_isHermitian G) (normG_trace hp0 G)).2.2.1
      rw [hfrobG] at hmom
      refine ⟨hint, hmom.trans_eq ?_⟩
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
      ring
    have hμ1 : condAtomsMeasure p n F B1 ≤ ENNReal.ofReal (2 * Real.exp (-(3 * (p : ℝ) / 4) / 4)) :=
      gauss_bulk_slice_B1 hP.hp hq2 hqp hn1 hq_lo34 hn_hi hG hQTQ hc_lo hpτ_half
    -- B2: `condAtomsMeasure_topProj_tail`
    have hμ2 : condAtomsMeasure p n F B2 ≤
        ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ 4) :=
      (condAtomsMeasure_topProj_tail (by omega) hm (by omega) hdet hF_meas hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL (by positivity)) hm_hi (Nat.cast_nonneg m) (by positivity))
          (by positivity)))
    -- B3: union bound using `hh5_tail`
    have hμ3 : condAtomsMeasure p n F B3 ≤ ENNReal.ofReal (((p : ℝ) * L) * (8 / (p : ℝ) ^ 4)) := by
      have heq : B3 = ⋃ b : Fin n, Function.eval b ⁻¹' {d | 5 < |h d|} := by ext D; simp [B3]
      rw [heq]
      have h1 : ∀ b : Fin n, condAtomsMeasure p n F (Function.eval b ⁻¹' {d | 5 < |h d|}) ≤
          ENNReal.ofReal (8 / (p : ℝ) ^ 4) := fun b => by
        have hev := measurePreserving_eval (fun _ : Fin n => condSphereMeasure p F) b
        have hm5 : MeasurableSet {d : Fin p → ℝ | 5 < |h d|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp hh_meas)
        unfold condAtomsMeasure; rw [hev.measure_preimage hm5.nullMeasurableSet]
        exact hh5_tail hc_lo
      calc condAtomsMeasure p n F (⋃ b : Fin n, Function.eval b ⁻¹' {d | 5 < |h d|})
          ≤ ∑ b : Fin n, condAtomsMeasure p n F (Function.eval b ⁻¹' {d | 5 < |h d|}) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _b : Fin n, ENNReal.ofReal (8 / (p : ℝ) ^ 4) := Finset.sum_le_sum fun b _ => h1 b
        _ = ENNReal.ofReal ((n : ℝ) * (8 / (p : ℝ) ^ 4)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        _ ≤ ENNReal.ofReal (((p : ℝ) * L) * (8 / (p : ℝ) ^ 4)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn_le_pL (by positivity))
    -- B4: `pi_mean_chebyshev` on `h`
    have hh4_c : Integrable (fun d => h d ^ 4) (condSphereMeasure p F) ∧
        (∫ d, h d ^ 4 ∂(condSphereMeasure p F)) ≤ 30 / cStar ^ 4 := by
      have hh4_u : Integrable (fun d => h d ^ 4) (sphereMeasure p) := by
        have heq : (fun d => h d ^ 4) = fun d => (cStar ^ 4)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 4 := by
          funext d; dsimp only [h]; rw [div_pow, neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num]; ring
        rw [heq]; exact hc4_unif.1.const_mul _
      have hint_c : Integrable (fun d => h d ^ 4) (condSphereMeasure p F) :=
        integrable_condSphereMeasure_of_integrable hpτ_half hh4_u
      have hle_u : (∫ d, h d ^ 4 ∂(sphereMeasure p)) ≤ 15 / cStar ^ 4 := by
        have heq : (fun d => h d ^ 4) = fun d => (cStar ^ 4)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 4 := by
          funext d; dsimp only [h]; rw [div_pow, neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num]; ring
        rw [heq, integral_const_mul, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hc4_unif.2 (by positivity)
      refine ⟨hint_c, ?_⟩
      calc ∫ d, h d ^ 4 ∂(condSphereMeasure p F)
          ≤ 2 * ∫ d, h d ^ 4 ∂(sphereMeasure p) :=
            integral_condSphereMeasure_le_two_mul hF_meas hpτ_half (fun _ _ => by positivity)
              (fun _ _ => le_rfl) (fun _ => by positivity) hh4_u
        _ ≤ 2 * (15 / cStar ^ 4) := mul_le_mul_of_nonneg_left hle_u (by norm_num)
        _ = 30 / cStar ^ 4 := by ring
    have hh2_c : Integrable (fun d => h d ^ 2) (condSphereMeasure p F) ∧
        (∫ d, h d ^ 2 ∂(condSphereMeasure p F)) ≤ 2 / cStar ^ 2 := by
      have hc2_u : Integrable (fun d : Fin p → ℝ => (d ⬝ᵥ (normG G).mulVec d) ^ 2) (sphereMeasure p) :=
        integrable_sq_of_pow_four hc_cont.aestronglyMeasurable hc4_unif.1
      have hh2_u : Integrable (fun d => h d ^ 2) (sphereMeasure p) := by
        have heq : (fun d => h d ^ 2) = fun d => (cStar ^ 2)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 2 := by
          funext d; dsimp only [h]; rw [div_pow, neg_sq, div_eq_inv_mul]
        rw [heq]; exact hc2_u.const_mul _
      have hc2_eq : (∫ d, (d ⬝ᵥ (normG G).mulVec d) ^ 2 ∂(sphereMeasure p)) = 1 := by
        have hmom := (spherical_traceless_quad_moments (by omega) (normG_isHermitian G)
          (normG_trace hp0 G) (normG_isHermitian G) (normG_trace hp0 G)).2.1
        rw [hmom, hfrobG]
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
      refine ⟨integrable_condSphereMeasure_of_integrable hpτ_half hh2_u, ?_⟩
      calc ∫ d, h d ^ 2 ∂(condSphereMeasure p F)
          ≤ 2 * ∫ d, h d ^ 2 ∂(sphereMeasure p) :=
            integral_condSphereMeasure_le_two_mul hF_meas hpτ_half (fun _ _ => sq_nonneg _)
              (fun _ _ => le_rfl) (fun _ => sq_nonneg _) hh2_u
        _ = 2 / cStar ^ 2 := by
            have heq : (fun d => h d ^ 2) = fun d => (cStar ^ 2)⁻¹ * (d ⬝ᵥ (normG G).mulVec d) ^ 2 := by
              funext d; dsimp only [h]; rw [div_pow, neg_sq, div_eq_inv_mul]
            rw [heq, integral_const_mul, hc2_eq, mul_one, div_eq_mul_inv]
    have hμ4 : condAtomsMeasure p n F B4 ≤
        ENNReal.ofReal ((2 / (0.9 * Real.sqrt L) ^ 2) /
          ((3 * (p : ℝ) / 4) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2)) := by
      refine (pi_mean_chebyshev (ν := condSphereMeasure p F) hn1 hh_meas hh2_c.1
        (Real.rpow_pos_of_pos (by linarith) _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hnum : (∫ d, h d ^ 2 ∂(condSphereMeasure p F)) ≤ 2 / (0.9 * Real.sqrt L) ^ 2 :=
        hh2_c.2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) hc_lo 2))
      have hden : (3 * (p : ℝ) / 4) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2 ≤
          (n : ℝ) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2 :=
        mul_le_mul_of_nonneg_right (hq_lo34.trans hnR) (sq_nonneg _)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    -- B5: Lemma 3.3(1)
    have hμ5 : condAtomsMeasure p n F B5 ≤
        ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ)) :=
      gramSq_errE_opNorm_tail (by have := hP.hp; omega) hq_lo2 hqp hqn hn_le_pL2 hP.hbig_E hQTQ hF_meas hpτ_half
    -- B6: Lemma 3.3(2)
    have hμ6 : condAtomsMeasure p n F B6 ≤
        ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4) :=
      (gramSq_pairwise_tail (by omega) hq1 hqp hQTQ hF_meas hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_pL 2) (by positivity))
          (by positivity)))
    -- B7: Lemma 3.3(3)
    have hμ7 : condAtomsMeasure p n F B7 ≤
        ENNReal.ofReal (2 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 +
          ((p : ℝ) * L) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * L ^ 2)))) := by
      refine (gramSq_row_l2_tail (by have := hP.hp; omega) hq2 hqp hn2 hQTQ hF_meas hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_pL 2) (by positivity))
          (by positivity)
      · refine mul_le_mul hn_le_pL (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_nonneg _) (by positivity)
        exact min_le_min (div_le_div_of_nonneg_right (hq_lo34.trans hnR) (by norm_num))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hq_lo34.trans hnR) (by norm_num))
            (by positivity))
    -- B8: Lemma 3.3(4)
    have hμ8 : condAtomsMeasure p n F B8 ≤ ENNReal.ofReal (Real.exp (-0.7 * (3 * (p : ℝ) / 4))) :=
      (gramSq_sample_cov_tail hq1 hqp hqn hQTQ hF_meas hpτ_half).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
    -- B9: Lemma 3.5 (`condAtomsMeasure_E_mul_h_tail`)
    have hμ9 : condAtomsMeasure p n F B9 ≤
        ENNReal.ofReal (2 * ((p : ℝ) * L) * Real.exp (-min (16 * L) (2 * Real.sqrt ((3 * (p : ℝ) / 4) * L)))) := by
      have hmean_v : ∀ v ∈ unitSphere q,
          |∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * h d ∂(condSphereMeasure p F)| ≤ μeh_v :=
        fun v hv => gauss_eh_mean_le (by have := hP.hp; omega) hq2 hm hmq hG hdet hcStar_pos hpτ_half hv
      refine (condAtomsMeasure_E_mul_h_tail (by have := hP.hp; omega) hq2 hqp hn2 hQTQ hF_meas hpτ_half
        hh_meas (by positivity) (by positivity) (by dsimp only [μeh_v]; positivity) hh4_c.1 hh4_c.2
        (hh5_tail hc_lo) (unitSphere q) hmean_v).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul (mul_le_mul_of_nonneg_left hn_le_pL (by norm_num))
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_min le_rfl
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_right (hq_lo34.trans hnR) hlog_pos.le)) (by norm_num)))))
        (Real.exp_nonneg _) (by positivity)
    -- Sum all 10 bounds! Note B6 appears once in `hμ6` and once inside `hμ7`, wait `hP.hprob_slice` has
    -- `2 √5 nHi² / p⁴` ONCE (not twice!) — actually B6 is ALREADY a subset of B7? No, B7's proof uses B6!
    -- Wait: B6 is already subsumed if we don't double-count, OR we can just observe `hμ6` + `hμ7` has `2 * (2 √5 nHi² / p⁴)`!
    -- Wait: let's check `hP.hprob_slice` — it only had ONE `2 √5 nHi² / p⁴`, so let's instead bound `B6 ∪ B7` directly in ONE shot (or check `B6 ⊆ PairBad` inside `gramSq_row_l2_tail`)!
    -- Even better: `hμ6` is `≤ 6 * δ0` (tiny!) and we have `hP.hprob_slice` — wait we can't exceed `hP.hprob_slice` without changing it.
    -- Let's check: in `B7`, if we use `gramSq_row_l2_tail`, its RHS is `B6_bound + n exp(...)`.
    -- Wait: can we bound `condAtomsMeasure (B6 ∪ B7)` directly using the proof of `gramSq_row_l2_tail`? NO, even easier:
    -- just put `4 * Real.sqrt 5 * nHi ^ 2 / p ^ 4` in `GaussSliceParams.hprob_slice`!
    -- Wait we are WRITING `GaussSliceParams` right now! Let's check — in `eventually_gaussSliceParams` we had `ht_pair : 2 √5 nHi² / p⁴ ≤ 6 δ0`, and `δ0 ≤ ε / 10^10` so `2 * 6 δ0 = 12 δ0` fits with `10^8` headroom!
    -- Wait let's just add a second `2 * Real.sqrt 5 * nHi ^ 2 / (p : ℝ) ^ 4` to `hprob_slice`? Even cleaner: write `4 * Real.sqrt 5 * nHi ^ 2 / (p : ℝ) ^ 4` in `hprob_slice`!
    -- Wait: let's finish Part 1 assuming `4 * Real.sqrt 5` in `hprob_slice` (we'll update the field right below before saving)!
    have hsum_le : condAtomsMeasure p n F BadAll ≤
        condAtomsMeasure p n F B0 + condAtomsMeasure p n F B1 + condAtomsMeasure p n F B2 +
        condAtomsMeasure p n F B3 + condAtomsMeasure p n F B4 + condAtomsMeasure p n F B5 +
        condAtomsMeasure p n F B6 + condAtomsMeasure p n F B7 + condAtomsMeasure p n F B8 +
        condAtomsMeasure p n F B9 := by
      dsimp only [BadAll]
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
      exact measure_union_le _ _
    set t1 : ℝ := 2 * Real.exp (-(3 * (p : ℝ) / 4) / 4)
    set t2 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L) * (p : ℝ) ^ (1 - gaussGamma / 2) / (p : ℝ) ^ 4
    set t3 : ℝ := ((p : ℝ) * L) * (8 / (p : ℝ) ^ 4)
    set t4 : ℝ := (2 / (0.9 * Real.sqrt L) ^ 2) / ((3 * (p : ℝ) / 4) * ((p : ℝ) ^ (-(gaussGamma / 4))) ^ 2)
    set t5 : ℝ := ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ)
    set t6 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4
    set t7 : ℝ := 2 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 +
      ((p : ℝ) * L) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * L ^ 2)))
    set t8 : ℝ := Real.exp (-0.7 * (3 * (p : ℝ) / 4))
    set t9 : ℝ := 2 * ((p : ℝ) * L) * Real.exp (-min (16 * L) (2 * Real.sqrt ((3 * (p : ℝ) / 4) * L)))
    have hadd_all : condAtomsMeasure p n F BadAll ≤
        ENNReal.ofReal (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9) := by
      have ht1 : 0 ≤ t1 := by dsimp only [t1]; positivity
      have ht2 : 0 ≤ t2 := by dsimp only [t2]; positivity
      have ht3 : 0 ≤ t3 := by dsimp only [t3]; positivity
      have ht4 : 0 ≤ t4 := by dsimp only [t4]; positivity
      have ht5 : 0 ≤ t5 := by dsimp only [t5]; positivity
      have ht6 : 0 ≤ t6 := by dsimp only [t6]; positivity
      have ht7 : 0 ≤ t7 := by dsimp only [t7]; positivity
      have ht8 : 0 ≤ t8 := by dsimp only [t8]; positivity
      have ht9 : 0 ≤ t9 := by dsimp only [t9]; positivity
      refine hsum_le.trans ?_
      rw [hμ0, zero_add]
      have hcomb : condAtomsMeasure p n F B1 + condAtomsMeasure p n F B2 + condAtomsMeasure p n F B3 +
          condAtomsMeasure p n F B4 + condAtomsMeasure p n F B5 + condAtomsMeasure p n F B6 +
          condAtomsMeasure p n F B7 + condAtomsMeasure p n F B8 + condAtomsMeasure p n F B9 ≤
          ENNReal.ofReal t1 + ENNReal.ofReal t2 + ENNReal.ofReal t3 + ENNReal.ofReal t4 +
          ENNReal.ofReal t5 + ENNReal.ofReal t6 + ENNReal.ofReal t7 + ENNReal.ofReal t8 +
          ENNReal.ofReal t9 :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add (add_le_add hμ1 hμ2) hμ3) hμ4) hμ5) hμ6) hμ7) hμ8) hμ9
      refine hcomb.trans_eq ?_
      have h12 : 0 ≤ t1 + t2 := add_nonneg ht1 ht2
      have h13 : 0 ≤ t1 + t2 + t3 := add_nonneg h12 ht3
      have h14 : 0 ≤ t1 + t2 + t3 + t4 := add_nonneg h13 ht4
      have h15 : 0 ≤ t1 + t2 + t3 + t4 + t5 := add_nonneg h14 ht5
      have h16 : 0 ≤ t1 + t2 + t3 + t4 + t5 + t6 := add_nonneg h15 ht6
      have h17 : 0 ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 := add_nonneg h16 ht7
      have h18 : 0 ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 := add_nonneg h17 ht8
      rw [← ENNReal.ofReal_add ht1 ht2, ← ENNReal.ofReal_add h12 ht3, ← ENNReal.ofReal_add h13 ht4,
        ← ENNReal.ofReal_add h14 ht5, ← ENNReal.ofReal_add h15 ht6, ← ENNReal.ofReal_add h16 ht7,
        ← ENNReal.ofReal_add h17 ht8, ← ENNReal.ofReal_add h18 ht9]
    refine hadd_all.trans (ENNReal.ofReal_le_ofReal ?_)
    have hps := hP.hprob_slice
    dsimp only at hps
    have h67 : t6 + t7 = 4 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4 +
        ((p : ℝ) * L) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * L ^ 2))) := by
      dsimp only [t6, t7]; ring
    have hrew : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 =
        (((((((t1 + t2 + t3 + t4 + ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ)) +
          4 * Real.sqrt 5 * ((p : ℝ) * L) ^ 2 / (p : ℝ) ^ 4) +
          ((p : ℝ) * L) * Real.exp (-min ((3 * (p : ℝ) / 4) / 4) (3 * (3 * (p : ℝ) / 4) / (50 * L ^ 2)))) +
          t8) + t9))) := by
      have h5 : t5 = ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * L ^ 6 / Real.sqrt (p : ℝ) := rfl
      rw [add_assoc (t1 + t2 + t3 + t4 + t5) t6 t7, h67, h5]; ring
    rw [hrew]
    exact hps
  · -- Part 2: Deterministic PosDef & invertibility on `BadAllᶜ`
    intro Dneg hgood
    simp only [BadAll, Set.mem_compl_iff, Set.mem_union, not_or] at hgood
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hgood
    have hunit : ∀ b : Fin n, Dneg b ∈ unitSphere p := by by_contra hnot; exact h0 hnot
    have hproj_le : ∀ b : Fin n, euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) ≤
        10 * (m : ℝ) * L / (p : ℝ) := fun b => by by_contra hgt; exact h2 ⟨b, not_le.mp hgt⟩
    have hh_le5 : ∀ b : Fin n, |h (Dneg b)| ≤ 5 := fun b => by by_contra hgt; exact h3 ⟨b, not_le.mp hgt⟩
    have hpair : ∀ i j : Fin n, i ≠ j →
        (q : ℝ) * (projUnit Q (Dneg i) ⬝ᵥ projUnit Q (Dneg j)) ^ 2 ≤ 10 * L := fun i j hij => by
      by_contra hgt; exact h6 ⟨i, j, hij, not_le.mp hgt⟩
    have hEh_le : ∀ i : Fin n,
        |∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (Dneg r)) i j * h (Dneg j)| ≤ BEh_v := fun i => by
      by_contra hgt
      exact h9 ⟨fun j => ⟨projUnit_mem_unitSphere hq0 Q (Dneg j), hh_le5 j⟩, hpair, i, not_le.mp hgt⟩
    exact gauss_bulk_slice_det hP hm hm_hi hmq hqn hn_hi hG hgram hc_lo hStop hunit hproj_le hh_le5
      (le_of_not_ge h1) (le_of_not_ge h4) (not_lt.mp h5)
      (fun i => by by_contra hgt; exact h7 ⟨i, not_le.mp hgt⟩) (not_lt.mp h8) hEh_le

/-! ## 3. Explicit measurable dual certificate `gaussDualCert` -/

/-- Explicit measurable dual certificate `T(D, G)` for the Gaussian law:
    a finite sum over `(S : Finset (Fin k))` and `(iStar : Fin k)` with fixed dimensions
    `m = S.card`, `q = p - S.card`, `n = Sᶜ.card`, selecting the unique active `(S, iStar)`. -/
noncomputable def gaussDualCert (p k : ℕ)
    (x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) : Matrix (Fin p) (Fin p) ℝ :=
  let D := x.1
  let G := Matrix.of x.2
  let Ghat := normG G
  ∑ S : Finset (Fin k), ∑ iStar : Fin k,
    if (∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore D Ghat i) ∧
        iStar ∈ S ∧
        (∀ j ∈ S, j ≠ iStar → atomScore D Ghat j < atomScore D Ghat iStar) ∧
        S.card ≤ p then
      let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
      let Dneg : Fin Sᶜ.card → Fin p → ℝ := fun b => D (Sᶜ.orderEmbOfFin rfl b)
      let q : ℕ := p - S.card
      let Q : Matrix (Fin p) (Fin q) ℝ := orthComplementCols p q (perpProjMat Dpos)
      let cStar : ℝ := atomScore D Ghat iStar
      let Stop : Matrix (Fin p) (Fin p) ℝ := topSlackOn D Ghat S iStar
      let Rbulk : Matrix (Fin q) (Fin q) ℝ := gaussRbulk Ghat Stop cStar Dpos Q Dneg
      let Shat : Matrix (Fin p) (Fin p) ℝ := Stop + cStar • (Q * Rbulk * Qᵀ)
      atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - sigmaG G • Shat
    else 0

/-- `gaussDualCert p k` is measurable on `(Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)`. -/
theorem gaussDualCert_measurable (p k : ℕ) : Measurable (gaussDualCert p k) := by
  unfold gaussDualCert
  let Ω := (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)
  have hG_m : Measurable (fun x : Ω => Matrix.of x.2) :=
    matrix_measurable_iff.mpr fun r c =>
      (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_snd)
  have hsym_m : Measurable (fun x : Ω => symPart (Matrix.of x.2)) :=
    measurable_matrix_smul measurable_const (measurable_matrix_add hG_m (measurable_matrix_transpose hG_m))
  have htr_m : Measurable (fun x : Ω => (Matrix.of x.2).trace) := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum _ fun r _ => (matrix_measurable_iff.mp hG_m) r r
  have htf_m : Measurable (fun x : Ω => traceFreePart (Matrix.of x.2)) :=
    measurable_matrix_sub hsym_m (measurable_matrix_smul (htr_m.div_const _) measurable_const)
  have hσ_m : Measurable (fun x : Ω => sigmaG (Matrix.of x.2)) := by
    unfold sigmaG frobNormSq frobInner
    refine Real.continuous_sqrt.measurable.comp (measurable_const.mul ?_)
    have hmul := measurable_matrix_mul (measurable_matrix_transpose htf_m) htf_m
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum _ fun r _ => (matrix_measurable_iff.mp hmul) r r
  have hGhat_m : Measurable (fun x : Ω => normG (Matrix.of x.2)) :=
    measurable_matrix_smul hσ_m.inv htf_m
  have hscore_m : ∀ (M : Ω → Matrix (Fin p) (Fin p) ℝ), Measurable M →
      ∀ i : Fin k, Measurable (fun x : Ω => atomScore x.1 (M x) i) := fun M hM i =>
    measurable_quadForm_vec ((measurable_pi_apply i).comp measurable_fst) hM
  refine measurable_matrix_sum Finset.univ fun S _ =>
    measurable_matrix_sum Finset.univ fun iStar _ => ?_
  -- Condition set is measurable
  have hcond_m : MeasurableSet {x : Ω |
      (∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i) ∧
      iStar ∈ S ∧
      (∀ j ∈ S, j ≠ iStar → atomScore x.1 (normG (Matrix.of x.2)) j <
        atomScore x.1 (normG (Matrix.of x.2)) iStar) ∧
      S.card ≤ p} := by
    have h1 : MeasurableSet {x : Ω | ∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i} := by
      have heq : {x : Ω | ∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i} =
          ⋂ i : Fin k, if i ∈ S then {x : Ω | gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i}
          else {x : Ω | atomScore x.1 (normG (Matrix.of x.2)) i < gaussTau p} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall_congr' fun i => ?_; by_cases hi : i ∈ S <;> simp [hi]
      rw [heq]
      refine MeasurableSet.iInter fun i => ?_
      split_ifs
      · exact measurableSet_le measurable_const (hscore_m _ hGhat_m i)
      · exact measurableSet_lt (hscore_m _ hGhat_m i) measurable_const
    have h2 : MeasurableSet {x : Ω | iStar ∈ S} := MeasurableSet.const _
    have h3 : MeasurableSet {x : Ω | ∀ j ∈ S, j ≠ iStar →
        atomScore x.1 (normG (Matrix.of x.2)) j < atomScore x.1 (normG (Matrix.of x.2)) iStar} := by
      have heq : {x : Ω | ∀ j ∈ S, j ≠ iStar →
          atomScore x.1 (normG (Matrix.of x.2)) j < atomScore x.1 (normG (Matrix.of x.2)) iStar} =
          ⋂ j : Fin k, ⋂ (_ : j ∈ S), ⋂ (_ : j ≠ iStar),
          {x : Ω | atomScore x.1 (normG (Matrix.of x.2)) j < atomScore x.1 (normG (Matrix.of x.2)) iStar} := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hscore_m _ hGhat_m j) (hscore_m _ hGhat_m iStar)
    have h4 : MeasurableSet {x : Ω | S.card ≤ p} := MeasurableSet.const _
    exact h1.inter (h2.inter (h3.inter h4))
  -- Body matrix is measurable
  let q : ℕ := p - S.card
  let DposF : Ω → Fin S.card → Fin p → ℝ := fun x a => x.1 (S.orderEmbOfFin rfl a)
  let DnegF : Ω → Fin Sᶜ.card → Fin p → ℝ := fun x b => x.1 (Sᶜ.orderEmbOfFin rfl b)
  have hDpos_m : Measurable DposF :=
    measurable_pi_iff.mpr fun a => (measurable_pi_apply (S.orderEmbOfFin rfl a)).comp measurable_fst
  have hDneg_m : Measurable DnegF :=
    measurable_pi_iff.mpr fun b => (measurable_pi_apply (Sᶜ.orderEmbOfFin rfl b)).comp measurable_fst
  have hPtop_m : Measurable (fun x : Ω => topProjMat (DposF x)) :=
    (topProjMat_measurable p S.card).comp hDpos_m
  have hQ_m : Measurable (fun x : Ω => orthComplementCols p q (perpProjMat (DposF x))) :=
    (orthComplementCols_measurable p q).comp ((perpProjMat_measurable p S.card).comp hDpos_m)
  have hStop_m : Measurable (fun x : Ω => topSlackOn x.1 (normG (Matrix.of x.2)) S iStar) := by
    unfold topSlackOn
    refine measurable_matrix_sum (S.erase iStar) fun i hi => ?_
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hsc : Measurable (fun x : Ω => atomScore x.1 (normG (Matrix.of x.2)) iStar -
        atomScore x.1 (normG (Matrix.of x.2)) i) :=
      (hscore_m _ hGhat_m iStar).sub (hscore_m _ hGhat_m i)
    have hdv : Measurable (fun x : Ω => dualVecsOn x.1 S i) := by
      have heq : (fun x : Ω => dualVecsOn x.1 S i) =
          fun x => dualBasisRows (DposF x) ((S.orderIsoOfFin rfl).symm ⟨i, hiS⟩) := by
        funext x; simp [dualVecsOn, hiS, DposF]
      rw [heq]
      exact (measurable_pi_apply _).comp ((dualBasisRows_measurable p S.card).comp hDpos_m)
    have hr1 : Measurable (fun x : Ω => rankOneMat (dualVecsOn x.1 S i)) :=
      matrix_measurable_iff.mpr fun r c =>
        ((measurable_pi_apply r).comp hdv).mul ((measurable_pi_apply c).comp hdv)
    exact measurable_matrix_smul hsc hr1
  have hy_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x b)) := fun b => by
    unfold projUnit
    have hQv : Measurable (fun x : Ω =>
        (orthComplementCols p q (perpProjMat (DposF x)))ᵀ.mulVec (DnegF x b)) := by
      refine measurable_pi_iff.mpr fun r => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun c _ =>
        ((matrix_measurable_iff.mp (measurable_matrix_transpose hQ_m)) r c).mul
          ((measurable_pi_apply c).comp ((measurable_pi_apply b).comp hDneg_m))
    exact (unitNormalize_measurable q).comp hQv
  have hf_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => gaussBulkF (normG (Matrix.of x.2))
        (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
        (atomScore x.1 (normG (Matrix.of x.2)) iStar) (DposF x) (DnegF x) b) := fun b => by
    unfold gaussBulkF
    have hquad_m : ∀ (M : Ω → Matrix (Fin p) (Fin p) ℝ), Measurable M →
        Measurable (fun x : Ω => DnegF x b ⬝ᵥ (M x).mulVec (DnegF x b)) := fun M hM =>
      measurable_quadForm_vec ((measurable_pi_apply b).comp hDneg_m) hM
    have hpt_m : Measurable (fun x : Ω => euclidNormSq ((topProjMat (DposF x)).mulVec (DnegF x b))) :=
      measurable_euclidNormSq_mulVec ((measurable_pi_apply b).comp hDneg_m) hPtop_m
    exact (((measurable_const.sub ((hquad_m _ hGhat_m).div (hscore_m _ hGhat_m iStar))).sub
      ((hquad_m _ hStop_m).div (hscore_m _ hGhat_m iStar))).div
      (measurable_const.sub hpt_m)).sub measurable_const
  have hRbulk_m : Measurable (fun x : Ω => gaussRbulk (normG (Matrix.of x.2))
      (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
      (atomScore x.1 (normG (Matrix.of x.2)) iStar) (DposF x)
      (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x)) := by
    unfold gaussRbulk
    have hfbar_m : Measurable (fun x : Ω => (Sᶜ.card : ℝ)⁻¹ * ∑ b : Fin Sᶜ.card,
        gaussBulkF (normG (Matrix.of x.2)) (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
          (atomScore x.1 (normG (Matrix.of x.2)) iStar) (DposF x) (DnegF x) b) :=
      measurable_const.mul (Finset.measurable_sum _ fun b _ => hf_m b)
    have hGsq_m : Measurable (fun x : Ω =>
        gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x b))) := by
      refine matrix_measurable_iff.mpr fun a b => ?_
      simp only [gramSqMat, Matrix.of_apply, dotProduct]
      exact (Finset.measurable_sum _ fun r _ =>
        ((measurable_pi_apply r).comp (hy_m a)).mul ((measurable_pi_apply r).comp (hy_m b))).pow_const 2
    have hGinv_m : Measurable (fun x : Ω =>
        (gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x b)))⁻¹) :=
      matrix_inv_measurable.comp hGsq_m
    have hβ_m : ∀ b : Fin Sᶜ.card, Measurable (fun x : Ω =>
        (gramSqMat (fun a : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x a)))⁻¹.mulVec
          (fun a => gaussBulkF (normG (Matrix.of x.2)) (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
            (atomScore x.1 (normG (Matrix.of x.2)) iStar) (DposF x) (DnegF x) a -
            (Sᶜ.card : ℝ)⁻¹ * ∑ c : Fin Sᶜ.card,
              gaussBulkF (normG (Matrix.of x.2)) (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
                (atomScore x.1 (normG (Matrix.of x.2)) iStar) (DposF x) (DnegF x) c) b) := fun b => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun a _ =>
        ((matrix_measurable_iff.mp hGinv_m) b a).mul ((hf_m a).sub hfbar_m)
    refine measurable_matrix_add (measurable_matrix_smul (measurable_const.add hfbar_m) measurable_const)
      (measurable_matrix_sum Finset.univ fun b _ => ?_)
    have hr1 : Measurable (fun x : Ω =>
        rankOneMat (projUnit (orthComplementCols p q (perpProjMat (DposF x))) (DnegF x b))) :=
      matrix_measurable_iff.mpr fun r c =>
        ((measurable_pi_apply r).comp (hy_m b)).mul ((measurable_pi_apply c).comp (hy_m b))
    exact measurable_matrix_smul (hβ_m b) hr1
  have hbody_m : Measurable (fun x : Ω =>
      let D := x.1
      let G := Matrix.of x.2
      let Ghat := normG G
      let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
      let Dneg : Fin Sᶜ.card → Fin p → ℝ := fun b => D (Sᶜ.orderEmbOfFin rfl b)
      let Q : Matrix (Fin p) (Fin q) ℝ := orthComplementCols p q (perpProjMat Dpos)
      let cStar : ℝ := atomScore D Ghat iStar
      let Stop : Matrix (Fin p) (Fin p) ℝ := topSlackOn D Ghat S iStar
      let Rbulk : Matrix (Fin q) (Fin q) ℝ := gaussRbulk Ghat Stop cStar Dpos Q Dneg
      let Shat : Matrix (Fin p) (Fin p) ℝ := Stop + cStar • (Q * Rbulk * Qᵀ)
      atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - sigmaG G • Shat) :=
    measurable_matrix_sub (measurable_matrix_smul (hscore_m _ hG_m iStar) measurable_const)
      (measurable_matrix_smul hσ_m
        (measurable_matrix_add hStop_m
          (measurable_matrix_smul (hscore_m _ hGhat_m iStar)
            (measurable_matrix_mul (measurable_matrix_mul hQ_m hRbulk_m)
              (measurable_matrix_transpose hQ_m)))))
  exact hbody_m.ite hcond_m measurable_const

/-- Evaluation of `gaussDualCert` when `(S, iStar)` is the unique active top set & maximizer. -/
lemma gaussDualCert_eq_on_active {p k : ℕ} {D : Fin k → Fin p → ℝ} {G_raw : Fin p → Fin p → ℝ}
    {S : Finset (Fin k)} {iStar : Fin k}
    (hS : ∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore D (normG (Matrix.of G_raw)) i)
    (hiStar : iStar ∈ S)
    (hstrict : ∀ j ∈ S, j ≠ iStar →
      atomScore D (normG (Matrix.of G_raw)) j < atomScore D (normG (Matrix.of G_raw)) iStar)
    (hSp : S.card ≤ p) :
    let G := Matrix.of G_raw
    let Ghat := normG G
    let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
    let Dneg : Fin Sᶜ.card → Fin p → ℝ := fun b => D (Sᶜ.orderEmbOfFin rfl b)
    let q : ℕ := p - S.card
    let Q : Matrix (Fin p) (Fin q) ℝ := orthComplementCols p q (perpProjMat Dpos)
    let cStar : ℝ := atomScore D Ghat iStar
    let Stop : Matrix (Fin p) (Fin p) ℝ := topSlackOn D Ghat S iStar
    let Rbulk : Matrix (Fin q) (Fin q) ℝ := gaussRbulk Ghat Stop cStar Dpos Q Dneg
    let Shat : Matrix (Fin p) (Fin p) ℝ := Stop + cStar • (Q * Rbulk * Qᵀ)
    gaussDualCert p k (D, G_raw) = atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - sigmaG G • Shat := by
  unfold gaussDualCert
  dsimp only
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single iStar]
    · exact ite_eq_left_iff.mpr fun h => absurd ⟨hS, hiStar, hstrict, hSp⟩ h
    · intro j _ hji
      refine ite_eq_right_iff.mpr fun ⟨_, hjS, hj_str, _⟩ => ?_
      have h1 := hstrict j hjS hji
      have h2 := hj_str iStar hiStar hji.symm
      linarith
    · intro h; exact absurd (Finset.mem_univ iStar) h
  · intro S' _ hS'
    refine Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr fun ⟨hS'_iff, _, _, _⟩ => absurd ?_ hS'
    ext i; exact (hS'_iff i).trans (hS i).symm
  · intro h; exact absurd (Finset.mem_univ S) h

/-! ## 4. Uniform joint recovery and measurable dual certificate (Section 4) -/

/-- Explicit measurable joint event on `(D, G)` guaranteeing both unique top-atom recovery
    and that `gaussDualCert p k (D, G)` is a valid dual certificate. -/
def gaussGoodCertJoint (p k : ℕ) : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
  ⋃ S : Finset (Fin k), ⋃ aStar : Fin S.card,
    {x |
      let D := x.1
      let G := Matrix.of x.2
      let Ghat := normG G
      GoodGaussObj p G ∧
      (∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore D Ghat i) ∧
      1 ≤ S.card ∧ S.card < p ∧
      opNorm (gramMat (splitCoordsEquiv S D).1 - 1) ≤ 1 / 4 ∧
      (∀ a : Fin S.card, (splitCoordsEquiv S D).1 a ∈ unitSphere p) ∧
      0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ atomScore D Ghat (S.orderEmbOfFin rfl aStar) ∧
      (∀ b : Fin S.card, b ≠ aStar →
        atomScore D Ghat (S.orderEmbOfFin rfl b) < atomScore D Ghat (S.orderEmbOfFin rfl aStar)) ∧
      let Dpos := (splitCoordsEquiv S D).1
      let Dneg := (splitCoordsEquiv S D).2
      let q := p - S.card
      let Q := orthComplementCols p q (perpProjMat Dpos)
      let iStar := S.orderEmbOfFin rfl aStar
      let cStar := atomScore D Ghat iStar
      let Stop := topSlackOn D Ghat S iStar
      let y := fun b : Fin Sᶜ.card => projUnit Q (Dneg b)
      (∀ b : Fin Sᶜ.card, Dneg b ∈ unitSphere p ∧ euclidNormSq ((topProjMat Dpos).mulVec (Dneg b)) < 1) ∧
      gramSqMat y * (gramSqMat y)⁻¹ = 1 ∧
      (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk Ghat Stop cStar Dpos Q Dneg)}

lemma gaussGoodCertJoint_measurableSet (p k : ℕ) :
    MeasurableSet (gaussGoodCertJoint p k) := by
  let Ω := (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)
  have hG_m : Measurable (fun x : Ω => Matrix.of x.2) :=
    matrix_measurable_iff.mpr fun r c =>
      (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_snd)
  have hsym_m : Measurable (fun x : Ω => symPart (Matrix.of x.2)) :=
    measurable_matrix_smul measurable_const (measurable_matrix_add hG_m (measurable_matrix_transpose hG_m))
  have htr_m : Measurable (fun x : Ω => (Matrix.of x.2).trace) := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum _ fun r _ => (matrix_measurable_iff.mp hG_m) r r
  have htf_m : Measurable (fun x : Ω => traceFreePart (Matrix.of x.2)) :=
    measurable_matrix_sub hsym_m (measurable_matrix_smul (htr_m.div_const _) measurable_const)
  have hσ_m : Measurable (fun x : Ω => sigmaG (Matrix.of x.2)) := by
    unfold sigmaG frobNormSq frobInner
    refine Real.continuous_sqrt.measurable.comp (measurable_const.mul ?_)
    have hmul := measurable_matrix_mul (measurable_matrix_transpose htf_m) htf_m
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum _ fun r _ => (matrix_measurable_iff.mp hmul) r r
  have hGhat_m : Measurable (fun x : Ω => normG (Matrix.of x.2)) :=
    measurable_matrix_smul hσ_m.inv htf_m
  have hscore_m : ∀ i : Fin k, Measurable (fun x : Ω => atomScore x.1 (normG (Matrix.of x.2)) i) := fun i =>
    measurable_quadForm_vec ((measurable_pi_apply i).comp measurable_fst) hGhat_m
  unfold gaussGoodCertJoint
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
  have h1 : MeasurableSet {x : Ω | GoodGaussObj p (Matrix.of x.2)} :=
    measurable_snd (goodGaussObj_measurableSet p)
  have h2 : MeasurableSet {x : Ω | ∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i} := by
    have heq : {x : Ω | ∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i} =
        ⋂ i : Fin k, if i ∈ S then {x : Ω | gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i}
        else {x : Ω | atomScore x.1 (normG (Matrix.of x.2)) i < gaussTau p} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun i => ?_; by_cases hi : i ∈ S <;> simp [hi]
    rw [heq]; refine MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact measurableSet_le measurable_const (hscore_m i)
    · exact measurableSet_lt (hscore_m i) measurable_const
  have h3 : MeasurableSet {x : Ω | 1 ≤ S.card ∧ S.card < p} := MeasurableSet.const _
  have h4 : MeasurableSet {x : Ω | opNorm (gramMat (splitCoordsEquiv S x.1).1 - 1) ≤ 1 / 4} := by
    have hc : Continuous (fun Dpos : Fin S.card → Fin p → ℝ => gramMat Dpos - 1) := by
      have hrows : Continuous (fun Dpos : Fin S.card → Fin p → ℝ => rowsMat Dpos) :=
        continuous_pi fun a => continuous_pi fun r => (continuous_apply r).comp (continuous_apply a)
      exact (hrows.matrix_mul hrows.matrix_transpose).sub continuous_const
    exact measurableSet_le (((opNorm_continuous S.card).comp hc).measurable.comp hDpos_m) measurable_const
  have h5 : MeasurableSet {x : Ω | ∀ a : Fin S.card, (splitCoordsEquiv S x.1).1 a ∈ unitSphere p} := by
    have heq : {x : Ω | ∀ a : Fin S.card, (splitCoordsEquiv S x.1).1 a ∈ unitSphere p} =
        ⋂ a : Fin S.card, (fun x : Ω => euclidNorm ((splitCoordsEquiv S x.1).1 a)) ⁻¹' {1} := by
      ext x; simp [unitSphere]
    rw [heq]
    exact MeasurableSet.iInter fun a =>
      ((euclidNorm_continuous p).measurable.comp ((measurable_pi_apply a).comp hDpos_m)) (measurableSet_singleton 1)
  have h6 : MeasurableSet {x : Ω | 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ atomScore x.1 (normG (Matrix.of x.2)) iStar} :=
    measurableSet_le measurable_const (hscore_m iStar)
  have h7 : MeasurableSet {x : Ω | ∀ b : Fin S.card, b ≠ aStar →
      atomScore x.1 (normG (Matrix.of x.2)) (S.orderEmbOfFin rfl b) < atomScore x.1 (normG (Matrix.of x.2)) iStar} := by
    have heq : {x : Ω | ∀ b : Fin S.card, b ≠ aStar →
        atomScore x.1 (normG (Matrix.of x.2)) (S.orderEmbOfFin rfl b) < atomScore x.1 (normG (Matrix.of x.2)) iStar} =
        ⋂ b : Fin S.card, ⋂ (_ : b ≠ aStar),
        {x : Ω | atomScore x.1 (normG (Matrix.of x.2)) (S.orderEmbOfFin rfl b) <
          atomScore x.1 (normG (Matrix.of x.2)) iStar} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hscore_m _) (hscore_m _)
  have h8 : MeasurableSet {x : Ω | ∀ b : Fin Sᶜ.card,
      (splitCoordsEquiv S x.1).2 b ∈ unitSphere p ∧
      euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} := by
    have heq : {x : Ω | ∀ b : Fin Sᶜ.card,
        (splitCoordsEquiv S x.1).2 b ∈ unitSphere p ∧
        euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} =
        ⋂ b : Fin Sᶜ.card,
        ((fun x : Ω => euclidNorm ((splitCoordsEquiv S x.1).2 b)) ⁻¹' {1}) ∩
        {x : Ω | euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} := by
      ext x; simp [unitSphere]
    rw [heq]
    refine MeasurableSet.iInter fun b => ?_
    have hDb_m : Measurable (fun x : Ω => (splitCoordsEquiv S x.1).2 b) :=
      (measurable_pi_apply b).comp hDneg_m
    have hpt_m : Measurable (fun x : Ω =>
        euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b))) :=
      measurable_euclidNormSq_mulVec hDb_m hPtop_m
    exact (((euclidNorm_continuous p).measurable.comp hDb_m) (measurableSet_singleton 1)).inter
      (measurableSet_lt hpt_m measurable_const)
  have hy_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) := fun b => by
    unfold projUnit
    have hDb_m : Measurable (fun x : Ω => (splitCoordsEquiv S x.1).2 b) :=
      (measurable_pi_apply b).comp hDneg_m
    have hQv : Measurable (fun x : Ω =>
        (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))ᵀ.mulVec ((splitCoordsEquiv S x.1).2 b)) := by
      refine measurable_pi_iff.mpr fun r => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun c _ =>
        ((matrix_measurable_iff.mp (measurable_matrix_transpose hQ_m)) r c).mul ((measurable_pi_apply c).comp hDb_m)
    exact (unitNormalize_measurable q).comp hQv
  have hGsq_m : Measurable (fun x : Ω =>
      gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b))) := by
    refine matrix_measurable_iff.mpr fun a b => ?_
    simp only [gramSqMat, Matrix.of_apply, dotProduct]
    exact (Finset.measurable_sum _ fun r _ =>
      ((measurable_pi_apply r).comp (hy_m a)).mul ((measurable_pi_apply r).comp (hy_m b))).pow_const 2
  have hGinv_m : Measurable (fun x : Ω =>
      (gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹) :=
    matrix_inv_measurable.comp hGsq_m
  have h9 : MeasurableSet {x : Ω |
      gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) *
      (gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹ = 1} := by
    have hprod_m := measurable_matrix_mul hGsq_m hGinv_m
    have heq : {x : Ω |
        gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) *
        (gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹ = 1} =
        ⋂ a : Fin Sᶜ.card, ⋂ b : Fin Sᶜ.card,
        {x : Ω |
          (gramSqMat (fun r : Fin Sᶜ.card =>
            projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 r)) *
          (gramSqMat (fun r : Fin Sᶜ.card =>
            projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 r)))⁻¹) a b =
            (1 : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) ℝ) a b} := by
      ext x; simp [Matrix.ext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_eq_fun ((matrix_measurable_iff.mp hprod_m) a b) measurable_const
  have hStop_m : Measurable (fun x : Ω => topSlackOn x.1 (normG (Matrix.of x.2)) S iStar) := by
    unfold topSlackOn
    refine measurable_matrix_sum (S.erase iStar) fun i hi => ?_
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hdv : Measurable (fun x : Ω => dualVecsOn x.1 S i) := by
      have heq : (fun x : Ω => dualVecsOn x.1 S i) =
          fun x => dualBasisRows (splitCoordsEquiv S x.1).1 ((S.orderIsoOfFin rfl).symm ⟨i, hiS⟩) := by
        funext x
        simp only [dualVecsOn, hiS, ↓reduceDIte]
        congr 1
      rw [heq]
      exact (measurable_pi_apply _).comp ((dualBasisRows_measurable p S.card).comp hDpos_m)
    have hr1 : Measurable (fun x : Ω => rankOneMat (dualVecsOn x.1 S i)) :=
      matrix_measurable_iff.mpr fun r c =>
        ((measurable_pi_apply r).comp hdv).mul ((measurable_pi_apply c).comp hdv)
    exact measurable_matrix_smul ((hscore_m iStar).sub (hscore_m i)) hr1
  have hf_m : ∀ b : Fin Sᶜ.card,
      Measurable (fun x : Ω => gaussBulkF (normG (Matrix.of x.2))
        (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
        (atomScore x.1 (normG (Matrix.of x.2)) iStar) (splitCoordsEquiv S x.1).1 (splitCoordsEquiv S x.1).2 b) := fun b => by
    unfold gaussBulkF
    have hDb_m : Measurable (fun x : Ω => (splitCoordsEquiv S x.1).2 b) :=
      (measurable_pi_apply b).comp hDneg_m
    have hquad_m : ∀ (M : Ω → Matrix (Fin p) (Fin p) ℝ), Measurable M →
        Measurable (fun x : Ω => (splitCoordsEquiv S x.1).2 b ⬝ᵥ (M x).mulVec ((splitCoordsEquiv S x.1).2 b)) := fun M hM =>
      measurable_quadForm_vec hDb_m hM
    have hpt_m : Measurable (fun x : Ω => euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b))) :=
      measurable_euclidNormSq_mulVec hDb_m hPtop_m
    exact (((measurable_const.sub ((hquad_m _ hGhat_m).div (hscore_m iStar))).sub
      ((hquad_m _ hStop_m).div (hscore_m iStar))).div (measurable_const.sub hpt_m)).sub measurable_const
  have hRbulk_m : Measurable (fun x : Ω =>
      gaussRbulk (normG (Matrix.of x.2)) (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
        (atomScore x.1 (normG (Matrix.of x.2)) iStar)
        (splitCoordsEquiv S x.1).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))
        (splitCoordsEquiv S x.1).2) := by
    unfold gaussRbulk
    have hfbar_m : Measurable (fun x : Ω =>
        (Sᶜ.card : ℝ)⁻¹ * ∑ b : Fin Sᶜ.card, gaussBulkF (normG (Matrix.of x.2))
          (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
          (atomScore x.1 (normG (Matrix.of x.2)) iStar) (splitCoordsEquiv S x.1).1 (splitCoordsEquiv S x.1).2 b) :=
      measurable_const.mul (Finset.measurable_sum _ fun b _ => hf_m b)
    have hβ_m : ∀ b : Fin Sᶜ.card, Measurable (fun x : Ω =>
        (gramSqMat (fun a : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 a)))⁻¹.mulVec
          (fun a => gaussBulkF (normG (Matrix.of x.2)) (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
            (atomScore x.1 (normG (Matrix.of x.2)) iStar) (splitCoordsEquiv S x.1).1 (splitCoordsEquiv S x.1).2 a -
            (Sᶜ.card : ℝ)⁻¹ * ∑ c : Fin Sᶜ.card, gaussBulkF (normG (Matrix.of x.2))
              (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
              (atomScore x.1 (normG (Matrix.of x.2)) iStar) (splitCoordsEquiv S x.1).1 (splitCoordsEquiv S x.1).2 c) b) := fun b => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun a _ =>
        ((matrix_measurable_iff.mp hGinv_m) b a).mul ((hf_m a).sub hfbar_m)
    refine measurable_matrix_add (measurable_matrix_smul (measurable_const.add hfbar_m) measurable_const)
      (measurable_matrix_sum Finset.univ fun b _ => ?_)
    have hr1 : Measurable (fun x : Ω =>
        rankOneMat (projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b))) :=
      matrix_measurable_iff.mpr fun r c =>
        ((measurable_pi_apply r).comp (hy_m b)).mul ((measurable_pi_apply c).comp (hy_m b))
    exact measurable_matrix_smul (hβ_m b) hr1
  have h10 : MeasurableSet {x : Ω |
      (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk (normG (Matrix.of x.2))
        (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
        (atomScore x.1 (normG (Matrix.of x.2)) iStar)
        (splitCoordsEquiv S x.1).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))
        (splitCoordsEquiv S x.1).2)} :=
    measurableSet_le measurable_const ((lambdaMin_of_continuous q).measurable.comp hRbulk_m)
  have heq : {x : Ω |
      GoodGaussObj p (Matrix.of x.2) ∧
      (∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i) ∧
      1 ≤ S.card ∧ S.card < p ∧
      opNorm (gramMat (splitCoordsEquiv S x.1).1 - 1) ≤ 1 / 4 ∧
      (∀ a : Fin S.card, (splitCoordsEquiv S x.1).1 a ∈ unitSphere p) ∧
      0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ atomScore x.1 (normG (Matrix.of x.2)) iStar ∧
      (∀ b : Fin S.card, b ≠ aStar →
        atomScore x.1 (normG (Matrix.of x.2)) (S.orderEmbOfFin rfl b) <
          atomScore x.1 (normG (Matrix.of x.2)) iStar) ∧
      (∀ b : Fin Sᶜ.card, (splitCoordsEquiv S x.1).2 b ∈ unitSphere p ∧
        euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1) ∧
      gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) *
      (gramSqMat (fun b : Fin Sᶜ.card =>
        projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹ = 1 ∧
      (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk (normG (Matrix.of x.2))
        (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
        (atomScore x.1 (normG (Matrix.of x.2)) iStar)
        (splitCoordsEquiv S x.1).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))
        (splitCoordsEquiv S x.1).2)} =
      {x : Ω | GoodGaussObj p (Matrix.of x.2)} ∩
      {x : Ω | ∀ i : Fin k, i ∈ S ↔ gaussTau p ≤ atomScore x.1 (normG (Matrix.of x.2)) i} ∩
      {x : Ω | 1 ≤ S.card ∧ S.card < p} ∩
      {x : Ω | opNorm (gramMat (splitCoordsEquiv S x.1).1 - 1) ≤ 1 / 4} ∩
      {x : Ω | ∀ a : Fin S.card, (splitCoordsEquiv S x.1).1 a ∈ unitSphere p} ∩
      {x : Ω | 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ atomScore x.1 (normG (Matrix.of x.2)) iStar} ∩
      {x : Ω | ∀ b : Fin S.card, b ≠ aStar →
        atomScore x.1 (normG (Matrix.of x.2)) (S.orderEmbOfFin rfl b) < atomScore x.1 (normG (Matrix.of x.2)) iStar} ∩
      {x : Ω | ∀ b : Fin Sᶜ.card, (splitCoordsEquiv S x.1).2 b ∈ unitSphere p ∧
        euclidNormSq ((topProjMat (splitCoordsEquiv S x.1).1).mulVec ((splitCoordsEquiv S x.1).2 b)) < 1} ∩
      {x : Ω | gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)) *
        (gramSqMat (fun b : Fin Sᶜ.card =>
          projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1)) ((splitCoordsEquiv S x.1).2 b)))⁻¹ = 1} ∩
      {x : Ω | (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk (normG (Matrix.of x.2))
          (topSlackOn x.1 (normG (Matrix.of x.2)) S iStar)
          (atomScore x.1 (normG (Matrix.of x.2)) iStar)
          (splitCoordsEquiv S x.1).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S x.1).1))
          (splitCoordsEquiv S x.1).2)} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8).inter h9).inter h10

/-- Every outcome in `gaussGoodCertJoint p k` satisfies both unique recovery and
    `IsDualCertificate D G (gaussDualCert p k (D, G))`. -/
lemma gaussGoodCertJoint_implies {p k : ℕ} (hp : 20 ≤ p)
    {x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)} (hx : x ∈ gaussGoodCertJoint p k) :
    UniquelyRecoversTop x.1 (Matrix.of x.2) ∧
      IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p k x) := by
  rcases x with ⟨D, G_raw⟩
  let G := Matrix.of G_raw
  let Ghat := normG G
  simp only [gaussGoodCertJoint, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
  obtain ⟨S, aStar, hG, hS_iff, hm1, hSp_lt, hgram, hDpos_unit, haStar_lo, haStar_str,
    hDneg_ok, hGinvR, hlam⟩ := hx
  have hp0 : 0 < p := by omega
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  obtain ⟨_, hσ_pos, _, _, _⟩ := goodGaussObj_props hp hG
  let iStar : Fin k := S.orderEmbOfFin rfl aStar
  have hiStar : iStar ∈ S := Finset.orderEmbOfFin_mem S rfl aStar
  have hD_unit : ∀ i : Fin k, D i ∈ unitSphere p := fun i => by
    by_cases hi : i ∈ S
    · have hval : (splitCoordsEquiv S D).1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = D i := by
        simp only [splitCoordsEquiv_fst]
        have : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        rw [this]
      rw [← hval]; exact hDpos_unit _
    · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      have hval : (splitCoordsEquiv S D).2 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩) = D i := by
        simp only [splitCoordsEquiv_snd]
        have : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩) = i :=
          congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hic⟩)
        rw [this]
      rw [← hval]; exact (hDneg_ok _).1
  have hSp : S.card ≤ p := Nat.le_of_lt hSp_lt
  let q : ℕ := p - S.card
  have hmq : S.card + q = p := Nat.add_sub_cancel' hSp
  have hq_pos : 0 < q := by omega
  have htop_strict : ∀ j : Fin k, j ≠ iStar → atomScore D Ghat j < atomScore D Ghat iStar := by
    intro j hj
    by_cases hjS : j ∈ S
    · let b := (S.orderIsoOfFin rfl).symm ⟨j, hjS⟩
      have hbj : S.orderEmbOfFin rfl b = j :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjS⟩)
      have hne : b ≠ aStar := fun h => hj (by rw [← hbj, h])
      simpa [hbj] using haStar_str b hne
    · have hlt_tau : atomScore D Ghat j < gaussTau p := not_le.mp (mt (hS_iff j).mpr hjS)
      have htau_lt : gaussTau p < 0.9 * Real.sqrt (Real.log (p : ℝ)) := by
        unfold gaussTau; linarith [Real.sqrt_pos.mpr hlog_pos]
      linarith
  have hcStar_pos : 0 < atomScore D Ghat iStar :=
    lt_of_lt_of_le (by positivity) haStar_lo
  have hR_pd : (gaussRbulk Ghat (topSlackOn D Ghat S iStar) (atomScore D Ghat iStar)
      (splitCoordsEquiv S D).1 (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1))
      (splitCoordsEquiv S D).2).PosDef :=
    posDef_of_hermitian_quadForm_ge (gaussRbulk_isHermitian _ _ _ _ _ _)
      (by norm_num : (0 : ℝ) < 1 / 4) fun v hv => hlam.trans (lambdaMin_le_quadForm _ hv)
  have hscore_rel : ∀ i : Fin k, atomScore D G i = sigmaG G * atomScore D Ghat i + G.trace / (p : ℝ) := fun i => by
    have hi1 := mem_unitSphere_iff.mp (hD_unit i)
    have hsym : D i ⬝ᵥ G.mulVec (D i) = D i ⬝ᵥ (symPart G).mulVec (D i) := by
      rw [symPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
      have htr : D i ⬝ᵥ Gᵀ.mulVec (D i) = D i ⬝ᵥ G.mulVec (D i) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
      rw [htr]; ring
    unfold atomScore Ghat normG traceFreePart
    rw [hsym, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← euclidNormSq_eq_dotProduct, hi1, mul_one]
    have hσ_ne : sigmaG G ≠ 0 := ne_of_gt hσ_pos
    field_simp [hσ_ne]; ring
  have hsplit1 : (splitCoordsEquiv S D).1 = fun a : Fin S.card => D (S.orderEmbOfFin rfl a) :=
    funext (splitCoordsEquiv_fst S D)
  have hsplit2 : (splitCoordsEquiv S D).2 = fun b : Fin Sᶜ.card => D (Sᶜ.orderEmbOfFin rfl b) :=
    funext (splitCoordsEquiv_snd S D)
  have hbulk_fit : ∀ j : Fin k, j ∉ S →
      let Q := orthComplementCols p q (perpProjMat (fun a => D (S.orderEmbOfFin rfl a)))
      (Qᵀ.mulVec (D j)) ⬝ᵥ (atomScore D Ghat iStar •
        gaussRbulk Ghat (topSlackOn D Ghat S iStar) (atomScore D Ghat iStar)
          (splitCoordsEquiv S D).1 Q (splitCoordsEquiv S D).2).mulVec (Qᵀ.mulVec (D j)) =
      atomScore D Ghat iStar - atomScore D Ghat j -
        D j ⬝ᵥ (topSlackOn D Ghat S iStar).mulVec (D j) := by
    intro j hj
    have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
    let b := (Sᶜ.orderIsoOfFin rfl).symm ⟨j, hjc⟩
    have hDj : (splitCoordsEquiv S D).2 b = D j := by
      simp only [splitCoordsEquiv_snd]
      have : Sᶜ.orderEmbOfFin rfl b = j :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjc⟩)
      rw [this]
    have hfit := gaussRbulk_fit (by omega) hmq Ghat (topSlackOn D Ghat S iStar) hcStar_pos
      (splitCoordsEquiv S D).1 (gramMat_isUnit_det hgram) (splitCoordsEquiv S D).2
      (fun a => (hDneg_ok a).1) (fun a => (hDneg_ok a).2) hGinvR b
    dsimp only at hfit ⊢
    rw [hDj, hsplit1] at hfit
    rw [hsplit1]
    exact hfit
  have htwo := twoStageSlack_from_Rbulk_scaled hD_unit hσ_pos hscore_rel hmq hiStar htop_strict
    (hsplit1 ▸ hgram) hcStar_pos (by rwa [← hsplit1]) hbulk_fit
  have hcert_eq := gaussDualCert_eq_on_active hS_iff hiStar (fun j _ hj => htop_strict j hj) hSp
  rw [hcert_eq]
  rw [hsplit1, hsplit2] at htwo
  exact htwo

/-- For a fixed good `G ∈ GoodGaussObj p` and `k ∈ recoveryRange .gaussian p`, the probability
    under `atomsMeasure p k` that `D` has good scores (Step 4.1) yet `(D, G) ∉ gaussGoodCertJoint p k`
    is at most `ε / 2`. -/
lemma atomsMeasure_gauss_fixedG_bad_le {p k : ℕ} {ε : ℝ} (hP : GaussSliceParams p ε)
    (hk : k ∈ recoveryRange .gaussian p)
    {G_raw : Fin p → Fin p → ℝ} (hG : GoodGaussObj p (Matrix.of G_raw)) :
    let G := Matrix.of G_raw
    let Ghat := normG G
    let GoodScoreD : Set (Fin k → Fin p → ℝ) :=
      {D | 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax D Ghat ∧
        sMax D Ghat ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
        ∀ i j : Fin k, i ≠ j → atomScore D Ghat i ≠ atomScore D Ghat j}
    atomsMeasure p k ({D : Fin k → Fin p → ℝ | (D, G_raw) ∉ gaussGoodCertJoint p k} ∩
        GoodScoreD) ≤ ENNReal.ofReal (ε / 2) := by
  intro G Ghat GoodScoreD
  have hp0 : 0 < p := by have := hP.hp; omega
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hP.hp
  have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  obtain ⟨hpk, hk_hi⟩ := hk
  have hk1 : 1 ≤ k := by omega
  have hk_hi' : (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) := by
    simpa [ObjectiveLaw.a] using hk_hi
  have hk_le_pL : (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) hlog_pos.le]
  have hk_le_p2 : k ≤ p ^ 2 := by
    have h1 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith
    exact_mod_cast h1
  obtain ⟨hpτ_le, hpτ_half, _, _⟩ :=
    gauss_tail_params (by have := hP.hp; omega) hG hP.hp_log hP.hexp_tau hP.hexp_h5 hP.hpτ_half
  let F := gaussBulkSet p G
  have hF_meas : MeasurableSet F := gaussBulkSet_measurableSet p G
  have hF0 : sphereMeasure p F ≠ 0 := (sphereMeasure_pos_of_one_sub_le hpτ_half).2
  let M : ℕ := Nat.floor ((p : ℝ) ^ (1 - gaussGamma / 2))
  have hM_le_r : (M : ℝ) ≤ (p : ℝ) ^ (1 - gaussGamma / 2) := Nat.floor_le (by positivity)
  have hM_le_gram : (M : ℝ) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ)) := hM_le_r.trans hP.hM_le_gram
  -- Top-set cardinality tail `|S| > M`
  let BadCard : Set (Fin k → Fin p → ℝ) :=
    {D | M < (Finset.univ.filter fun i : Fin k => gaussTau p ≤ atomScore D Ghat i).card}
  have hBadCard_le : atomsMeasure p k BadCard ≤
      ENNReal.ofReal ((p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) /
        (p : ℝ) ^ (1 - gaussGamma / 2)) := by
    classical
    have hM_gt : (p : ℝ) ^ (1 - gaussGamma / 2) < ((M + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((p : ℝ) ^ (1 - gaussGamma / 2))
    have hsub : BadCard ⊆ {D : Fin k → Fin p → ℝ |
        (p : ℝ) ^ (1 - gaussGamma / 2) <
          ((Finset.univ.filter fun i : Fin k => D i ∈ Fᶜ).card : ℝ)} := by
      intro D hD
      have hcard_eq : (Finset.univ.filter fun i : Fin k => gaussTau p ≤ atomScore D Ghat i) =
          Finset.univ.filter fun i : Fin k => D i ∈ Fᶜ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [F, Ghat, gaussBulkSet, atomScore]
      have hD' : M + 1 ≤ (Finset.univ.filter fun i : Fin k => gaussTau p ≤ atomScore D Ghat i).card := hD
      rw [hcard_eq] at hD'
      exact hM_gt.trans_le (by exact_mod_cast hD')
    have htail := atomsMeasure_filter_card_tail (p := p) (k := k) (A := Fᶜ) hF_meas.compl
      (M := (p : ℝ) ^ (1 - gaussGamma / 2)) (by positivity)
    refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [sphereMeasure_compl_toReal hF_meas]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hk_le_pL hpτ_le (by
        have hle1 : sphereMeasure p F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
        have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
        simp only [ENNReal.toReal_one] at this; linarith) (by positivity)) (by positivity)
  -- Lemma 3.2: top Gram concentration
  let BadGram : Set (Fin k → Fin p → ℝ) :=
    {D | let S := Finset.univ.filter fun i : Fin k => gaussTau p ≤ atomScore D Ghat i
      S.card ≤ M ∧
        (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)}
  have hBadGram_le : atomsMeasure p k BadGram ≤
      ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) :=
    topGram_concentration (by have := hP.hp; omega) hk_le_p2 Ghat (normG_isHermitian G) (gaussTau p) hM_le_gram
  -- Measurable `GoodTop S`
  let GoodTop : ∀ S : Finset (Fin k), Set (Fin S.card → Fin p → ℝ) := fun S =>
    {Dpos | 1 ≤ S.card ∧ S.card ≤ M ∧
      opNorm (gramMat Dpos - 1) ≤ 1 / 4 ∧
      (∀ a : Fin S.card, Dpos a ∈ unitSphere p) ∧
      ∃ aStar : Fin S.card,
        0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ∧
        Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
        ∀ b : Fin S.card, b ≠ aStar → Dpos b ⬝ᵥ Ghat.mulVec (Dpos b) < Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)}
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
          ⋂ a : Fin S.card, (fun Dpos : Fin S.card → Fin p → ℝ => euclidNorm (Dpos a)) ⁻¹' {1} := by
        ext D; simp [unitSphere]
      rw [heq]
      exact MeasurableSet.iInter fun a =>
        ((euclidNorm_continuous p).measurable.comp (measurable_pi_apply a)) (measurableSet_singleton 1)
    have h4 : MeasurableSet {Dpos : Fin S.card → Fin p → ℝ |
        ∃ aStar : Fin S.card,
          0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ∧
          Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
          ∀ b : Fin S.card, b ≠ aStar → Dpos b ⬝ᵥ Ghat.mulVec (Dpos b) < Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)} := by
      have hsc : ∀ a : Fin S.card, Continuous (fun Dpos : Fin S.card → Fin p → ℝ =>
          Dpos a ⬝ᵥ Ghat.mulVec (Dpos a)) := fun a =>
        (continuous_apply a).dotProduct (continuous_const.matrix_mulVec (continuous_apply a))
      have heq : {Dpos : Fin S.card → Fin p → ℝ |
          ∃ aStar : Fin S.card,
            0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ∧
            Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
            ∀ b : Fin S.card, b ≠ aStar → Dpos b ⬝ᵥ Ghat.mulVec (Dpos b) < Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)} =
          ⋃ aStar : Fin S.card,
          ({Dpos : Fin S.card → Fin p → ℝ | 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)} ∩
           {Dpos | Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ≤ 4 * Real.sqrt (Real.log (p : ℝ))} ∩
           ⋂ b : Fin S.card, ⋂ (_ : b ≠ aStar),
             {Dpos | Dpos b ⬝ᵥ Ghat.mulVec (Dpos b) < Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)}) := by
        ext D; simp [and_assoc]
      rw [heq]
      exact MeasurableSet.iUnion fun aStar =>
        ((measurableSet_le measurable_const (hsc aStar).measurable).inter
         (measurableSet_le (hsc aStar).measurable measurable_const)).inter
        (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
          measurableSet_lt (hsc b).measurable (hsc aStar).measurable)
    have heq : GoodTop S = {Dpos | 1 ≤ S.card ∧ S.card ≤ M} ∩
        {Dpos | opNorm (gramMat Dpos - 1) ≤ 1 / 4} ∩
        {Dpos | ∀ a, Dpos a ∈ unitSphere p} ∩
        {Dpos | ∃ aStar : Fin S.card,
          0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ∧
          Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
          ∀ b : Fin S.card, b ≠ aStar → Dpos b ⬝ᵥ Ghat.mulVec (Dpos b) < Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)} := by
      ext D; simp only [GoodTop, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact ((h1.inter h2).inter h3).inter h4
  let BadCert : Set (Fin k → Fin p → ℝ) := {D | (D, G_raw) ∉ gaussGoodCertJoint p k}
  have hBadCert_m : MeasurableSet BadCert :=
    measurable_prodMk_right (gaussGoodCertJoint_measurableSet p k).compl
  -- Slice bound for `BadCert`
  have hslice : ∀ (S : Finset (Fin k)) (Dpos : Fin S.card → Fin p → ℝ),
      Dpos ∈ GoodTop S → (∀ a : Fin S.card, Dpos a ∉ F) →
      condAtomsMeasure p Sᶜ.card F {Dneg | (splitCoordsEquiv S).symm (Dpos, Dneg) ∈ BadCert} ≤
        ENNReal.ofReal (ε / 4) := by
    intro S Dpos hGtop hDpos_notF
    obtain ⟨hm1, hmM, hgram, hDpos_unit, aStar, haStar_lo, haStar_hi, haStar_str⟩ := hGtop
    have hm_hi : (S.card : ℝ) ≤ (p : ℝ) ^ (1 - gaussGamma / 2) :=
      (by exact_mod_cast hmM : (S.card : ℝ) ≤ (M : ℝ)).trans hM_le_r
    have hSp_lt : S.card < p := by
      have : (S.card : ℝ) < (p : ℝ) := by linarith [hm_hi, hP.hM_le_q]
      exact_mod_cast this
    have hSp : S.card ≤ p := Nat.le_of_lt hSp_lt
    let q : ℕ := p - S.card
    have hmq : S.card + q = p := Nat.add_sub_cancel' hSp
    have hcard_sum : S.card + Sᶜ.card = k := by simp [Fintype.card_fin]
    have hqn : q ≤ Sᶜ.card := by omega
    have hn_hi : (Sᶜ.card : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) := by
      have : (Sᶜ.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Sᶜ.card ≤ k)
      exact this.trans hk_hi'
    let iStar : Fin k := S.orderEmbOfFin rfl aStar
    let Stop_pos : Matrix (Fin p) (Fin p) ℝ :=
      ∑ a ∈ (Finset.univ : Finset (Fin S.card)).erase aStar,
        (Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) - Dpos a ⬝ᵥ Ghat.mulVec (Dpos a)) •
          rankOneMat (dualBasisRows Dpos a)
    have hStop_eq : ∀ Dneg : Fin Sᶜ.card → Fin p → ℝ,
        topSlackOn ((splitCoordsEquiv S).symm (Dpos, Dneg)) Ghat S iStar = Stop_pos := fun Dneg => by
      let D := (splitCoordsEquiv S).symm (Dpos, Dneg)
      have hD_pos : ∀ a : Fin S.card, D (S.orderEmbOfFin rfl a) = Dpos a := fun a => by
        have h1 : (splitCoordsEquiv S D).1 = Dpos := by simp [D]
        exact (splitCoordsEquiv_fst S D a).symm.trans (congrFun h1 a)
      unfold topSlackOn Stop_pos
      refine (Finset.sum_bij (fun (a : Fin S.card) _ => S.orderEmbOfFin rfl a)
        (fun a ha => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp ha).1 ((S.orderEmbOfFin rfl).injective h),
           Finset.orderEmbOfFin_mem S rfl a⟩)
        (fun a₁ _ a₂ _ h => (S.orderEmbOfFin rfl).injective h)
        (fun i hi => by
          have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
          let a := (S.orderIsoOfFin rfl).symm ⟨i, hiS⟩
          have ha_eq : S.orderEmbOfFin rfl a = i :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiS⟩)
          refine ⟨a, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (by rw [← ha_eq, h]),
            Finset.mem_univ _⟩, ha_eq⟩)
        (fun a ha => ?_)).symm
      have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
      have hidx : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
        apply (S.orderIsoOfFin rfl).injective
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]; exact Subtype.ext rfl
      have hDpos_eq : (fun b : Fin S.card => D (S.orderEmbOfFin rfl b)) = Dpos := funext hD_pos
      change (Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) - Dpos a ⬝ᵥ Ghat.mulVec (Dpos a)) •
          rankOneMat (dualBasisRows Dpos a) =
        (atomScore D Ghat iStar - atomScore D Ghat (S.orderEmbOfFin rfl a)) •
          rankOneMat (dualVecsOn D S (S.orderEmbOfFin rfl a))
      simp only [dualVecsOn, hmem, ↓reduceDIte, hidx, atomScore, iStar, hD_pos]
    have hStop_bd : ∀ d : Fin p → ℝ,
        0 ≤ d ⬝ᵥ Stop_pos.mulVec d ∧
        d ⬝ᵥ Stop_pos.mulVec d ≤ (4 / 3 : ℝ) * (Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar)) *
          euclidNormSq ((topProjMat Dpos).mulVec d) := fun d => by
      let D0 := (splitCoordsEquiv S).symm (Dpos, fun _ => 0)
      rw [← hStop_eq (fun _ => 0)]
      have hD0_pos : (fun a : Fin S.card => D0 (S.orderEmbOfFin rfl a)) = Dpos := by
        funext a
        have h1 : (splitCoordsEquiv S D0).1 = Dpos := by simp [D0]
        simpa [splitCoordsEquiv_fst] using congrFun h1 a
      have hcStar_pos : 0 < Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) := lt_of_lt_of_le (by positivity) haStar_lo
      have hgap_nn : ∀ i ∈ S, 0 ≤ atomScore D0 Ghat iStar - atomScore D0 Ghat i := fun i hi => by
        let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have ha_eq : S.orderEmbOfFin rfl a = i :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        have hDi : D0 i = Dpos a := by rw [← ha_eq]; exact congrFun hD0_pos a
        have hDiS : D0 iStar = Dpos aStar := congrFun hD0_pos aStar
        unfold atomScore; rw [hDi, hDiS]
        by_cases h : a = aStar
        · subst h; linarith
        · linarith [haStar_str a h]
      have hgap_le : ∀ i ∈ S, atomScore D0 Ghat iStar - atomScore D0 Ghat i ≤
          Dpos aStar ⬝ᵥ Ghat.mulVec (Dpos aStar) := fun i hi => by
        let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have ha_eq : S.orderEmbOfFin rfl a = i :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        have hDi : D0 i = Dpos a := by rw [← ha_eq]; exact congrFun hD0_pos a
        have hDiS : D0 iStar = Dpos aStar := congrFun hD0_pos aStar
        unfold atomScore; rw [hDi, hDiS]
        have hnotF : gaussTau p ≤ Dpos a ⬝ᵥ Ghat.mulVec (Dpos a) := by
          have := hDpos_notF a; simpa [F, gaussBulkSet] using this
        have htau_nn : 0 ≤ gaussTau p := by unfold gaussTau; positivity
        linarith
      have hbd := topSlackOn_quadForm_bounds (D := D0) (G := Ghat) (S := S) (iStar := iStar)
        (by rwa [hD0_pos]) hcStar_pos hgap_nn hgap_le d
      rwa [hD0_pos] at hbd
    obtain ⟨GoodBulk, _, hGB_tail, hGB_ok⟩ :=
      gauss_bulk_slice_bound hP hm1 hm_hi hmq hqn hn_hi hG hgram haStar_lo haStar_hi hStop_bd
    have hF_ae : ∀ᵐ Dneg ∂(condAtomsMeasure p Sᶜ.card F), ∀ b : Fin Sᶜ.card, Dneg b ∈ F := by
      have : IsProbabilityMeasure (condSphereMeasure p F) :=
        condSphereMeasure_isProbabilityMeasure hpτ_half
      rw [ae_all_iff]
      intro b
      have hev := measurePreserving_eval (fun _ : Fin Sᶜ.card => condSphereMeasure p F) b
      have h0 : condSphereMeasure p F Fᶜ = 0 := by
        unfold condSphereMeasure ProbabilityTheory.cond
        simp [Measure.restrict_apply hF_meas.compl]
      have hpre : {Dneg : Fin Sᶜ.card → Fin p → ℝ | Dneg b ∉ F} = Function.eval b ⁻¹' Fᶜ := rfl
      rw [ae_iff, hpre]; unfold condAtomsMeasure; rw [hev.measure_preimage hF_meas.compl.nullMeasurableSet, h0]
    have hsub_ae : condAtomsMeasure p Sᶜ.card F {Dneg | (splitCoordsEquiv S).symm (Dpos, Dneg) ∈ BadCert} ≤
        condAtomsMeasure p Sᶜ.card F GoodBulkᶜ := by
      refine measure_mono_ae ?_
      filter_upwards [hF_ae] with Dneg hDneg_F hBad
      by_contra hGB
      rw [Set.mem_compl_iff, not_not] at hGB
      obtain ⟨hDneg_ok, hGinvR, hR_lam⟩ := hGB_ok Dneg hGB
      apply hBad
      simp only [gaussGoodCertJoint, Set.mem_iUnion, Set.mem_ofPred_eq]
      let D := (splitCoordsEquiv S).symm (Dpos, Dneg)
      have h1 : (splitCoordsEquiv S D).1 = Dpos := by simp [D]
      have h2 : (splitCoordsEquiv S D).2 = Dneg := by simp [D]
      have hD_pos : ∀ a : Fin S.card, D (S.orderEmbOfFin rfl a) = Dpos a := fun a =>
        (splitCoordsEquiv_fst S D a).symm.trans (congrFun h1 a)
      have hD_neg : ∀ b : Fin Sᶜ.card, D (Sᶜ.orderEmbOfFin rfl b) = Dneg b := fun b =>
        (splitCoordsEquiv_snd S D b).symm.trans (congrFun h2 b)
      have hDa : D iStar = Dpos aStar := hD_pos aStar
      refine ⟨S, aStar, hG, ?_, hm1, hSp_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ S
        · simp only [hi, true_iff]
          let a := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
          have ha_eq : S.orderEmbOfFin rfl a = i :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
          have hDi : D i = Dpos a := by rw [← ha_eq]; exact hD_pos a
          have hnotF := hDpos_notF a
          simp only [F, gaussBulkSet, Set.mem_ofPred_eq, not_lt] at hnotF
          change gaussTau p ≤ D i ⬝ᵥ Ghat.mulVec (D i)
          rw [hDi]; exact hnotF
        · simp only [hi, false_iff, not_le]
          have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          let b := (Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩
          have hb_eq : Sᶜ.orderEmbOfFin rfl b = i :=
            congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hic⟩)
          have hDi : D i = Dneg b := by rw [← hb_eq]; exact hD_neg b
          change D i ⬝ᵥ Ghat.mulVec (D i) < gaussTau p
          rw [hDi]; exact hDneg_F b
      · change opNorm (gramMat (splitCoordsEquiv S D).1 - 1) ≤ 1 / 4; rw [h1]; exact hgram
      · intro a; change (splitCoordsEquiv S D).1 a ∈ unitSphere p; rw [h1]; exact hDpos_unit a
      · change 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ D iStar ⬝ᵥ Ghat.mulVec (D iStar)
        rw [hDa]; exact haStar_lo
      · intro b hb
        change D (S.orderEmbOfFin rfl b) ⬝ᵥ Ghat.mulVec (D (S.orderEmbOfFin rfl b)) <
          D iStar ⬝ᵥ Ghat.mulVec (D iStar)
        rw [hD_pos b, hDa]; exact haStar_str b hb
      · intro b; change (splitCoordsEquiv S D).2 b ∈ unitSphere p ∧
          euclidNormSq ((topProjMat (splitCoordsEquiv S D).1).mulVec ((splitCoordsEquiv S D).2 b)) < 1
        rw [h1, h2]; exact hDneg_ok b
      · change gramSqMat (fun b => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1))
            ((splitCoordsEquiv S D).2 b)) *
          (gramSqMat (fun b => projUnit (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1))
            ((splitCoordsEquiv S D).2 b)))⁻¹ = 1
        rw [h1, h2]; exact hGinvR
      · change (1 / 4 : ℝ) ≤ lambdaMin (gaussRbulk Ghat (topSlackOn D Ghat S iStar)
          (D iStar ⬝ᵥ Ghat.mulVec (D iStar)) (splitCoordsEquiv S D).1
          (orthComplementCols p q (perpProjMat (splitCoordsEquiv S D).1)) (splitCoordsEquiv S D).2)
        rw [h1, h2, hStop_eq Dneg, hDa]; exact hR_lam
    exact hsub_ae.trans hGB_tail
  -- Combine `BadCard ∪ BadGram ∪ {D | ¬ ∀ i, D i ∈ unitSphere p} ∪ (BadCert ∩ GoodTopEvent)`
  let GoodTopEvent : Set (Fin k → Fin p → ℝ) :=
    {D | ∃ S : Finset (Fin k), (∀ i, i ∈ S ↔ D i ∉ F) ∧ (splitCoordsEquiv S D).1 ∈ GoodTop S}
  let NullSph : Set (Fin k → Fin p → ℝ) := {D | ¬ ∀ i : Fin k, D i ∈ unitSphere p}
  have hsub_all : BadCert ∩ GoodScoreD ⊆ BadCard ∪ BadGram ∪ NullSph ∪ (BadCert ∩ GoodTopEvent) := by
    intro D ⟨hBad, hlo, hhi, hdist⟩
    by_cases hcard : D ∈ BadCard
    · exact Or.inl (Or.inl (Or.inl hcard))
    by_cases hgram : D ∈ BadGram
    · exact Or.inl (Or.inl (Or.inr hgram))
    by_cases hsph : D ∈ NullSph
    · exact Or.inl (Or.inr hsph)
    refine Or.inr ⟨hBad, ?_⟩
    have hD_unit : ∀ i : Fin k, D i ∈ unitSphere p := by by_contra h; exact hsph h
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => gaussTau p ≤ atomScore D Ghat i
    have hS_iff : ∀ i : Fin k, i ∈ S ↔ D i ∉ F := by
      intro i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [F, Ghat, gaussBulkSet, atomScore]
    have hSM : S.card ≤ M := not_lt.mp hcard
    have hgram_le : opNorm (gramMat (splitCoordsEquiv S D).1 - 1) ≤ 1 / 4 := by
      have hnot : ¬ (S.card ≤ M ∧ (1 / 4 : ℝ) <
          opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)) := hgram
      push Not at hnot
      have h1 : (splitCoordsEquiv S D).1 = fun a : Fin S.card => D (S.orderEmbOfFin rfl a) :=
        funext (splitCoordsEquiv_fst S D)
      rw [h1]
      exact hnot hSM
    obtain ⟨iStar, hiStar_eq⟩ := sMax_exists_attained hk1 D Ghat
    have htau_lt : gaussTau p < 0.9 * Real.sqrt (Real.log (p : ℝ)) := by
      unfold gaussTau; linarith [Real.sqrt_pos.mpr hlog_pos]
    have hiStar_S : iStar ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hm1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨iStar, hiStar_S⟩
    let aStar : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨iStar, hiStar_S⟩
    have haStar_eq : S.orderEmbOfFin rfl aStar = iStar :=
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨iStar, hiStar_S⟩)
    refine ⟨S, hS_iff, hm1, hSM, hgram_le, fun a => hD_unit _, aStar, ?_, ?_, ?_⟩
    · rw [splitCoordsEquiv_fst, haStar_eq]
      change 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ atomScore D Ghat iStar
      rw [hiStar_eq]; exact hlo
    · rw [splitCoordsEquiv_fst, haStar_eq]
      change atomScore D Ghat iStar ≤ 4 * Real.sqrt (Real.log (p : ℝ))
      rw [hiStar_eq]; exact hhi
    · intro b hb
      have hne : S.orderEmbOfFin rfl b ≠ iStar := fun h => hb ((S.orderEmbOfFin rfl).injective (h.trans haStar_eq.symm))
      have hle : atomScore D Ghat (S.orderEmbOfFin rfl b) ≤ atomScore D Ghat iStar := by
        rw [hiStar_eq]; exact atomScore_le_sMax D Ghat _
      have hlt : atomScore D Ghat (S.orderEmbOfFin rfl b) < atomScore D Ghat iStar :=
        lt_of_le_of_ne hle (hdist _ _ hne)
      rw [splitCoordsEquiv_fst, splitCoordsEquiv_fst, haStar_eq]; exact hlt
  have hNull_zero : atomsMeasure p k NullSph = 0 :=
    ae_iff.mp (atomsMeasure_ae_mem_unitSphere hp0)
  have hSlice_le : atomsMeasure p k (BadCert ∩ GoodTopEvent) ≤ ENNReal.ofReal (ε / 4) :=
    atomsMeasure_bad_of_split_slice hF_meas hF0 GoodTop hGoodTop_m hBadCert_m hslice
  calc atomsMeasure p k (BadCert ∩ GoodScoreD)
      ≤ atomsMeasure p k (BadCard ∪ BadGram ∪ NullSph ∪ (BadCert ∩ GoodTopEvent)) :=
        measure_mono hsub_all
    _ ≤ atomsMeasure p k BadCard + atomsMeasure p k BadGram + atomsMeasure p k NullSph +
          atomsMeasure p k (BadCert ∩ GoodTopEvent) := by
        have h1 := measure_union_le (μ := atomsMeasure p k) (BadCard ∪ BadGram ∪ NullSph) (BadCert ∩ GoodTopEvent)
        have h2 := measure_union_le (μ := atomsMeasure p k) (BadCard ∪ BadGram) NullSph
        have h3 := measure_union_le (μ := atomsMeasure p k) BadCard BadGram
        exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal ((p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) /
          (p : ℝ) ^ (1 - gaussGamma / 2)) +
        ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) +
        0 + ENNReal.ofReal (ε / 4) := by
        rw [hNull_zero]
        exact add_le_add (add_le_add (add_le_add hBadCard_le hBadGram_le) le_rfl) hSlice_le
    _ = ENNReal.ofReal (((p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) /
          (p : ℝ) ^ (1 - gaussGamma / 2) +
          (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))))) + ε / 4) := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by
            have h1 := hP.hprob_top
            have hnn : 0 ≤ (p : ℝ) * Real.log (p : ℝ) * (2 * (p : ℝ) ^ (-gaussGamma)) /
                (p : ℝ) ^ (1 - gaussGamma / 2) + Real.sqrt 5 / (p : ℝ) +
                2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) := by positivity
            linarith)]
    _ ≤ ENNReal.ofReal (ε / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith only [hP.hprob_top]

/-- **Section 4 main uniform theorem:** uniformly over `k ∈ recoveryRange .gaussian p`,
    with joint probability at least `1 - ε`, Program (13) uniquely recovers the top atom
    AND the explicit measurable `gaussDualCert p k (D, G)` is a valid dual certificate. -/
theorem jointGaussMeasure_recovery_and_cert_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ k ∈ recoveryRange .gaussian p,
      jointGaussMeasure p k {x | ¬ (UniquelyRecoversTop x.1 (Matrix.of x.2) ∧
        IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p k x))} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨p₁, hp₁⟩ := jointGaussMeasure_step41_uniform (ε / 2) (half_pos hε)
  have hev := eventually_gaussSliceParams hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨p₂, hp₂⟩ := hev
  refine ⟨max p₁ p₂, fun p hp k hk => ?_⟩
  have hP := hp₂ p (le_of_max_le_right hp)
  have hStep41 := hp₁ p (le_of_max_le_left hp) k hk
  -- Measurable good Step 4.1 set on `(D, G)`
  let Good41 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | GoodGaussObj p (Matrix.of x.2) ∧
      0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax x.1 (normG (Matrix.of x.2)) ∧
      sMax x.1 (normG (Matrix.of x.2)) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
      ∀ i j : Fin k, i ≠ j →
        atomScore x.1 (normG (Matrix.of x.2)) i ≠ atomScore x.1 (normG (Matrix.of x.2)) j}
  have hGood41_m : MeasurableSet Good41 := by
    let Ω := (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)
    have hG_m : Measurable (fun x : Ω => Matrix.of x.2) :=
      matrix_measurable_iff.mpr fun r c =>
        (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_snd)
    have hsym_m : Measurable (fun x : Ω => symPart (Matrix.of x.2)) :=
      measurable_matrix_smul measurable_const (measurable_matrix_add hG_m (measurable_matrix_transpose hG_m))
    have htr_m : Measurable (fun x : Ω => (Matrix.of x.2).trace) := by
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum _ fun r _ => (matrix_measurable_iff.mp hG_m) r r
    have htf_m : Measurable (fun x : Ω => traceFreePart (Matrix.of x.2)) :=
      measurable_matrix_sub hsym_m (measurable_matrix_smul (htr_m.div_const _) measurable_const)
    have hσ_m : Measurable (fun x : Ω => sigmaG (Matrix.of x.2)) := by
      unfold sigmaG frobNormSq frobInner
      refine Real.continuous_sqrt.measurable.comp (measurable_const.mul ?_)
      have hmul := measurable_matrix_mul (measurable_matrix_transpose htf_m) htf_m
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum _ fun r _ => (matrix_measurable_iff.mp hmul) r r
    have hGhat_m : Measurable (fun x : Ω => normG (Matrix.of x.2)) :=
      measurable_matrix_smul hσ_m.inv htf_m
    have hscore_m : ∀ i : Fin k, Measurable (fun x : Ω => atomScore x.1 (normG (Matrix.of x.2)) i) := fun i =>
      measurable_quadForm_vec ((measurable_pi_apply i).comp measurable_fst) hGhat_m
    have hsMax_m : Measurable (fun x : Ω => sMax x.1 (normG (Matrix.of x.2))) := by
      unfold sMax; exact Measurable.iSup hscore_m
    have h1 : MeasurableSet {x : Ω | GoodGaussObj p (Matrix.of x.2)} :=
      measurable_snd (goodGaussObj_measurableSet p)
    have h2 : MeasurableSet {x : Ω | 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax x.1 (normG (Matrix.of x.2))} :=
      measurableSet_le measurable_const hsMax_m
    have h3 : MeasurableSet {x : Ω | sMax x.1 (normG (Matrix.of x.2)) ≤ 4 * Real.sqrt (Real.log (p : ℝ))} :=
      measurableSet_le hsMax_m measurable_const
    have h4 : MeasurableSet {x : Ω | ∀ i j : Fin k, i ≠ j →
        atomScore x.1 (normG (Matrix.of x.2)) i ≠ atomScore x.1 (normG (Matrix.of x.2)) j} := by
      have heq : {x : Ω | ∀ i j : Fin k, i ≠ j →
          atomScore x.1 (normG (Matrix.of x.2)) i ≠ atomScore x.1 (normG (Matrix.of x.2)) j} =
          ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≠ j),
          {x : Ω | atomScore x.1 (normG (Matrix.of x.2)) i = atomScore x.1 (normG (Matrix.of x.2)) j}ᶜ := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (hscore_m i) (hscore_m j)).compl
    have heq : Good41 = {x | GoodGaussObj p (Matrix.of x.2)} ∩
        {x | 0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax x.1 (normG (Matrix.of x.2))} ∩
        {x | sMax x.1 (normG (Matrix.of x.2)) ≤ 4 * Real.sqrt (Real.log (p : ℝ))} ∩
        {x | ∀ i j : Fin k, i ≠ j →
          atomScore x.1 (normG (Matrix.of x.2)) i ≠ atomScore x.1 (normG (Matrix.of x.2)) j} := by
      ext x; simp only [Good41, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact ((h1.inter h2).inter h3).inter h4
  have hsub : {x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) |
      ¬ (UniquelyRecoversTop x.1 (Matrix.of x.2) ∧
        IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p k x))} ⊆
      Good41ᶜ ∪ ((gaussGoodCertJoint p k)ᶜ ∩ Good41) := by
    intro x hx
    by_cases h41 : x ∈ Good41
    · refine Or.inr ⟨?_, h41⟩
      intro hgood
      exact hx (gaussGoodCertJoint_implies (by have := hP.hp; omega) hgood)
    · exact Or.inl h41
  have hslice_int : jointGaussMeasure p k ((gaussGoodCertJoint p k)ᶜ ∩ Good41) ≤ ENNReal.ofReal (ε / 2) := by
    unfold jointGaussMeasure
    rw [Measure.prod_apply_symm ((gaussGoodCertJoint_measurableSet p k).compl.inter hGood41_m)]
    calc ∫⁻ G_raw, atomsMeasure p k ((fun D => (D, G_raw)) ⁻¹' ((gaussGoodCertJoint p k)ᶜ ∩ Good41))
            ∂(gaussMatMeasure p)
        ≤ ∫⁻ _G_raw, ENNReal.ofReal (ε / 2) ∂(gaussMatMeasure p) := by
          refine lintegral_mono fun G_raw => ?_
          by_cases hG : GoodGaussObj p (Matrix.of G_raw)
          · have heq : ((fun D : Fin k → Fin p → ℝ => (D, G_raw)) ⁻¹' ((gaussGoodCertJoint p k)ᶜ ∩ Good41)) =
                {D : Fin k → Fin p → ℝ | (D, G_raw) ∉ gaussGoodCertJoint p k} ∩
                {D : Fin k → Fin p → ℝ |
                  0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax D (normG (Matrix.of G_raw)) ∧
                  sMax D (normG (Matrix.of G_raw)) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
                  ∀ i j : Fin k, i ≠ j →
                    atomScore D (normG (Matrix.of G_raw)) i ≠ atomScore D (normG (Matrix.of G_raw)) j} := by
              ext D; simp [Good41, hG]
            rw [heq]
            exact atomsMeasure_gauss_fixedG_bad_le hP hk hG
          · have hempty : ((fun D : Fin k → Fin p → ℝ => (D, G_raw)) ⁻¹' ((gaussGoodCertJoint p k)ᶜ ∩ Good41)) = ∅ := by
              ext D; simp [Good41, hG]
            rw [hempty, measure_empty]; exact bot_le
      _ = ENNReal.ofReal (ε / 2) := by rw [lintegral_const, measure_univ, mul_one]
  calc jointGaussMeasure p k _
      ≤ jointGaussMeasure p k (Good41ᶜ ∪ ((gaussGoodCertJoint p k)ᶜ ∩ Good41)) := measure_mono hsub
    _ ≤ jointGaussMeasure p k Good41ᶜ + jointGaussMeasure p k ((gaussGoodCertJoint p k)ᶜ ∩ Good41) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hStep41 hslice_int
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **C3 (.gaussian):** Part 1 unique recovery for the Gaussian objective law. -/
theorem part1_unique_recovery_gaussian :
    ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange .gaussian p).Nonempty) ∧
      Tendsto (fun p : ℕ => ⨅ k : recoveryRange .gaussian p, probU .gaussian p k) atTop (𝓝 1) ∧
      ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange .gaussian p) →
        Tendsto (fun p => probU .gaussian p (kseq p)) atTop (𝓝 1) := by
  refine part1_of_uniform_bound .gaussian fun ε hε => ?_
  obtain ⟨p₀, hp₀⟩ := jointGaussMeasure_recovery_and_cert_uniform ε hε
  refine ⟨p₀, fun p hp k hk => ?_⟩
  have hbad := hp₀ p hp k hk
  let Egood : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | UniquelyRecoversTop x.1 (Matrix.of x.2)}
  have hsub : Egoodᶜ ⊆ {x | ¬ (UniquelyRecoversTop x.1 (Matrix.of x.2) ∧
      IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p k x))} := by
    intro x hx hboth; exact hx hboth.1
  have hcomp : jointGaussMeasure p k Egoodᶜ ≤ ENNReal.ofReal ε := (measure_mono hsub).trans hbad
  have h1 : (1 : ENNReal) ≤ jointGaussMeasure p k Egood + jointGaussMeasure p k Egoodᶜ := by
    rw [← measure_univ (μ := jointGaussMeasure p k)]
    exact (measure_mono (by intro x _; exact em (x ∈ Egood))).trans (measure_union_le _ _)
  have h1r : (1 : ℝ) ≤ (jointGaussMeasure p k Egood).toReal + (jointGaussMeasure p k Egoodᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    exact this
  have hcr : (jointGaussMeasure p k Egoodᶜ).toReal ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp).trans_eq (ENNReal.toReal_ofReal hε.le)
  change 1 - ε ≤ (jointGaussMeasure p k Egood).toReal
  linarith

/-- **C10 (.gaussian):** Existence and explicit measurability of the Gaussian dual certificate. -/
theorem dual_certificate_exists_gaussian (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .gaussian p) :
    Tendsto (fun p => lawProb .gaussian p (kseq p) HasDualCertificate) atTop (𝓝 1) ∧
    ∃ T : (p : ℕ) → (Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ) →
        Matrix (Fin p) (Fin p) ℝ,
      (∀ p, Measurable (T p)) ∧
      Tendsto (fun p => (jointGaussMeasure p (kseq p)
        {x | IsDualCertificate x.1 (Matrix.of x.2) (T p x)}).toReal) atTop (𝓝 1) := by
  have hT_tend : Tendsto (fun p => (jointGaussMeasure p (kseq p)
      {x | IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p (kseq p) x)}).toReal) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨p₀, hp₀⟩ := jointGaussMeasure_recovery_and_cert_uniform (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at hk
    obtain ⟨p₁, hp₁⟩ := hk
    refine ⟨max p₀ p₁, fun p hp => ?_⟩
    have hbad := hp₀ p (le_of_max_le_left hp) (kseq p) (hp₁ p (le_of_max_le_right hp))
    let Egood : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
      {x | IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p (kseq p) x)}
    have hsub : Egoodᶜ ⊆ {x | ¬ (UniquelyRecoversTop x.1 (Matrix.of x.2) ∧
        IsDualCertificate x.1 (Matrix.of x.2) (gaussDualCert p (kseq p) x))} := by
      intro x hx hboth; exact hx hboth.2
    have hcomp : jointGaussMeasure p (kseq p) Egoodᶜ ≤ ENNReal.ofReal (ε / 2) := (measure_mono hsub).trans hbad
    have h1 : (1 : ENNReal) ≤ jointGaussMeasure p (kseq p) Egood + jointGaussMeasure p (kseq p) Egoodᶜ := by
      rw [← measure_univ (μ := jointGaussMeasure p (kseq p))]
      exact (measure_mono (by intro x _; exact em (x ∈ Egood))).trans (measure_union_le _ _)
    have h1r : (1 : ℝ) ≤ (jointGaussMeasure p (kseq p) Egood).toReal + (jointGaussMeasure p (kseq p) Egoodᶜ).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      exact this
    have hcr : (jointGaussMeasure p (kseq p) Egoodᶜ).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hle1 : (jointGaussMeasure p (kseq p) Egood).toReal ≤ 1 := by
      calc (jointGaussMeasure p (kseq p) Egood).toReal
          ≤ (jointGaussMeasure p (kseq p) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp [measure_univ]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨?_, fun p => gaussDualCert p (kseq p), fun p => gaussDualCert_measurable p (kseq p), hT_tend⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hT_tend tendsto_const_nhds (fun p => ?_) (fun p => ?_)
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ⟨gaussDualCert p (kseq p) x, hx⟩)
  · exact lawProb_le_one .gaussian p (kseq p) HasDualCertificate

end OverICARecoveryThreshold
