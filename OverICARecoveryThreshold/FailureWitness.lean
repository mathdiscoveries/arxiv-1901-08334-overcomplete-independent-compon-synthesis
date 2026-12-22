/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.FailureStep61
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part 2 failure (C6) and Corollary 1 (C7)

Proves:
- **C6 (`part2_failure`):** for every `p ≥ 2⁶⁴` and `2⁴⁴ p (log p)^a ≤ k ≤ p(p+1)/2`,
  `1 - 1/p ≤ Pr(StrictPDBeatsAtoms)` and `R_a(p, k) ≤ 1/p`, under both the Gaussian
  (`a = 1`) and rank-one (`a = 2`) objective laws, by combining the Step 6.1 witness
  bound (`step61_witness_bound`) with Fubini slice bounds (`FailureBridge`) and
  objective/score tail bounds.
- **C7 (`corollary1_quadratic_regime`):** quadratic-regime failure for `k = ⌊α p²⌋`
  (`0 < α < 1/2`), explicit dyadic witness `p = 2^m`, `k = 2^{2m-3}` (`m ≥ 64`), and
  disproof of both the `k ≤ p²/4` and `k < p²/4` asymptotic recovery conjectures.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory
open Filter Topology

/-! ### Elementary analytic and Gaussian helpers -/

lemma exp_neg_le_div_pow_four {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h1 := pow_div_factorial_le_exp hx.le 4
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  rw [Real.exp_neg]
  have hpos : 0 < x ^ 4 / 24 := by positivity
  calc (Real.exp x)⁻¹ ≤ (x ^ 4 / 24)⁻¹ := (inv_le_inv₀ (Real.exp_pos x) hpos).mpr h1
    _ = 24 / x ^ 4 := by rw [inv_div]

lemma log_gt_44_of_ge_pow64 {p : ℕ} (hp : 2 ^ 64 ≤ p) : 44 < Real.log (p : ℝ) := by
  have hpR : (2 : ℝ) ^ 64 ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog : Real.log ((2 : ℝ) ^ 64) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) hpR
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_gt_d9
  norm_num at hlog
  linarith

lemma exp_neg_eight_log {p : ℕ} (hp : 0 < p) :
    Real.exp (-8 * Real.log (p : ℝ)) = ((p : ℝ) ^ 8)⁻¹ := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have harg : -8 * Real.log (p : ℝ) = -(((8 : ℕ) : ℝ) * Real.log (p : ℝ)) := by norm_num
  rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpR]

lemma isHermitian_smul_real {p : ℕ} (c : ℝ) {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  ext a b
  have h := congrFun (congrFun hA a) b
  simpa [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial] using
    congrArg (c * ·) h

/-- Two-sided tail of a unit projection `u ⬝ᵥ x` under `x ~ 𝒩(0, I_p)`. -/
lemma stdGauss_dot_abs_tail {p : ℕ} (hp : 0 < p) {u : Fin p → ℝ} (hu : u ∈ unitSphere p)
    {s : ℝ} (hs : 0 ≤ s) :
    stdGauss p {x : Fin p → ℝ | s ≤ |u ⬝ᵥ x|} ≤ ENNReal.ofReal (2 * Real.exp (-s ^ 2 / 2)) := by
  obtain ⟨O, hO, hOu⟩ := exists_orth_mulVec_piSingle hp hu
  have hdot : ∀ x : Fin p → ℝ, u ⬝ᵥ O.mulVec x = x ⟨0, hp⟩ := by
    intro x
    calc u ⬝ᵥ O.mulVec x
        = O.mulVec (Pi.single ⟨0, hp⟩ 1) ⬝ᵥ O.mulVec x := by rw [hOu]
      _ = (Pi.single ⟨0, hp⟩ (1 : ℝ) ᵥ* Oᵀ) ⬝ᵥ O.mulVec x := by rw [Matrix.vecMul_transpose]
      _ = Pi.single ⟨0, hp⟩ (1 : ℝ) ⬝ᵥ (Oᵀ * O).mulVec x := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = Pi.single ⟨0, hp⟩ (1 : ℝ) ⬝ᵥ x := by rw [hO, Matrix.one_mulVec]
      _ = x ⟨0, hp⟩ := by simp [dotProduct, Pi.single_apply]
  have hS_meas : MeasurableSet {x : Fin p → ℝ | s ≤ |u ⬝ᵥ x|} := by
    have hc : Continuous (fun x : Fin p → ℝ => |u ⬝ᵥ x|) :=
      (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).abs
    exact (isClosed_le continuous_const hc).measurableSet
  have hI_meas : MeasurableSet {y : ℝ | s ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hpre1 : (fun x : Fin p → ℝ => O.mulVec x) ⁻¹' {x | s ≤ |u ⬝ᵥ x|} =
      (fun x : Fin p → ℝ => x ⟨0, hp⟩) ⁻¹' {y : ℝ | s ≤ |y|} := by
    ext x
    change (s ≤ |u ⬝ᵥ O.mulVec x|) ↔ (s ≤ |x ⟨0, hp⟩|)
    rw [hdot x]
  have h1 := (stdGauss_measurePreserving_orth hO).measure_preimage hS_meas.nullMeasurableSet
  have h2 := (stdGauss_coord_law (p := p) ⟨0, hp⟩).measure_preimage hI_meas.nullMeasurableSet
  rw [← h1, hpre1, h2]
  exact gaussianReal_abs_tail_le hs

/-! ### Part 2: Gaussian objective (`a = 1`) -/

private lemma part2_failure_gaussian {p k : ℕ} (hp : 2 ^ 64 ≤ p)
    (hk : failConst * (p : ℝ) * Real.log (p : ℝ) ^ ObjectiveLaw.gaussian.a ≤ (k : ℝ))
    (hkp : 2 * k ≤ p * (p + 1)) :
    1 - 1 / (p : ℝ) ≤ lawProb .gaussian p k StrictPDBeatsAtoms ∧
      probR .gaussian p k ≤ 1 / (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hp64 : (2 : ℝ) ^ 64 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpR : (0 : ℝ) < (p : ℝ) := by linarith
  set L : ℝ := Real.log (p : ℝ) with hL_def
  have hL44 : 44 < L := log_gt_44_of_ge_pow64 hp
  have hL_pos : 0 < L := by linarith
  have hsqrtL_ge1 : 1 ≤ Real.sqrt L := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hk_low : (2 : ℝ) ^ 44 * (p : ℝ) * L ≤ (k : ℝ) := by
    simpa [failConst, ObjectiveLaw.a] using hk
  have hk_p : (2 : ℝ) ^ 44 * (p : ℝ) ≤ (k : ℝ) := by nlinarith
  have hkR : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hkp_sq : (k : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hnat : k ≤ p ^ 2 := by nlinarith
    exact_mod_cast hnat
  set t : ℝ := Real.sqrt ((k : ℝ) / (p : ℝ)) / 16384 with ht_def
  have ht_sq : t ^ 2 = (k : ℝ) / (p : ℝ) / 16384 ^ 2 := by
    rw [ht_def, div_pow, Real.sq_sqrt (by positivity)]
  have hk_t : (2 : ℝ) ^ 28 * (p : ℝ) * t ^ 2 ≤ (k : ℝ) := by
    rw [ht_sq]
    have hpne : (p : ℝ) ≠ 0 := hpR.ne'
    have heq : (2 : ℝ) ^ 28 * (p : ℝ) * ((k : ℝ) / (p : ℝ) / 16384 ^ 2) = (k : ℝ) := by
      field_simp [hpne]; norm_num
    exact le_of_eq heq
  have ht_hi : t ≤ Real.sqrt (p : ℝ) / 16384 := by
    rw [ht_def]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [div_le_iff₀ hpR]
    nlinarith
  have ht_sqrtL : 256 * Real.sqrt L ≤ t := by
    rw [ht_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 16384)]
    have hsq : (256 * Real.sqrt L * 16384) ^ 2 ≤ (k : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpR]
      have h1 : (256 * Real.sqrt L * 16384) ^ 2 = (2 : ℝ) ^ 44 * L := by
        have : (256 * Real.sqrt L * 16384) ^ 2 = (256 * 16384) ^ 2 * (Real.sqrt L) ^ 2 := by ring
        rw [this, Real.sq_sqrt hL_pos.le]; norm_num
      rw [h1]; linarith
    calc 256 * Real.sqrt L * 16384
        = Real.sqrt ((256 * Real.sqrt L * 16384) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((k : ℝ) / (p : ℝ)) := Real.sqrt_le_sqrt hsq
  have ht_lo : 1 ≤ t := by nlinarith
  have ht0 : 0 ≤ t := by linarith
  -- Reduce to raw product measure via `lawBounds_of_raw_bound`
  unfold probR lawProb
  rw [jointGaussMeasure_eq_map_raw]
  have hGm : Continuous (Matrix.of : (Fin p → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) :=
    continuous_matrix fun a b => (continuous_apply b).comp (continuous_apply a)
  have hf_meas : Measurable (Prod.map (normRows (k := k) (p := p)) (id : (Fin p → Fin p → ℝ) → _)) :=
    (measurable_normRows k p).prodMap measurable_id
  refine lawBounds_of_raw_bound hk1 ((rawAtomsMeasure p k).prod (gaussMatMeasure p))
    hf_meas hGm (ε := 1 / (p : ℝ)) (by positivity) ?_
  set μ := (rawAtomsMeasure p k).prod (gaussMatMeasure p)
  set s0 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    Prod.map normRows id ⁻¹' (strictSet (k := k) Matrix.of)ᶜ
  have hs0 : MeasurableSet s0 :=
    ((isOpen_strictSet hGm).measurableSet.compl).preimage hf_meas
  set ScoreBad : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    ⋃ i : Fin k, {z | 4 * Real.sqrt L ≤ atomScore (normRows z.1) (Matrix.of z.2) i}
  have hScoreBad_meas : MeasurableSet ScoreBad := by
    refine MeasurableSet.iUnion fun i => ?_
    have hm : Measurable (fun z : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) =>
        atomScore (normRows z.1) (Matrix.of z.2) i) :=
      (fw_continuous_atomScore i).measurable.comp ((measurable_normRows k p).prodMap hGm.measurable)
    exact hm measurableSet_Ici
  -- 1. Bound `μ ScoreBad ≤ 1 / p^6` via `prod_le_of_slice_fst`
  have hScoreBad_le : μ ScoreBad ≤ ENNReal.ofReal (1 / (p : ℝ) ^ 6) := by
    have hslice := prod_le_of_slice_fst (rawAtomsMeasure p k) (gaussMatMeasure p)
      hScoreBad_meas ∅ (ε := ENNReal.ofReal (1 / (p : ℝ) ^ 6)) fun X _ => by
      have hpre : Prod.mk X ⁻¹' ScoreBad =
          ⋃ i : Fin k, {G : Fin p → Fin p → ℝ |
            4 * Real.sqrt L ≤ atomScore (normRows X) (Matrix.of G) i} := by
        ext G; simp [ScoreBad]
      rw [hpre]
      have hper : ∀ i : Fin k,
          gaussMatMeasure p {G : Fin p → Fin p → ℝ |
            4 * Real.sqrt L ≤ atomScore (normRows X) (Matrix.of G) i} ≤
          ENNReal.ofReal (((p : ℝ) ^ 8)⁻¹) := by
        intro i
        set d := normRows X i
        have hd : d ∈ unitSphere p := unitNormalize_mem_unitSphere hp0 (X i)
        have hfrob : frobNormSq (rankOneMat d) = (1 : ℝ) ^ 2 := by
          rw [frobNormSq_rankOneMat, mem_unitSphere_iff.mp hd, one_pow]
        have htail := gaussMatMeasure_linear_upper_tail (rankOneMat d) (s := 1)
          (by norm_num) hfrob (t := 4 * Real.sqrt L) (by positivity)
        have hset : {G : Fin p → Fin p → ℝ |
              4 * Real.sqrt L ≤ atomScore (normRows X) (Matrix.of G) i} =
            {G : Fin p → Fin p → ℝ |
              4 * Real.sqrt L * 1 ≤ frobInner (rankOneMat d) (Matrix.of G)} := by
          ext G
          change (4 * Real.sqrt L ≤ atomScore (normRows X) (Matrix.of G) i) ↔
            (4 * Real.sqrt L * 1 ≤ frobInner (rankOneMat d) (Matrix.of G))
          rw [mul_one, frobInner_comm, frobInner_rankOneMat]
          rfl
        rw [hset]
        refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
        have harg : -((4 * Real.sqrt L) ^ 2 / 2) = -8 * L := by
          rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
        rw [harg, exp_neg_eight_log hp0]
      calc gaussMatMeasure p (⋃ i : Fin k, {G | 4 * Real.sqrt L ≤ atomScore (normRows X) (Matrix.of G) i})
          ≤ ∑ i : Fin k, gaussMatMeasure p {G | 4 * Real.sqrt L ≤ atomScore (normRows X) (Matrix.of G) i} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin k, ENNReal.ofReal (((p : ℝ) ^ 8)⁻¹) := Finset.sum_le_sum fun i _ => hper i
        _ = (k : ENNReal) * ENNReal.ofReal (((p : ℝ) ^ 8)⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((k : ℝ) * ((p : ℝ) ^ 8)⁻¹) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (1 / (p : ℝ) ^ 6) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (k : ℝ) * ((p : ℝ) ^ 8)⁻¹ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 8)⁻¹ :=
              mul_le_mul_of_nonneg_right hkp_sq (by positivity)
            have h2 : (p : ℝ) ^ 2 * ((p : ℝ) ^ 8)⁻¹ = 1 / (p : ℝ) ^ 6 := by
              field_simp [hpR.ne']
            linarith
    simpa [μ] using hslice
  -- 2. Bound `μ (s0 \ ScoreBad)` via `prod_le_of_slice_snd`
  set m : ℝ := (p : ℝ) * ((p : ℝ) + 1) / 2
  let Y1 : Set (Fin p → Fin p → ℝ) := {G | (p : ℝ) ≤ |(Matrix.of G).trace|}
  let Y2 : Set (Fin p → Fin p → ℝ) := {G | 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G))}
  let Y3 : Set (Fin p → Fin p → ℝ) := {G | m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|}
  let Yb : Set (Fin p → Fin p → ℝ) := Y1 ∪ Y2 ∪ Y3
  have hY1 : gaussMatMeasure p Y1 ≤ ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / 2)) := by
    have hfrob1 : frobNormSq (1 : Matrix (Fin p) (Fin p) ℝ) = (Real.sqrt (p : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hpR.le, frobNormSq_eq_sum]
      have hrow : ∀ a : Fin p, (∑ b : Fin p, ((1 : Matrix (Fin p) (Fin p) ℝ) a b) ^ 2) = 1 :=
        fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Ne.symm hba]
          · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htail := gaussMatMeasure_linear_abs_tail (1 : Matrix (Fin p) (Fin p) ℝ)
      (Real.sqrt_pos.mpr hpR) hfrob1 (t := Real.sqrt (p : ℝ)) (Real.sqrt_nonneg _)
    have hset : Y1 = {G : Fin p → Fin p → ℝ |
        Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) ≤
          |frobInner (1 : Matrix (Fin p) (Fin p) ℝ) (Matrix.of G)|} := by
      ext G
      change ((p : ℝ) ≤ |(Matrix.of G).trace|) ↔
        (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) ≤
          |frobInner (1 : Matrix (Fin p) (Fin p) ℝ) (Matrix.of G)|)
      rw [Real.mul_self_sqrt hpR.le, frobInner_one_left]
    rw [hset]
    refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sq_sqrt hpR.le, neg_div]
  have hY2 : gaussMatMeasure p Y2 ≤ ENNReal.ofReal (2 * Real.exp (-2.3 * (p : ℝ))) :=
    gaussMatMeasure_symPart_opNorm_tail hp0
  have hY3 : gaussMatMeasure p Y3 ≤ ENNReal.ofReal (64 / ((p : ℝ) * ((p : ℝ) + 1))) :=
    gaussMatMeasure_symPart_frobNormSq_tail hp1
  have hYb : gaussMatMeasure p Yb ≤
      ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / 2) + 2 * Real.exp (-2.3 * (p : ℝ)) +
        64 / ((p : ℝ) * ((p : ℝ) + 1))) := by
    calc gaussMatMeasure p (Y1 ∪ Y2 ∪ Y3)
        ≤ gaussMatMeasure p (Y1 ∪ Y2) + gaussMatMeasure p Y3 := measure_union_le _ _
      _ ≤ gaussMatMeasure p Y1 + gaussMatMeasure p Y2 + gaussMatMeasure p Y3 :=
          add_le_add_left (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / 2)) +
            ENNReal.ofReal (2 * Real.exp (-2.3 * (p : ℝ))) +
            ENNReal.ofReal (64 / ((p : ℝ) * ((p : ℝ) + 1))) :=
          add_le_add (add_le_add hY1 hY2) hY3
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hDiff_le : μ (s0 \ ScoreBad) ≤
      gaussMatMeasure p Yb +
        ENNReal.ofReal (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) := by
    refine prod_le_of_slice_snd (rawAtomsMeasure p k) (gaussMatMeasure p)
      (hs0.diff hScoreBad_meas) Yb fun G hG => ?_
    have htr_lt : |(Matrix.of G).trace| < (p : ℝ) := by
      by_contra h; exact hG (Or.inl (Or.inl (not_lt.mp h)))
    have hop_lt : opNorm (symPart (Matrix.of G)) < 6 * Real.sqrt (p : ℝ) := by
      by_contra h; exact hG (Or.inl (Or.inr (not_lt.mp h)))
    have hfrob_lt : |frobNormSq (symPart (Matrix.of G)) - m| < m / 4 := by
      by_contra h; exact hG (Or.inr (not_lt.mp h))
    set Gm := Matrix.of G
    set S0 := traceFreePart Gm
    have hS0_frob_ge : ((p : ℝ) / 2) ^ 2 ≤ frobNormSq S0 := by
      rw [frobNormSq_traceFreePart_eq hp0 Gm]
      have h1 : 3 * m / 4 < frobNormSq (symPart Gm) := by
        have := (abs_lt.mp hfrob_lt).1; linarith only [this]
      have htr2 : Gm.trace ^ 2 < (p : ℝ) ^ 2 := by
        rw [← sq_abs]
        have hnn := abs_nonneg Gm.trace
        nlinarith only [htr_lt, hnn, hpR]
      have htr_div : Gm.trace ^ 2 / (p : ℝ) < (p : ℝ) := by
        rw [div_lt_iff₀ hpR]; nlinarith only [htr2]
      have hm_eq : 3 * m / 4 = 3 * (p : ℝ) * ((p : ℝ) + 1) / 8 := by dsimp only [m]; ring
      nlinarith only [h1, htr_div, hm_eq, hp64]
    set F : ℝ := Real.sqrt (frobNormSq S0)
    have hF_ge : (p : ℝ) / 2 ≤ F := by
      calc (p : ℝ) / 2 = Real.sqrt (((p : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (frobNormSq S0) := Real.sqrt_le_sqrt hS0_frob_ge
    have hF_pos : 0 < F := by linarith only [hF_ge, hpR]
    set H : Matrix (Fin p) (Fin p) ℝ := F⁻¹ • S0
    have hH_herm : H.IsHermitian := isHermitian_smul_real F⁻¹ (traceFreePart_isHermitian Gm)
    have hH_tr : H.trace = 0 := by
      simp only [H, S0, Matrix.trace_smul, traceFreePart_trace hp0 Gm, smul_zero]
    have hH_frob : frobNormSq H = 1 := by
      have hS0_pos : 0 < frobNormSq S0 := by nlinarith only [hS0_frob_ge, hpR]
      rw [frobNormSq_smul, inv_pow, Real.sq_sqrt hS0_pos.le, inv_mul_cancel₀ hS0_pos.ne']
    have hS_eq : traceFreePart Gm = F • H := by
      simp only [H, S0, smul_smul, mul_inv_cancel₀ hF_pos.ne', one_smul]
    have ht_beta : -(1 / 16 : ℝ) ≤ t * lambdaMin H := by
      have hlam_S0 : -(7 * Real.sqrt (p : ℝ)) ≤ lambdaMin S0 := by
        have h1 : lambdaMin S0 = lambdaMin (symPart Gm) - Gm.trace / (p : ℝ) :=
          lambdaMin_sub_scalar hp0 (symPart Gm) (Gm.trace / (p : ℝ))
        have h2 : -opNorm (symPart Gm) ≤ lambdaMin (symPart Gm) :=
          lambdaMin_ge_neg_opNorm hp0 (symPart Gm)
        have h3 : Gm.trace / (p : ℝ) < 1 := by
          rw [div_lt_one hpR]; exact (abs_lt.mp htr_lt).2
        have hsqrtp1 : 1 ≤ Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hp64])
        linarith only [h1, h2, h3, hop_lt, hsqrtp1]
      have hlam_H : F⁻¹ * (-(7 * Real.sqrt (p : ℝ))) ≤ lambdaMin H := by
        calc F⁻¹ * (-(7 * Real.sqrt (p : ℝ)))
            ≤ F⁻¹ * lambdaMin S0 := mul_le_mul_of_nonneg_left hlam_S0 (inv_nonneg.mpr hF_pos.le)
          _ ≤ lambdaMin H := lambdaMin_smul_nonneg hp0 (inv_nonneg.mpr hF_pos.le) S0
      have hFinv : F⁻¹ ≤ 2 / (p : ℝ) := by
        rw [show (2 : ℝ) / (p : ℝ) = ((p : ℝ) / 2)⁻¹ by rw [inv_div]]
        exact (inv_le_inv₀ hF_pos (by positivity)).mpr hF_ge
      have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
      have hlam_H2 : -(14 / Real.sqrt (p : ℝ)) ≤ lambdaMin H := by
        have hmul : (2 / (p : ℝ)) * (-(7 * Real.sqrt (p : ℝ))) ≤
            F⁻¹ * (-(7 * Real.sqrt (p : ℝ))) := by nlinarith only [hFinv, hsp_pos]
        have heq : (2 / (p : ℝ)) * (-(7 * Real.sqrt (p : ℝ))) = -(14 / Real.sqrt (p : ℝ)) := by
          field_simp [hpR.ne', hsp_pos.ne']; rw [Real.sq_sqrt hpR.le]; ring
        linarith only [hlam_H, hmul, heq]
      have hmul_t : t * (-(14 / Real.sqrt (p : ℝ))) ≤ t * lambdaMin H :=
        mul_le_mul_of_nonneg_left hlam_H2 ht0
      have hmul_t2 : (Real.sqrt (p : ℝ) / 16384) * (-(14 / Real.sqrt (p : ℝ))) ≤
          t * (-(14 / Real.sqrt (p : ℝ))) := by
        have hpos14 : 0 ≤ 14 / Real.sqrt (p : ℝ) := by positivity
        nlinarith only [ht_hi, hpos14]
      have heq2 : (Real.sqrt (p : ℝ) / 16384) * (-(14 / Real.sqrt (p : ℝ))) = -(14 / 16384) := by
        field_simp [hsp_pos.ne']
      linarith only [hmul_t, hmul_t2, heq2]
    have hsub : (fun X => (X, G)) ⁻¹' (s0 \ ScoreBad) ⊆ {X | ¬ GoodWit t H X} := by
      intro X ⟨hXs0, hXnotBad⟩ hGood
      unfold GoodWit witnessMat at hGood
      obtain ⟨hlam, htr_le, hHM⟩ := hGood
      have hnot_sc : ∀ i : Fin k, atomScore (normRows X) Gm i < 4 * Real.sqrt L := by
        intro i
        by_contra hle
        exact hXnotBad (Set.mem_iUnion.mpr ⟨i, not_lt.mp hle⟩)
      have hmem : (normRows X, G) ∈ strictSet (k := k) Matrix.of := by
        refine mem_strictSet_of_witness hp0 X G (witnessCoef t H X) hS_eq hF_pos ht0
          (by linarith only [hlam]) htr_le hHM fun i => ?_
        have hsci : atomScore (normRows X) Gm i < 4 * Real.sqrt L := hnot_sc i
        have htr_div : -(Gm.trace / (p : ℝ)) < 1 := by
          rw [← neg_div, div_lt_one hpR]; linarith only [(abs_lt.mp htr_lt).1]
        have hLHS : 2 * (p : ℝ) * (atomScore (normRows X) Gm i - Gm.trace / (p : ℝ)) <
            (p : ℝ) * (8 * Real.sqrt L + 2) := by nlinarith only [hsci, htr_div, hpR]
        have hRHS : (p : ℝ) * (96 * Real.sqrt L) ≤ F * (3 * t / 4) := by
          nlinarith only [hF_ge, ht_sqrtL, hpR, hsqrtL_ge1]
        nlinarith only [hLHS, hRHS, hpR, hsqrtL_ge1]
      exact hXs0 hmem
    exact (measure_mono hsub).trans
      (step61_witness_bound hp1 hk1 hH_herm hH_tr hH_frob ht_lo ht_hi ht_beta hk_t)
  -- 3. Combine bounds and check numerical budget `≤ 1 / p`
  have hbudget :
      1 / (p : ℝ) ^ 6 +
      (2 * Real.exp (-(p : ℝ) / 2) + 2 * Real.exp (-2.3 * (p : ℝ)) +
        64 / ((p : ℝ) * ((p : ℝ) + 1))) +
      (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) ≤ 1 / (p : ℝ) := by
    have hb1 : 1 / (p : ℝ) ^ 6 ≤ 1 / (8 * (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp5 : (8 : ℝ) ≤ (p : ℝ) ^ 5 := by
        calc (8 : ℝ) ≤ (2 : ℝ) ^ 64 := by norm_num
          _ ≤ (p : ℝ) := hp64
          _ ≤ (p : ℝ) ^ 5 := le_self_pow₀ (by linarith only [hp64]) (by norm_num)
      have heq : (p : ℝ) ^ 6 = (p : ℝ) * (p : ℝ) ^ 5 := by ring
      nlinarith only [hp5, hpR, heq]
    have hexp_half : Real.exp (-(p : ℝ) / 2) ≤ 384 / (p : ℝ) ^ 4 := by
      have h1 := exp_neg_le_div_pow_four (x := (p : ℝ) / 2) (by positivity)
      rw [show -((p : ℝ) / 2) = -(p : ℝ) / 2 by ring] at h1
      have h2 : 24 / ((p : ℝ) / 2) ^ 4 = 384 / (p : ℝ) ^ 4 := by ring
      linarith only [h1, h2]
    have hexp23 : Real.exp (-2.3 * (p : ℝ)) ≤ Real.exp (-(p : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hpR])
    have hexp25 : Real.exp (-25 * (p : ℝ)) ≤ Real.exp (-(p : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hpR])
    have hb2 : 10 * Real.exp (-(p : ℝ) / 2) ≤ 1 / (8 * (p : ℝ)) := by
      have h1 : 10 * Real.exp (-(p : ℝ) / 2) ≤ 3840 / (p : ℝ) ^ 4 := by
        have hmul : 10 * (384 / (p : ℝ) ^ 4) = 3840 / (p : ℝ) ^ 4 := by ring
        linarith only [hexp_half, hmul]
      have h2 : 3840 / (p : ℝ) ^ 4 ≤ 1 / (8 * (p : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp3 : (30720 : ℝ) ≤ (p : ℝ) ^ 3 := by
          calc (30720 : ℝ) ≤ (2 : ℝ) ^ 64 := by norm_num
            _ ≤ (p : ℝ) := hp64
            _ ≤ (p : ℝ) ^ 3 := le_self_pow₀ (by linarith only [hp64]) (by norm_num)
        have heq : (p : ℝ) ^ 4 = (p : ℝ) * (p : ℝ) ^ 3 := by ring
        nlinarith only [hp3, hpR, heq]
      linarith only [h1, h2]
    have hb3 : 64 / ((p : ℝ) * ((p : ℝ) + 1)) ≤ 1 / (8 * (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hp64]
    have hb4 : 40960 / (k : ℝ) ≤ 1 / (8 * (p : ℝ)) := by
      rw [div_le_div_iff₀ hkR (by positivity)]
      nlinarith only [hk_p, hpR]
    have hb_sum : 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) +
        1 / (8 * (p : ℝ)) ≤ 1 / (p : ℝ) := by
      have : 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) =
          1 / (2 * (p : ℝ)) := by ring
      rw [this, div_le_div_iff₀ (by positivity) hpR]; linarith only [hpR]
    linarith only [hb1, hb2, hb3, hb4, hb_sum, hexp23, hexp25]
  have hcov : s0 ⊆ ScoreBad ∪ (s0 \ ScoreBad) := fun z hz => by
    by_cases h : z ∈ ScoreBad
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  calc μ s0
      ≤ μ (ScoreBad ∪ (s0 \ ScoreBad)) := measure_mono hcov
    _ ≤ μ ScoreBad + μ (s0 \ ScoreBad) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / (p : ℝ) ^ 6) +
          (ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / 2) + 2 * Real.exp (-2.3 * (p : ℝ)) +
              64 / ((p : ℝ) * ((p : ℝ) + 1))) +
            ENNReal.ofReal (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ))) :=
        add_le_add hScoreBad_le (hDiff_le.trans (add_le_add_left hYb _))
    _ = ENNReal.ofReal (1 / (p : ℝ) ^ 6 +
          (2 * Real.exp (-(p : ℝ) / 2) + 2 * Real.exp (-2.3 * (p : ℝ)) +
            64 / ((p : ℝ) * ((p : ℝ) + 1))) +
          (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (1 / (p : ℝ)) := ENNReal.ofReal_le_ofReal hbudget

/-! ### Part 2: Rank-one objective (`a = 2`) -/

private lemma part2_failure_rankOne {p k : ℕ} (hp : 2 ^ 64 ≤ p)
    (hk : failConst * (p : ℝ) * Real.log (p : ℝ) ^ ObjectiveLaw.rankOne.a ≤ (k : ℝ))
    (hkp : 2 * k ≤ p * (p + 1)) :
    1 - 1 / (p : ℝ) ≤ lawProb .rankOne p k StrictPDBeatsAtoms ∧
      probR .rankOne p k ≤ 1 / (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hp64 : (2 : ℝ) ^ 64 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpR : (0 : ℝ) < (p : ℝ) := by linarith
  set L : ℝ := Real.log (p : ℝ) with hL_def
  have hL44 : 44 < L := log_gt_44_of_ge_pow64 hp
  have hL_pos : 0 < L := by linarith
  have hk_low : (2 : ℝ) ^ 44 * (p : ℝ) * L ^ 2 ≤ (k : ℝ) := by
    simpa [failConst, ObjectiveLaw.a] using hk
  have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL44]
  have hk_p : (2 : ℝ) ^ 44 * (p : ℝ) ≤ (k : ℝ) := by nlinarith only [hk_low, hL2, hpR]
  have hkR : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hkp_sq : (k : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hnat : k ≤ p ^ 2 := by nlinarith
    exact_mod_cast hnat
  set t : ℝ := Real.sqrt ((k : ℝ) / (p : ℝ)) / 16384 with ht_def
  have ht_sq : t ^ 2 = (k : ℝ) / (p : ℝ) / 16384 ^ 2 := by
    rw [ht_def, div_pow, Real.sq_sqrt (by positivity)]
  have hk_t : (2 : ℝ) ^ 28 * (p : ℝ) * t ^ 2 ≤ (k : ℝ) := by
    rw [ht_sq]
    have heq : (2 : ℝ) ^ 28 * (p : ℝ) * ((k : ℝ) / (p : ℝ) / 16384 ^ 2) = (k : ℝ) := by
      field_simp [hpR.ne']; norm_num
    exact le_of_eq heq
  have ht_hi : t ≤ Real.sqrt (p : ℝ) / 16384 := by
    rw [ht_def]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [div_le_iff₀ hpR]
    nlinarith
  have ht_L : 256 * L ≤ t := by
    rw [ht_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 16384)]
    have hsq : (256 * L * 16384) ^ 2 ≤ (k : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpR]
      have h1 : (256 * L * 16384) ^ 2 = (2 : ℝ) ^ 44 * L ^ 2 := by ring
      rw [h1]; linarith
    calc 256 * L * 16384
        = Real.sqrt ((256 * L * 16384) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((k : ℝ) / (p : ℝ)) := Real.sqrt_le_sqrt hsq
  have ht_lo : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  -- Reduce to raw product measure via `lawBounds_of_raw_bound`
  unfold probR lawProb
  rw [jointRankOneMeasure_eq_map_raw]
  have hf_meas : Measurable (Prod.map (normRows (k := k) (p := p)) (unitNormalize (p := p))) :=
    (measurable_normRows k p).prodMap (unitNormalize_measurable p)
  refine lawBounds_of_raw_bound hk1 ((rawAtomsMeasure p k).prod (stdGauss p))
    hf_meas (fw_continuous_rankOneMat p) (ε := 1 / (p : ℝ)) (by positivity) ?_
  set s0 : Set ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) :=
    Prod.map normRows unitNormalize ⁻¹' (strictSet (k := k) rankOneMat)ᶜ
  have hs0 : MeasurableSet s0 :=
    ((isOpen_strictSet (fw_continuous_rankOneMat p)).measurableSet.compl).preimage hf_meas
  have hslice := prod_le_of_slice_snd (rawAtomsMeasure p k) (stdGauss p) hs0 ∅
    (ε := ENNReal.ofReal (1 / (p : ℝ))) fun g _ => by
    set u : Fin p → ℝ := unitNormalize g
    have hu : u ∈ unitSphere p := unitNormalize_mem_unitSphere hp0 g
    have hu_sq : euclidNormSq u = 1 := mem_unitSphere_iff.mp hu
    set Gm : Matrix (Fin p) (Fin p) ℝ := rankOneMat u
    have hGm_sym : symPart Gm = Gm := by
      ext a b
      simp only [symPart, Gm, rankOneMat, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
      ring
    have hGm_tr : Gm.trace = 1 := by
      rw [rankOneMat_trace, hu_sq]
    have hGm_frob : frobNormSq Gm = 1 := by
      rw [frobNormSq_rankOneMat, hu_sq, one_pow]
    set S0 : Matrix (Fin p) (Fin p) ℝ := traceFreePart Gm
    have hS0_frob : frobNormSq S0 = 1 - 1 / (p : ℝ) := by
      rw [frobNormSq_traceFreePart_eq hp0 Gm, hGm_sym, hGm_frob, hGm_tr, one_pow]
    have hS0_ge : (1 / 2 : ℝ) ^ 2 ≤ frobNormSq S0 := by
      rw [hS0_frob]
      have : 1 / (p : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hpR (by norm_num)]; linarith
      linarith
    set F : ℝ := Real.sqrt (frobNormSq S0)
    have hF_ge : (1 / 2 : ℝ) ≤ F := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (frobNormSq S0) := Real.sqrt_le_sqrt hS0_ge
    have hF_pos : 0 < F := by linarith
    set H : Matrix (Fin p) (Fin p) ℝ := F⁻¹ • S0
    have hH_herm : H.IsHermitian := isHermitian_smul_real F⁻¹ (traceFreePart_isHermitian Gm)
    have hH_tr : H.trace = 0 := by
      simp only [H, S0, Matrix.trace_smul, traceFreePart_trace hp0 Gm, smul_zero]
    have hH_frob : frobNormSq H = 1 := by
      have hS0_pos : 0 < frobNormSq S0 := by linarith only [hS0_ge]
      rw [frobNormSq_smul, inv_pow, Real.sq_sqrt hS0_pos.le, inv_mul_cancel₀ hS0_pos.ne']
    have hS_eq : traceFreePart Gm = F • H := by
      simp only [H, S0, smul_smul, mul_inv_cancel₀ hF_pos.ne', one_smul]
    have ht_beta : -(1 / 16 : ℝ) ≤ t * lambdaMin H := by
      have hlam_Gm : 0 ≤ lambdaMin Gm :=
        (posSemidef_iff_lambdaMin_nonneg hp0 (rankOneMat_isHermitian u)).mp (rankOneMat_posSemidef u)
      have hlam_S0 : -(1 / (p : ℝ)) ≤ lambdaMin S0 := by
        have h1 : lambdaMin S0 = lambdaMin (symPart Gm) - Gm.trace / (p : ℝ) :=
          lambdaMin_sub_scalar hp0 (symPart Gm) (Gm.trace / (p : ℝ))
        rw [hGm_sym, hGm_tr] at h1
        linarith only [h1, hlam_Gm]
      have hlam_H : F⁻¹ * (-(1 / (p : ℝ))) ≤ lambdaMin H := by
        calc F⁻¹ * (-(1 / (p : ℝ)))
            ≤ F⁻¹ * lambdaMin S0 := mul_le_mul_of_nonneg_left hlam_S0 (inv_nonneg.mpr hF_pos.le)
          _ ≤ lambdaMin H := lambdaMin_smul_nonneg hp0 (inv_nonneg.mpr hF_pos.le) S0
      have hFinv : F⁻¹ ≤ 2 := by
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
        exact (inv_le_inv₀ hF_pos (by norm_num)).mpr hF_ge
      have hlam_H2 : -(2 / (p : ℝ)) ≤ lambdaMin H := by
        have hpos1 : 0 ≤ 1 / (p : ℝ) := by positivity
        have hmul : 2 * (-(1 / (p : ℝ))) ≤ F⁻¹ * (-(1 / (p : ℝ))) := by
          nlinarith only [hFinv, hpos1]
        have heq : 2 * (-(1 / (p : ℝ))) = -(2 / (p : ℝ)) := by ring
        linarith only [hlam_H, hmul, heq]
      have hmul_t : (Real.sqrt (p : ℝ) / 16384) * (-(2 / (p : ℝ))) ≤ t * lambdaMin H := by
        have h1 : t * (-(2 / (p : ℝ))) ≤ t * lambdaMin H :=
          mul_le_mul_of_nonneg_left hlam_H2 ht0
        have hpos2 : 0 ≤ 2 / (p : ℝ) := by positivity
        have h2 : (Real.sqrt (p : ℝ) / 16384) * (-(2 / (p : ℝ))) ≤ t * (-(2 / (p : ℝ))) := by
          nlinarith only [ht_hi, hpos2]
        linarith only [h1, h2]
      have hbound : -(1 / 16 : ℝ) ≤ (Real.sqrt (p : ℝ) / 16384) * (-(2 / (p : ℝ))) := by
        have hsp_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
        have h1 : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          nlinarith only [Real.sq_sqrt hpR.le, hsp_nn, hp64]
        have h2 : Real.sqrt (p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr h1
        have heq : (Real.sqrt (p : ℝ) / 16384) * (-(2 / (p : ℝ))) =
            -(2 / 16384) * (Real.sqrt (p : ℝ) / (p : ℝ)) := by ring
        rw [heq]; linarith only [h2]
      linarith only [hmul_t, hbound]
    let B1 : Set (Fin k → Fin p → ℝ) := {X | ¬ GoodWit t H X}
    let B2 : Set (Fin k → Fin p → ℝ) :=
      ⋃ i : Fin k, {X | euclidNormSq (X i) ≤ (p : ℝ) / 2}
    let B3 : Set (Fin k → Fin p → ℝ) :=
      ⋃ i : Fin k, {X | 4 * Real.sqrt L ≤ |u ⬝ᵥ X i|}
    have hsub : (fun X => (X, g)) ⁻¹' s0 ⊆ B1 ∪ B2 ∪ B3 := by
      intro X hXs0
      by_contra hnot
      simp only [Set.mem_union, not_or, B1, B2, B3, Set.mem_iUnion, not_exists] at hnot
      obtain ⟨⟨hGood, hnorm⟩, hdot⟩ := hnot
      have hGood' : GoodWit t H X := not_not.mp hGood
      unfold GoodWit witnessMat at hGood'
      obtain ⟨hlam, htr_le, hHM⟩ := hGood'
      have hmem : (normRows X, u) ∈ strictSet (k := k) rankOneMat := by
        refine mem_strictSet_of_witness hp0 X u (witnessCoef t H X) hS_eq hF_pos ht0
          (by linarith only [hlam]) htr_le hHM fun i => ?_
        have hni : (p : ℝ) / 2 < euclidNormSq (X i) := not_le.mp (hnorm i)
        have hni_pos : 0 < euclidNormSq (X i) := by linarith only [hni, hpR]
        have hdi : |u ⬝ᵥ X i| < 4 * Real.sqrt L := not_le.mp (hdot i)
        have hXne : X i ≠ 0 := by
          intro h0; rw [h0, euclidNormSq_eq_zero.mpr rfl] at hni; linarith only [hni, hpR]
        have hnr : normRows X i = (euclidNorm (X i))⁻¹ • X i := unitNormalize_of_ne_zero hXne
        have hsc_eq : atomScore (normRows X) Gm i = (u ⬝ᵥ X i) ^ 2 / euclidNormSq (X i) := by
          unfold atomScore
          rw [dot_rankOneMat_mulVec, hnr, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow,
            euclidNorm_sq, dotProduct_comm, ← div_eq_inv_mul]
        have hdot_sq : (u ⬝ᵥ X i) ^ 2 ≤ 16 * L := by
          rw [← sq_abs]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdi.le 2
          rw [mul_pow, Real.sq_sqrt hL_pos.le] at h1
          linarith only [h1]
        have h2p_sc : 2 * (p : ℝ) * atomScore (normRows X) Gm i ≤ 64 * L := by
          rw [hsc_eq, mul_div_assoc', div_le_iff₀ hni_pos]
          nlinarith only [hdot_sq, hni, hpR, hL_pos]
        have htr_pos : 0 < Gm.trace / (p : ℝ) := by rw [hGm_tr]; positivity
        have hLHS : 2 * (p : ℝ) * (atomScore (normRows X) Gm i - Gm.trace / (p : ℝ)) < 64 * L := by
          nlinarith only [h2p_sc, htr_pos, hpR]
        have hRHS : 96 * L ≤ F * (3 * t / 4) := by nlinarith only [hF_ge, ht_L, hL_pos]
        linarith only [hLHS, hRHS, hL_pos]
      exact hXs0 hmem
    have hB1 : rawAtomsMeasure p k B1 ≤
        ENNReal.ofReal (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) :=
      step61_witness_bound hp1 hk1 hH_herm hH_tr hH_frob ht_lo ht_hi ht_beta hk_t
    have hB2 : rawAtomsMeasure p k B2 ≤
        ENNReal.ofReal ((p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ))) := by
      have hmeas_c : MeasurableSet {x : Fin p → ℝ | euclidNormSq x ≤ (p : ℝ) / 2} :=
        (isClosed_le (euclidNormSq_continuous p) continuous_const).measurableSet
      calc rawAtomsMeasure p k B2
          ≤ ∑ i : Fin k, rawAtomsMeasure p k {X | euclidNormSq (X i) ≤ (p : ℝ) / 2} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin k, ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := (rawAtomsMeasure_coord_law (p := p) (k := k) i).measure_preimage
              hmeas_c.nullMeasurableSet
            change rawAtomsMeasure p k ((fun X : Fin k → Fin p → ℝ => X i) ⁻¹'
              {x | euclidNormSq x ≤ (p : ℝ) / 2}) ≤ _
            rw [h1]
            exact chiSq_lower_tail p
        _ = (k : ENNReal) * ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((k : ℝ) * Real.exp (-0.09 * (p : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkp_sq (Real.exp_nonneg _))
    have hB3 : rawAtomsMeasure p k B3 ≤ ENNReal.ofReal (2 / (p : ℝ) ^ 6) := by
      have hmeas_d : MeasurableSet {x : Fin p → ℝ | 4 * Real.sqrt L ≤ |u ⬝ᵥ x|} := by
        have hc : Continuous (fun x : Fin p → ℝ => |u ⬝ᵥ x|) :=
          (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).abs
        exact (isClosed_le continuous_const hc).measurableSet
      calc rawAtomsMeasure p k B3
          ≤ ∑ i : Fin k, rawAtomsMeasure p k {X | 4 * Real.sqrt L ≤ |u ⬝ᵥ X i|} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * ((p : ℝ) ^ 8)⁻¹) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := (rawAtomsMeasure_coord_law (p := p) (k := k) i).measure_preimage
              hmeas_d.nullMeasurableSet
            change rawAtomsMeasure p k ((fun X : Fin k → Fin p → ℝ => X i) ⁻¹'
              {x | 4 * Real.sqrt L ≤ |u ⬝ᵥ x|}) ≤ _
            rw [h1]
            refine (stdGauss_dot_abs_tail hp0 hu (s := 4 * Real.sqrt L) (by positivity)).trans
              (ENNReal.ofReal_le_ofReal ?_)
            have harg : -(4 * Real.sqrt L) ^ 2 / 2 = -8 * L := by
              rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
            rw [harg, exp_neg_eight_log hp0]
        _ = (k : ENNReal) * ENNReal.ofReal (2 * ((p : ℝ) ^ 8)⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((k : ℝ) * (2 * ((p : ℝ) ^ 8)⁻¹)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 / (p : ℝ) ^ 6) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (k : ℝ) * (2 * ((p : ℝ) ^ 8)⁻¹) ≤ (p : ℝ) ^ 2 * (2 * ((p : ℝ) ^ 8)⁻¹) :=
              mul_le_mul_of_nonneg_right hkp_sq (by positivity)
            have h2 : (p : ℝ) ^ 2 * (2 * ((p : ℝ) ^ 8)⁻¹) = 2 / (p : ℝ) ^ 6 := by
              field_simp [hpR.ne']
            linarith
    have hbudget :
        (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) +
        (p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ)) +
        2 / (p : ℝ) ^ 6 ≤ 1 / (p : ℝ) := by
      have hexp09 : Real.exp (-0.09 * (p : ℝ)) ≤ 400000 / (p : ℝ) ^ 4 := by
        have h1 := exp_neg_le_div_pow_four (x := 0.09 * (p : ℝ)) (by positivity)
        rw [show -(0.09 * (p : ℝ)) = -0.09 * (p : ℝ) by ring] at h1
        have h2 : 24 / (0.09 * (p : ℝ)) ^ 4 ≤ 400000 / (p : ℝ) ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have heq : (0.09 * (p : ℝ)) ^ 4 = 0.09 ^ 4 * (p : ℝ) ^ 4 := by ring
          have hp4 : 0 < (p : ℝ) ^ 4 := pow_pos hpR 4
          rw [heq]; nlinarith only [hp4]
        linarith only [h1, h2]
      have hexp25 : Real.exp (-25 * (p : ℝ)) ≤ Real.exp (-0.09 * (p : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [hpR])
      have hb1 : 6 * Real.exp (-25 * (p : ℝ)) ≤ 1 / (8 * (p : ℝ)) := by
        have h1 : 6 * Real.exp (-25 * (p : ℝ)) ≤ 2400000 / (p : ℝ) ^ 4 := by
          have hmul : 6 * (400000 / (p : ℝ) ^ 4) = 2400000 / (p : ℝ) ^ 4 := by ring
          linarith only [hexp25, hexp09, hmul]
        have h2 : 2400000 / (p : ℝ) ^ 4 ≤ 1 / (8 * (p : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp3 : (19200000 : ℝ) ≤ (p : ℝ) ^ 3 := by
            calc (19200000 : ℝ) ≤ (2 : ℝ) ^ 64 := by norm_num
              _ ≤ (p : ℝ) := hp64
              _ ≤ (p : ℝ) ^ 3 := le_self_pow₀ (by linarith only [hp64]) (by norm_num)
          have heq : (p : ℝ) ^ 4 = (p : ℝ) * (p : ℝ) ^ 3 := by ring
          nlinarith only [hp3, hpR, heq]
        linarith only [h1, h2]
      have hb2 : 40960 / (k : ℝ) ≤ 1 / (8 * (p : ℝ)) := by
        rw [div_le_div_iff₀ hkR (by positivity)]
        nlinarith only [hk_p, hpR]
      have hb3 : (p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ)) ≤ 1 / (8 * (p : ℝ)) := by
        have h1 : (p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ)) ≤ 400000 / (p : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hexp09 (sq_nonneg (p : ℝ))
          have heq : (p : ℝ) ^ 2 * (400000 / (p : ℝ) ^ 4) = 400000 / (p : ℝ) ^ 2 := by
            field_simp [hpR.ne']
          linarith only [hmul, heq]
        have h2 : 400000 / (p : ℝ) ^ 2 ≤ 1 / (8 * (p : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hp64]
        linarith only [h1, h2]
      have hb4 : 2 / (p : ℝ) ^ 6 ≤ 1 / (8 * (p : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp5 : (16 : ℝ) ≤ (p : ℝ) ^ 5 := by
          calc (16 : ℝ) ≤ (2 : ℝ) ^ 64 := by norm_num
            _ ≤ (p : ℝ) := hp64
            _ ≤ (p : ℝ) ^ 5 := le_self_pow₀ (by linarith only [hp64]) (by norm_num)
        have heq : (p : ℝ) ^ 6 = (p : ℝ) * (p : ℝ) ^ 5 := by ring
        nlinarith only [hp5, hpR, heq]
      have hb_sum : 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) +
          1 / (8 * (p : ℝ)) ≤ 1 / (p : ℝ) := by
        have : 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) =
            1 / (2 * (p : ℝ)) := by ring
        rw [this, div_le_div_iff₀ (by positivity) hpR]; linarith only [hpR]
      linarith only [hb1, hb2, hb3, hb4, hb_sum]
    calc rawAtomsMeasure p k ((fun X => (X, g)) ⁻¹' s0)
        ≤ rawAtomsMeasure p k (B1 ∪ B2 ∪ B3) := measure_mono hsub
      _ ≤ rawAtomsMeasure p k (B1 ∪ B2) + rawAtomsMeasure p k B3 := measure_union_le _ _
      _ ≤ rawAtomsMeasure p k B1 + rawAtomsMeasure p k B2 + rawAtomsMeasure p k B3 :=
          add_le_add_left (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal (6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) +
            ENNReal.ofReal ((p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ))) +
            ENNReal.ofReal (2 / (p : ℝ) ^ 6) :=
          add_le_add (add_le_add hB1 hB2) hB3
      _ = ENNReal.ofReal ((6 * Real.exp (-25 * (p : ℝ)) + 40960 / (k : ℝ)) +
            (p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ)) + 2 / (p : ℝ) ^ 6) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (1 / (p : ℝ)) := ENNReal.ofReal_le_ofReal hbudget
  simpa using hslice

/-! ### Main theorems C6 and C7 -/

/-- **C6** (Main theorem, Part 2). For every integer `p ≥ 2⁶⁴` and every integer
    `C_a p (log p)^a ≤ k ≤ p(p+1)/2`,
    `Pr{∃ B ∈ 𝒦, B ≻ 0, ⟨G, B⟩ > s_max} ≥ 1 - 1/p` and `R_a(p,k) ≤ 1/p`. -/
theorem part2_failure (law : ObjectiveLaw) {p k : ℕ} (hp : 2 ^ 64 ≤ p)
    (hk : failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (k : ℝ))
    (hkp : 2 * k ≤ p * (p + 1)) :
    1 - 1 / (p : ℝ) ≤ lawProb law p k StrictPDBeatsAtoms ∧ probR law p k ≤ 1 / (p : ℝ) := by
  cases law with
  | gaussian => exact part2_failure_gaussian hp hk hkp
  | rankOne => exact part2_failure_rankOne hp hk hkp

private lemma pow44_mul_sq_le_pow_sub_three {m : ℕ} (hm : 64 ≤ m) :
    2 ^ 44 * m ^ 2 ≤ 2 ^ (m - 3) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : m + 1 - 3 = (m - 3) + 1 := by omega
    rw [h1, pow_succ]
    have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc 2 ^ 44 * (m + 1) ^ 2
        ≤ 2 ^ 44 * (2 * m ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 2 ^ 44 * m ^ 2 * 2 := by ring
      _ ≤ 2 ^ (m - 3) * 2 := Nat.mul_le_mul_right 2 ih

/-- **C7** (Corollary 1). For fixed `0 < α < 1/2` and `k(p) = ⌊α p²⌋`, `R_a(p, k(p)) ≤ 1/p` for all
    sufficiently large `p`; at `p = 2^m`, `k = 2^{2m-3} = p²/8` (`m ≥ 64`) the failure probability
    `1 - R_a` is at least `1 - 2^{-m}`; and both versions of the conjecture (`k ≤ p²/4` and
    `k < p²/4`, recovery with probability tending to one) are false, for either law. -/
theorem corollary1_quadratic_regime (law : ObjectiveLaw) :
    (∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∀ᶠ p : ℕ in atTop, probR law p ⌊α * (p : ℝ) ^ 2⌋₊ ≤ 1 / (p : ℝ)) ∧
    (∀ m : ℕ, 64 ≤ m →
      8 * 2 ^ (2 * m - 3) = (2 ^ m) ^ 2 ∧
      1 - 1 / (2 : ℝ) ^ m ≤ 1 - probR law (2 ^ m) (2 ^ (2 * m - 3))) ∧
    (¬ ∀ kseq : ℕ → ℕ, (∀ᶠ p in atTop, 1 ≤ kseq p ∧ 4 * kseq p ≤ p ^ 2) →
      Tendsto (fun p => probR law p (kseq p)) atTop (𝓝 1)) ∧
    (¬ ∀ kseq : ℕ → ℕ, (∀ᶠ p in atTop, 1 ≤ kseq p ∧ 4 * kseq p < p ^ 2) →
      Tendsto (fun p => probR law p (kseq p)) atTop (𝓝 1)) := by
  have hc1 : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∀ᶠ p : ℕ in atTop, probR law p ⌊α * (p : ℝ) ^ 2⌋₊ ≤ 1 / (p : ℝ) := by
    intro α hα0 hα1
    have hfail_pos : (0 : ℝ) < failConst := by unfold failConst; positivity
    filter_upwards [Filter.eventually_ge_atTop (2 ^ 64),
      eventually_log_sq_le_floor_alpha_sq hfail_pos hα0] with p hp ⟨hsq, hlin⟩
    have hk : failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (⌊α * (p : ℝ) ^ 2⌋₊ : ℝ) := by
      cases law with
      | gaussian => simpa [ObjectiveLaw.a] using hlin
      | rankOne => simpa [ObjectiveLaw.a] using hsq
    have hkp : 2 * ⌊α * (p : ℝ) ^ 2⌋₊ ≤ p * (p + 1) := by
      have hfl : (⌊α * (p : ℝ) ^ 2⌋₊ : ℝ) ≤ α * (p : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have hpR : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hreal : ((2 * ⌊α * (p : ℝ) ^ 2⌋₊ : ℕ) : ℝ) ≤ ((p * (p + 1) : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hreal
    exact (part2_failure law hp hk hkp).2
  have hc2 : ∀ m : ℕ, 64 ≤ m →
      8 * 2 ^ (2 * m - 3) = (2 ^ m) ^ 2 ∧
      1 - 1 / (2 : ℝ) ^ m ≤ 1 - probR law (2 ^ m) (2 ^ (2 * m - 3)) := by
    intro m hm
    have h8 : 8 * 2 ^ (2 * m - 3) = (2 ^ m) ^ 2 := by
      have hsub : 3 + (2 * m - 3) = 2 * m := by omega
      calc 8 * 2 ^ (2 * m - 3) = 2 ^ 3 * 2 ^ (2 * m - 3) := by norm_num
        _ = 2 ^ (3 + (2 * m - 3)) := (pow_add 2 3 (2 * m - 3)).symm
        _ = 2 ^ (2 * m) := by rw [hsub]
        _ = (2 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    refine ⟨h8, ?_⟩
    have hp : 2 ^ 64 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hkp : 2 * 2 ^ (2 * m - 3) ≤ 2 ^ m * (2 ^ m + 1) := by
      have : (2 ^ m) ^ 2 = 2 ^ m * 2 ^ m := sq (2 ^ m)
      nlinarith
    have hk : failConst * ((2 ^ m : ℕ) : ℝ) * Real.log ((2 ^ m : ℕ) : ℝ) ^ law.a ≤
        ((2 ^ (2 * m - 3) : ℕ) : ℝ) := by
      have hlog_eq : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]
      have hmR : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hlog_pos : 0 ≤ Real.log ((2 ^ m : ℕ) : ℝ) := by
        rw [hlog_eq]; exact mul_nonneg (by linarith) (by linarith [Real.log_two_gt_d9])
      have hlog_le_m : Real.log ((2 ^ m : ℕ) : ℝ) ≤ (m : ℝ) := by
        rw [hlog_eq]; nlinarith [Real.log_two_lt_d9]
      have hlog_pow_le : Real.log ((2 ^ m : ℕ) : ℝ) ^ law.a ≤ (m : ℝ) ^ 2 := by
        cases law with
        | gaussian =>
          simp only [ObjectiveLaw.a, pow_one]
          nlinarith
        | rankOne =>
          simp only [ObjectiveLaw.a]
          exact pow_le_pow_left₀ hlog_pos hlog_le_m 2
      have hindR : (2 : ℝ) ^ 44 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m - 3) := by
        exact_mod_cast pow44_mul_sq_le_pow_sub_three hm
      have hadd : m + (m - 3) = 2 * m - 3 := by omega
      push_cast
      calc failConst * (2 : ℝ) ^ m * Real.log ((2 : ℝ) ^ m) ^ law.a
          ≤ (2 : ℝ) ^ 44 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
            unfold failConst
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Nat.cast_pow] using hlog_pow_le
        _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ 44 * (m : ℝ) ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (m - 3) := mul_le_mul_of_nonneg_left hindR (by positivity)
        _ = (2 : ℝ) ^ (m + (m - 3)) := (pow_add (2 : ℝ) m (m - 3)).symm
        _ = (2 : ℝ) ^ (2 * m - 3) := by rw [hadd]
    have hfail := (part2_failure law hp hk hkp).2
    push_cast at hfail
    linarith
  let kseq : ℕ → ℕ := fun p => ⌊(1 / 8 : ℝ) * (p : ℝ) ^ 2⌋₊
  have hkseq_lt : ∀ᶠ p in atTop, 1 ≤ kseq p ∧ 4 * kseq p < p ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 4] with p hp4
    have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    constructor
    · exact Nat.le_floor (by norm_num; nlinarith)
    · have hfl : (kseq p : ℝ) ≤ (1 / 8 : ℝ) * (p : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have hreal : ((4 * kseq p : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hreal
  have hnotT : ¬ Tendsto (fun p => probR law p (kseq p)) atTop (𝓝 1) := by
    intro hT
    have hbd : ∀ᶠ p in atTop, probR law p (kseq p) ≤ 1 / (p : ℝ) :=
      hc1 (1 / 8) (by norm_num) (by norm_num)
    have hgt : ∀ᶠ p in atTop, (1 / 2 : ℝ) < probR law p (kseq p) :=
      hT.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨p, ⟨hp2, hle⟩, hlt⟩ :=
      (((Filter.eventually_ge_atTop 2).and hbd).and hgt).exists
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hinv : 1 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  refine ⟨hc1, hc2, ?_, ?_⟩
  · intro hall
    exact hnotT (hall kseq (hkseq_lt.mono fun p hp => ⟨hp.1, hp.2.le⟩))
  · intro hall
    exact hnotT (hall kseq hkseq_lt)

end OverICARecoveryThreshold
