/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold

/-!
# Definitional Sanity, Negative Boundary, and Hypothesis-Satisfiability Witnesses

Kernel-checked sanity suite exercising every Spec definition occurring in the 15 compared
theorems (`C1`–`C15`) with affirmative and negative tests, together with exact kernel-bound
hypothesis-satisfiability witnesses for all 12 binder-bearing compared theorems.
-/

@[expose] public section

namespace OverICARecoveryThreshold.Sanity

open scoped BigOperators Matrix
open Filter Topology MeasureTheory

/-! ## Concrete `p = 2` Basis Fixture -/

/-- Standard basis atoms `d₀ = e₀`, `d₁ = e₁` in `ℝ²`. -/
def stdBasis2 : Fin 2 → Fin 2 → ℝ :=
  fun i => Pi.single i (1 : ℝ)

/-- Rank-one objective `G = e₀ e₀ᵀ` on `ℝ²`. -/
def e0RankOne : Matrix (Fin 2) (Fin 2) ℝ :=
  rankOneMat (stdBasis2 0)

/-! ## Part 1: Affirmative and Negative Definition Tests -/

theorem euclidNormSq_stdBasis2_aff (i : Fin 2) : euclidNormSq (stdBasis2 i) = 1 := by
  fin_cases i <;> simp [stdBasis2, euclidNormSq, Fin.sum_univ_two]

theorem euclidNormSq_stdBasis2_neg : euclidNormSq (stdBasis2 0) ≠ 0 := by
  rw [euclidNormSq_stdBasis2_aff 0]; norm_num

theorem euclidNorm_stdBasis2_aff : euclidNorm (stdBasis2 0) = 1 := by
  unfold euclidNorm; rw [euclidNormSq_stdBasis2_aff 0, Real.sqrt_one]

theorem euclidNorm_zero_neg : euclidNorm (0 : Fin 2 → ℝ) ≠ 1 := by
  unfold euclidNorm euclidNormSq; simp

theorem unitSphere_stdBasis2_aff (i : Fin 2) : stdBasis2 i ∈ unitSphere 2 := by
  rw [mem_unitSphere_iff]; exact euclidNormSq_stdBasis2_aff i

theorem unitSphere_zero_neg : (0 : Fin 2 → ℝ) ∉ unitSphere 2 := by
  rw [mem_unitSphere_iff]; simp [euclidNormSq]

theorem unitNormalize_stdBasis2_aff : unitNormalize (stdBasis2 0) = stdBasis2 0 := by
  unfold unitNormalize
  rw [euclidNorm_stdBasis2_aff]
  simp

theorem unitNormalize_zero_neg : unitNormalize (0 : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  have he : euclidNorm (0 : Fin 2 → ℝ) = 0 := by unfold euclidNorm euclidNormSq; simp
  simp [unitNormalize, he] at h0

theorem rankOneMat_e0_entries_aff :
    rankOneMat (stdBasis2 0) 0 0 = 1 ∧ rankOneMat (stdBasis2 0) 0 1 = 0 ∧
      rankOneMat (stdBasis2 0) 1 1 = 0 := by
  simp [stdBasis2, rankOneMat]

theorem rankOneMat_e0_neg : rankOneMat (stdBasis2 0) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [stdBasis2, rankOneMat] at h00

theorem frobInner_id2_aff :
    frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 2 := by
  simp [frobInner, Matrix.trace, Matrix.diag]

theorem frobInner_id2_neg :
    frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ≠ 0 := by
  rw [frobInner_id2_aff]; norm_num

theorem frobNormSq_id2_aff :
    frobNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  unfold frobNormSq; exact frobInner_id2_aff

theorem frobNormSq_id2_neg :
    frobNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  rw [frobNormSq_id2_aff]; norm_num

theorem lambdaMax_id2_aff :
    lambdaMax (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  unfold lambdaMax
  have hset : {r : ℝ | ∃ v ∈ unitSphere 2, r = v ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v} = {1} := by
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv]
      rfl
    · intro hr; rw [Set.mem_singleton_iff] at hr; subst hr
      refine ⟨stdBasis2 0, unitSphere_stdBasis2_aff 0, ?_⟩
      rw [Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct, euclidNormSq_stdBasis2_aff 0]
  rw [hset, csSup_singleton]

theorem lambdaMax_id2_neg :
    lambdaMax (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  rw [lambdaMax_id2_aff]; norm_num

theorem symPart_id2_aff :
    symPart (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [symPart]; try norm_num)

theorem symPart_e0_neg :
    symPart e0RankOne ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [symPart, e0RankOne, stdBasis2, rankOneMat] at h00

theorem atomSpan_e0_aff : e0RankOne ∈ atomSpan stdBasis2 :=
  Submodule.subset_span ⟨0, rfl⟩

theorem atomSpan_offDiag_neg :
    Matrix.of (fun i j : Fin 2 => if i = j then (0 : ℝ) else 1) ∉ atomSpan stdBasis2 := by
  intro hmem
  have hdiag : ∀ A ∈ atomSpan stdBasis2, A 0 1 = 0 := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [stdBasis2, rankOneMat]
    · simp
    · intro X Y _ _ hX hY; simp [hX, hY]
    · intro c X _ hX; simp [hX]
  have h01 := hdiag _ hmem
  simp at h01

theorem spectrahedron_e0_aff : e0RankOne ∈ spectrahedron stdBasis2 :=
  ⟨atomSpan_e0_aff, by simp [e0RankOne, stdBasis2, rankOneMat, Matrix.trace, Matrix.diag],
    rankOneMat_posSemidef (stdBasis2 0)⟩

theorem spectrahedron_zero_neg : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ spectrahedron stdBasis2 := by
  rintro ⟨_, htr, _⟩
  simp at htr

theorem objectiveLaw_a_aff :
    ObjectiveLaw.gaussian.a = 1 ∧ ObjectiveLaw.rankOne.a = 2 :=
  ⟨rfl, rfl⟩

theorem objectiveLaw_a_neg :
    ObjectiveLaw.gaussian.a ≠ ObjectiveLaw.rankOne.a := by
  decide

theorem atomScore_stdBasis2_aff :
    atomScore stdBasis2 e0RankOne 0 = 1 ∧ atomScore stdBasis2 e0RankOne 1 = 0 := by
  simp [atomScore, e0RankOne, stdBasis2, rankOneMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem atomScore_stdBasis2_neg :
    atomScore stdBasis2 e0RankOne 0 ≠ 0 := by
  rw [atomScore_stdBasis2_aff.1]; norm_num

theorem sMax_stdBasis2_aff : sMax stdBasis2 e0RankOne = 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · change atomScore stdBasis2 e0RankOne 0 ≤ 1
      rw [atomScore_stdBasis2_aff.1]
    · change atomScore stdBasis2 e0RankOne 1 ≤ 1
      rw [atomScore_stdBasis2_aff.2]; norm_num
  · rw [← atomScore_stdBasis2_aff.1]; exact atomScore_le_sMax stdBasis2 e0RankOne 0

theorem sMax_stdBasis2_neg : sMax stdBasis2 e0RankOne ≠ 0 := by
  rw [sMax_stdBasis2_aff]; norm_num

theorem isScoreMatch_e0_aff : IsScoreMatch stdBasis2 e0RankOne e0RankOne :=
  ⟨rankOneMat_isHermitian (stdBasis2 0), fun _ => rfl⟩

theorem isScoreMatch_zero_neg : ¬ IsScoreMatch stdBasis2 e0RankOne 0 := by
  rintro ⟨_, h⟩
  have h0 := h 0
  rw [atomScore_stdBasis2_aff.1] at h0
  simp at h0

theorem hasTopEigenspace_e0_aff :
    HasTopEigenspace e0RankOne 1 (stdBasis2 0) := by
  constructor
  · intro v
    simp only [e0RankOne, stdBasis2, rankOneMat, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_two, Pi.single_apply]
    norm_num
    nlinarith [sq_nonneg (v 1)]
  · intro v
    constructor
    · intro hv
      have h1 := congr_fun hv 1
      simp only [e0RankOne, stdBasis2, rankOneMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two, Pi.single_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h1
      norm_num at h1
      refine ⟨v 0, ?_⟩
      ext r; fin_cases r <;> simp [stdBasis2, ← h1]
    · rintro ⟨c, rfl⟩
      ext r; fin_cases r <;>
        simp [e0RankOne, stdBasis2, rankOneMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem hasTopEigenspace_zero_neg :
    ¬ HasTopEigenspace (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (stdBasis2 0) := by
  rintro ⟨_, h⟩
  have h0 := (h (stdBasis2 0)).mpr ⟨1, (one_smul ℝ _).symm⟩
  have h00 := congr_fun h0 0
  simp [stdBasis2] at h00

theorem isFrobProjection_e0_aff :
    IsFrobProjection stdBasis2 e0RankOne e0RankOne :=
  ⟨atomSpan_e0_aff, fun _ _ => by simp [frobInner]⟩

theorem isFrobProjection_zero_neg :
    ¬ IsFrobProjection stdBasis2 e0RankOne 0 := by
  rintro ⟨_, horth⟩
  have h0 := horth e0RankOne atomSpan_e0_aff
  simp [frobInner, e0RankOne, stdBasis2, rankOneMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two] at h0

theorem frobProj_e0_aff :
    frobProj stdBasis2 e0RankOne = e0RankOne :=
  frobProj_eq_of_isFrobProjection isFrobProjection_e0_aff

theorem frobProj_e0_neg :
    frobProj stdBasis2 e0RankOne ≠ 0 := by
  rw [frobProj_e0_aff]; exact rankOneMat_e0_neg

theorem isDualCertificate_e0_aff :
    IsDualCertificate stdBasis2 e0RankOne e0RankOne := by
  have hsym : symPart e0RankOne = e0RankOne := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symPart, e0RankOne, stdBasis2, rankOneMat]; norm_num
  have hproj : frobProj stdBasis2 (symPart e0RankOne) = e0RankOne := by
    rw [hsym]; exact frobProj_e0_aff
  refine ⟨0, ?_, ⟨0, Matrix.isHermitian_zero, fun _ _ => by simp [frobInner], by rw [hproj, add_zero]⟩, ?_⟩
  · rw [atomScore_stdBasis2_aff.1, sMax_stdBasis2_aff]
  · rw [sMax_stdBasis2_aff]; exact hasTopEigenspace_e0_aff

theorem isDualCertificate_zero_neg :
    ¬ IsDualCertificate stdBasis2 e0RankOne 0 := by
  rintro ⟨i, hi, _, htop⟩
  rw [sMax_stdBasis2_aff] at hi htop
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · change atomScore stdBasis2 e0RankOne 1 = 1 at hi
      rw [atomScore_stdBasis2_aff.2] at hi; norm_num at hi
  subst hi0
  exact hasTopEigenspace_zero_neg htop

theorem hasDualCertificate_e0_aff : HasDualCertificate stdBasis2 e0RankOne :=
  ⟨e0RankOne, isDualCertificate_e0_aff⟩

theorem hasDualCertificate_empty_neg :
    ¬ HasDualCertificate (Fin.elim0 : Fin 0 → Fin 2 → ℝ) e0RankOne := by
  rintro ⟨_, i, _⟩
  exact Fin.elim0 i

theorem uniquelyRecoversTop_e0_aff : UniquelyRecoversTop stdBasis2 e0RankOne := by
  have hS_psd : (rankOneMat (stdBasis2 1)).PosSemidef := rankOneMat_posSemidef (stdBasis2 1)
  have hker : ∀ v, (rankOneMat (stdBasis2 1)).mulVec v = 0 ↔ ∃ c : ℝ, v = c • stdBasis2 0 := by
    intro v; constructor
    · intro hv
      have h1 := congr_fun hv 1
      simp [stdBasis2, rankOneMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
      refine ⟨v 0, ?_⟩
      ext r; fin_cases r <;> simp [stdBasis2, h1]
    · rintro ⟨c, rfl⟩
      ext r; fin_cases r <;>
        simp [stdBasis2, rankOneMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinterp : ∀ i : Fin 2, stdBasis2 i ⬝ᵥ (rankOneMat (stdBasis2 1)).mulVec (stdBasis2 i) =
      atomScore stdBasis2 e0RankOne 0 - atomScore stdBasis2 e0RankOne i := by
    intro i; fin_cases i <;>
      simp [stdBasis2, e0RankOne, atomScore, rankOneMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htop : ∀ j : Fin 2, j ≠ 0 → atomScore stdBasis2 e0RankOne j < atomScore stdBasis2 e0RankOne 0 := by
    intro j hj; fin_cases j
    · exact (hj rfl).elim
    · change atomScore stdBasis2 e0RankOne 1 < atomScore stdBasis2 e0RankOne 0
      rw [atomScore_stdBasis2_aff.2, atomScore_stdBasis2_aff.1]; norm_num
  exact (unique_recovery_and_dual_cert_of_slack unitSphere_stdBasis2_aff htop hS_psd hker hinterp).1

theorem isUniqueMaximizer_e0_aff : IsUniqueMaximizer stdBasis2 e0RankOne e0RankOne := by
  obtain ⟨i, hi, _, hmax⟩ := uniquelyRecoversTop_e0_aff
  rw [sMax_stdBasis2_aff] at hi
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · change atomScore stdBasis2 e0RankOne 1 = 1 at hi
      rw [atomScore_stdBasis2_aff.2] at hi; norm_num at hi
  subst hi0
  exact hmax

theorem isUniqueMaximizer_zero_neg : ¬ IsUniqueMaximizer stdBasis2 e0RankOne 0 := by
  rintro ⟨hmem, _⟩
  exact spectrahedron_zero_neg hmem

theorem recoversAnAtom_e0_aff : RecoversAnAtom stdBasis2 e0RankOne := by
  obtain ⟨_, hmax⟩ := isUniqueMaximizer_e0_aff
  refine ⟨0, fun B hB => ?_⟩
  by_cases hEq : B = e0RankOne
  · rw [hEq]; exact le_rfl
  · exact (hmax B hB hEq).le

theorem programOpt_e0_aff : programOpt stdBasis2 e0RankOne = 1 := by
  have hset := program13_setting (by omega : 1 ≤ 2) stdBasis2 unitSphere_stdBasis2_aff e0RankOne
  have hopt : programOpt stdBasis2 e0RankOne = sMax stdBasis2 e0RankOne :=
    hset.2.2.2.2.2.2.mp recoversAnAtom_e0_aff
  rw [hopt, sMax_stdBasis2_aff]

theorem programOpt_e0_neg : programOpt stdBasis2 e0RankOne ≠ 0 := by
  rw [programOpt_e0_aff]; norm_num

theorem strictPDBeatsAtoms_e0_neg : ¬ StrictPDBeatsAtoms stdBasis2 e0RankOne := by
  rintro ⟨B, hB, _, hgt⟩
  have hset := program13_setting (by omega : 1 ≤ 2) stdBasis2 unitSphere_stdBasis2_aff e0RankOne
  obtain ⟨Bstar, _, hmax, hopt⟩ := hset.2.2.2.1
  have hle : frobInner e0RankOne B ≤ programOpt stdBasis2 e0RankOne := by
    rw [hopt]; exact hmax B hB
  rw [programOpt_e0_aff] at hle
  rw [sMax_stdBasis2_aff] at hgt
  linarith

theorem strictPDBeatsAtoms_ex_aff : StrictPDBeatsAtoms exAtoms (rankOneMat exU) := by
  have hex := example_p5_k6
  refine ⟨exB, hex.2.2.2.2.1, hex.2.2.2.2.2.1, ?_⟩
  rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact hex.2.2.2.2.2.2.2.2.1

theorem recoversAnAtom_ex_neg : ¬ RecoversAnAtom exAtoms (rankOneMat exU) :=
  example_p5_k6.2.2.2.2.2.2.2.2.2

theorem uniquelyRecoversTop_ex_neg : ¬ UniquelyRecoversTop exAtoms (rankOneMat exU) := by
  rintro ⟨i, _, _, _, hmax⟩
  apply recoversAnAtom_ex_neg
  refine ⟨i, fun B hB => ?_⟩
  by_cases hEq : B = rankOneMat (exAtoms i)
  · rw [hEq]
  · exact (hmax B hB hEq).le

theorem exAtoms_unit_aff : exAtoms 0 ∈ unitSphere 5 :=
  example_p5_k6.2.1 0

theorem exAtoms_distinct_neg : exAtoms 0 ≠ exAtoms 1 := by
  intro h
  have h0 := congr_fun h 0
  simp [exAtoms] at h0

theorem exU_unit_aff : exU ∈ unitSphere 5 :=
  example_p5_k6.2.2.1

theorem exU_nonzero_neg : exU ≠ 0 := by
  intro h
  have h0 := exU_unit_aff
  rw [h, mem_unitSphere_iff] at h0
  simp [euclidNormSq] at h0

theorem exB_mem_aff : exB ∈ spectrahedron exAtoms :=
  example_p5_k6.2.2.2.2.1

theorem exB_nonzero_neg : exB ≠ 0 := by
  intro h
  have htr := exB_mem_aff.2.1
  rw [h] at htr
  simp at htr

theorem stdGauss_univ_aff : stdGauss 2 Set.univ = 1 :=
  measure_univ

theorem stdGauss_univ_neg : stdGauss 2 Set.univ ≠ 0 := by
  rw [stdGauss_univ_aff]; exact one_ne_zero

theorem sphereMeasure_univ_aff : sphereMeasure 2 Set.univ = 1 :=
  measure_univ

theorem sphereMeasure_univ_neg : sphereMeasure 2 Set.univ ≠ 0 := by
  rw [sphereMeasure_univ_aff]; exact one_ne_zero

theorem atomsMeasure_univ_aff : atomsMeasure 2 2 Set.univ = 1 :=
  measure_univ

theorem atomsMeasure_univ_neg : atomsMeasure 2 2 Set.univ ≠ 0 := by
  rw [atomsMeasure_univ_aff]; exact one_ne_zero

theorem gaussMatMeasure_univ_aff : gaussMatMeasure 2 Set.univ = 1 :=
  measure_univ

theorem gaussMatMeasure_univ_neg : gaussMatMeasure 2 Set.univ ≠ 0 := by
  rw [gaussMatMeasure_univ_aff]; exact one_ne_zero

theorem jointGaussMeasure_univ_aff : jointGaussMeasure 2 2 Set.univ = 1 :=
  measure_univ

theorem jointGaussMeasure_univ_neg : jointGaussMeasure 2 2 Set.univ ≠ 0 := by
  rw [jointGaussMeasure_univ_aff]; exact one_ne_zero

theorem jointRankOneMeasure_univ_aff : jointRankOneMeasure 2 2 Set.univ = 1 :=
  measure_univ

theorem jointRankOneMeasure_univ_neg : jointRankOneMeasure 2 2 Set.univ ≠ 0 := by
  rw [jointRankOneMeasure_univ_aff]; exact one_ne_zero

theorem lawProb_true_aff : lawProb .gaussian 2 2 (fun _ _ => True) = 1 := by
  simp [lawProb, measure_univ]

theorem lawProb_false_neg : lawProb .gaussian 2 2 (fun _ _ => False) ≠ 1 := by
  simp [lawProb]

theorem probU_simplex_aff : probU .gaussian 2 2 = 1 :=
  (finite_simplex_case (by omega : 2 ≤ 2) (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)).2 .gaussian

theorem probU_simplex_neg : probU .gaussian 2 2 ≠ 0 := by
  rw [probU_simplex_aff]; norm_num

theorem probR_boundary_aff : probR .gaussian 2 3 < 1 :=
  boundary_k_eq_p_add_one .gaussian (by omega)

theorem probR_boundary_neg : probR .gaussian 2 3 ≠ 1 :=
  ne_of_lt probR_boundary_aff

theorem recConst_pos_aff : 0 < recConst := by
  unfold recConst; norm_num

theorem recConst_nonzero_neg : recConst ≠ 0 :=
  ne_of_gt recConst_pos_aff

theorem failConst_pos_aff : 0 < failConst := by
  unfold failConst; norm_num

theorem failConst_nonzero_neg : failConst ≠ 0 :=
  ne_of_gt failConst_pos_aff

theorem recoveryRange_nonempty_aff :
    ∃ p : ℕ, (recoveryRange .gaussian p).Nonempty := by
  obtain ⟨p₀, hne, _, _⟩ := part1_unique_recovery .gaussian
  exact ⟨p₀, hne p₀ le_rfl⟩

theorem recoveryRange_small_neg : 2 ∉ recoveryRange .gaussian 2 := by
  rintro ⟨hlt, _⟩; omega

theorem sphereScoreVar_zero_aff : sphereScoreVar (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [sphereScoreVar_eq_sigmaG_sq (by omega : 2 ≤ 2) 0]
  simp [sigmaG, traceFreePart, symPart, frobNormSq, frobInner]

theorem sphereScoreVar_e0_neg : sphereScoreVar e0RankOne ≠ 0 := by
  rw [sphereScoreVar_eq_sigmaG_sq (by omega : 2 ≤ 2) e0RankOne]
  have htr : e0RankOne.trace = 1 := by
    simp [e0RankOne, stdBasis2, rankOneMat, Matrix.trace, Matrix.diag]
  have htf00 : traceFreePart e0RankOne 0 0 = 1 / 2 := by
    unfold traceFreePart; rw [htr]
    simp [symPart, e0RankOne, stdBasis2, rankOneMat]
  have hfrob : 0 < frobNormSq (traceFreePart e0RankOne) := by
    unfold frobNormSq frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have h00 : traceFreePart e0RankOne 0 0 * traceFreePart e0RankOne 0 0 = 1 / 4 := by
      rw [htf00]; norm_num
    nlinarith [sq_nonneg (traceFreePart e0RankOne 1 0),
      sq_nonneg (traceFreePart e0RankOne 0 1),
      sq_nonneg (traceFreePart e0RankOne 1 1)]
  have hpos : 0 < sigmaG e0RankOne ^ 2 := by
    unfold sigmaG
    rw [Real.sq_sqrt (by positivity)]
    positivity
  exact ne_of_gt hpos

theorem tendstoZeroInProb_zero_aff :
    TendstoZeroInProb (fun p => sphereMeasure (p + 1)) (fun _ _ => 0) := by
  intro ε hε
  have hempty : ∀ p, {ω : Fin (p + 1) → ℝ | ε ≤ |(0 : ℝ)|} = ∅ := fun p => by
    ext ω; simp [not_le.mpr hε]
  simp only [hempty, measure_empty, ENNReal.toReal_zero]
  exact tendsto_const_nhds

theorem tendstoZeroInProb_one_neg :
    ¬ TendstoZeroInProb (fun p => sphereMeasure (p + 1)) (fun _ _ => 1) := by
  intro h
  have h1 := h 1 one_pos
  have huniv : ∀ p, {ω : Fin (p + 1) → ℝ | (1 : ℝ) ≤ |(1 : ℝ)|} = Set.univ := fun p => by
    ext ω; simp
  simp only [huniv, measure_univ, ENNReal.toReal_one] at h1
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h01

/-! ## Part 2: Kernel-Bound Hypothesis-Satisfiability Witnesses (All 12 Binder-Bearing Theorems) -/

/-- Hypothesis-satisfiability witness for `atoms_linearIndependent_ae` (`C1`). -/
theorem atoms_linearIndependent_ae_hyp_sat :
    ∃ (p : ℕ) (k : ℕ) (_ : 2 ≤ p) (_ : 1 ≤ k) (_ : 2 * k ≤ p * (p + 1)), True :=
  ⟨2, 3, by omega, by omega, by omega, trivial⟩

/-- Hypothesis-satisfiability witness for `program13_setting` (`C2`). -/
theorem program13_setting_hyp_sat :
    ∃ (p : ℕ) (k : ℕ) (_ : 1 ≤ k) (D : Fin k → Fin p → ℝ)
      (_ : ∀ (i : Fin k), D i ∈ unitSphere p) (G : Matrix (Fin p) (Fin p) ℝ), True :=
  ⟨2, 2, by omega, stdBasis2, unitSphere_stdBasis2_aff, e0RankOne, trivial⟩

/-- Hypothesis-satisfiability witness for `part1_unique_recovery` (`C3`). -/
theorem part1_unique_recovery_hyp_sat :
    ∃ (law : ObjectiveLaw), True :=
  ⟨.gaussian, trivial⟩

/-- Hypothesis-satisfiability witness for `finite_simplex_case` (`C4`). -/
theorem finite_simplex_case_hyp_sat :
    ∃ (p : ℕ) (k : ℕ) (_ : 2 ≤ p) (_ : 1 ≤ k) (_ : k ≤ p), True :=
  ⟨2, 2, by omega, by omega, by omega, trivial⟩

/-- Hypothesis-satisfiability witness for `boundary_k_eq_p_add_one` (`C5`). -/
theorem boundary_k_eq_p_add_one_hyp_sat :
    ∃ (law : ObjectiveLaw) (p : ℕ) (_ : 2 ≤ p), True :=
  ⟨.gaussian, 2, by omega, trivial⟩

/-- Hypothesis-satisfiability witness for `part2_failure` (`C6`). -/
theorem part2_failure_hyp_sat :
    ∃ (law : ObjectiveLaw) (p : ℕ) (k : ℕ) (_ : 2 ^ 64 ≤ p)
      (_ : failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (k : ℝ))
      (_ : 2 * k ≤ p * (p + 1)), True := by
  refine ⟨.gaussian, 2 ^ 100, 2 ^ 197, by norm_num, ?_, by norm_num, trivial⟩
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlogp : Real.log ((2 ^ 100 : ℕ) : ℝ) ≤ 100 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast; nlinarith
  simp only [ObjectiveLaw.a, pow_one]
  calc failConst * ((2 ^ 100 : ℕ) : ℝ) * Real.log ((2 ^ 100 : ℕ) : ℝ)
      ≤ failConst * ((2 ^ 100 : ℕ) : ℝ) * 100 :=
        mul_le_mul_of_nonneg_left hlogp (by unfold failConst; positivity)
    _ ≤ ((2 ^ 197 : ℕ) : ℝ) := by unfold failConst; norm_num

/-- Hypothesis-satisfiability witness for `corollary1_quadratic_regime` (`C7`). -/
theorem corollary1_quadratic_regime_hyp_sat :
    ∃ (law : ObjectiveLaw), True :=
  ⟨.gaussian, trivial⟩

private lemma exists_recovery_sequence (law : ObjectiveLaw) :
    ∃ kseq : ℕ → ℕ, ∀ᶠ p in atTop, kseq p ∈ recoveryRange law p := by
  obtain ⟨p₀, hne, _, _⟩ := part1_unique_recovery law
  refine ⟨fun p => if hp : p₀ ≤ p then (hne p hp).choose else 0, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨p₀, fun p hp => by simp only [hp, ↓reduceDIte]; exact (hne p hp).choose_spec⟩

/-- Hypothesis-satisfiability witness for `dual_certificate_exists` (`C10`). -/
theorem dual_certificate_exists_hyp_sat :
    ∃ (law : ObjectiveLaw) (kseq : ℕ → ℕ)
      (_ : ∀ᶠ (p : ℕ) in Filter.atTop, kseq p ∈ recoveryRange law p), True := by
  obtain ⟨kseq, hk⟩ := exists_recovery_sequence .gaussian
  exact ⟨.gaussian, kseq, hk, trivial⟩

/-- Hypothesis-satisfiability witness for `dual_gaussian_gap_ratio` (`C11`). -/
theorem dual_gaussian_gap_ratio_hyp_sat :
    ∃ (kseq : ℕ → ℕ)
      (_ : ∀ᶠ (p : ℕ) in Filter.atTop, kseq p ∈ recoveryRange ObjectiveLaw.gaussian p)
      (ε : ℝ) (_ : 0 < ε), True := by
  obtain ⟨kseq, hk⟩ := exists_recovery_sequence .gaussian
  exact ⟨kseq, hk, 1, one_pos, trivial⟩

/-- Hypothesis-satisfiability witness for `dual_rankOne_estimates` (`C12`). -/
theorem dual_rankOne_estimates_hyp_sat :
    ∃ (kseq : ℕ → ℕ)
      (_ : ∀ᶠ (p : ℕ) in Filter.atTop, kseq p ∈ recoveryRange ObjectiveLaw.rankOne p), True := by
  obtain ⟨kseq, hk⟩ := exists_recovery_sequence .rankOne
  exact ⟨kseq, hk, trivial⟩

/-- Hypothesis-satisfiability witness for `minNorm_scoreMatch` (`C13`). -/
theorem minNorm_scoreMatch_hyp_sat :
    ∃ (p : ℕ) (k : ℕ) (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
      (_ : G.IsHermitian), True :=
  ⟨2, 2, stdBasis2, e0RankOne, rankOneMat_isHermitian (stdBasis2 0), trivial⟩

/-- Hypothesis-satisfiability witness for `dual_rankOne_projection_fails` (`C14`). -/
theorem dual_rankOne_projection_fails_hyp_sat :
    ∃ (ε : ℝ) (_ : 0 < ε) (kseq : ℕ → ℕ)
      (_ : ∀ᶠ (p : ℕ) in Filter.atTop,
        (1 + ε) * (p : ℝ) * Real.log (p : ℝ) ≤ (kseq p : ℝ) ∧
        kseq p ∈ recoveryRange ObjectiveLaw.rankOne p), True := by
  let P0 : ℕ := Nat.ceil (Real.exp (failConst / recConst + 1)) + 2
  refine ⟨1, one_pos, fun p => ⌈failConst * (p : ℝ) * Real.log (p : ℝ)⌉₊, ?_, trivial⟩
  rw [Filter.eventually_atTop]
  refine ⟨P0, fun p hp => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog : failConst / recConst + 1 ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp_pos]
    have h1 : Real.exp (failConst / recConst + 1) ≤
        (Nat.ceil (Real.exp (failConst / recConst + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (failConst / recConst + 1)) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (le_trans (by omega : Nat.ceil _ ≤ P0) hp)
    linarith
  have hL_ge : (10 ^ 6 : ℝ) ≤ Real.log (p : ℝ) := by
    unfold failConst recConst at hlog; norm_num at hlog; linarith
  have hceil_ge : failConst * (p : ℝ) * Real.log (p : ℝ) ≤
      (⌈failConst * (p : ℝ) * Real.log (p : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceil_lt : (⌈failConst * (p : ℝ) * Real.log (p : ℝ)⌉₊ : ℝ) <
      failConst * (p : ℝ) * Real.log (p : ℝ) + 1 := Nat.ceil_lt_add_one (by unfold failConst; positivity)
  have hfc_gt2 : (2 : ℝ) < failConst := by unfold failConst; norm_num
  have hwidth : 1 < recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 -
      failConst * (p : ℝ) * Real.log (p : ℝ) := by
    have hfac : recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 -
        failConst * (p : ℝ) * Real.log (p : ℝ) =
        recConst * (p : ℝ) * Real.log (p : ℝ) * (Real.log (p : ℝ) - failConst / recConst) := by
      unfold recConst; field_simp
    rw [hfac]
    have h1 : (1 : ℝ) ≤ Real.log (p : ℝ) - failConst / recConst := by linarith
    have hp_ge : (10 ^ 6 : ℝ) ≤ (p : ℝ) := by
      have : Real.log (p : ℝ) ≤ (p : ℝ) := le_trans (Real.log_le_sub_one_of_pos hp_pos) (by linarith)
      linarith
    have h2 : (1 : ℝ) < recConst * (p : ℝ) * Real.log (p : ℝ) := by unfold recConst; nlinarith
    nlinarith
  refine ⟨by nlinarith, ⟨?_, ?_⟩⟩
  · have h1 : (1 : ℝ) < failConst * Real.log (p : ℝ) := by nlinarith
    have hpk : (p : ℝ) < (⌈failConst * (p : ℝ) * Real.log (p : ℝ)⌉₊ : ℝ) := by nlinarith
    exact_mod_cast hpk
  · simp only [ObjectiveLaw.a]; linarith

end OverICARecoveryThreshold.Sanity
