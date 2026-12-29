/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GaussianSphere

/-!
# Exact `p = 5`, `k = 6` finite-dimensional illustration (C15)

Proves `example_p5_k6`: at `p = 5`, `k = 6 < 25/4`, with `d_i = e_i` (`1 ≤ i ≤ 5`),
`d_6 = j / √5`, `u = (-1, -1, -1, 1, 1)ᵀ / √5`, `G = u uᵀ`, and
`B = (6 I_5 - j jᵀ) / 25`, the six matrices `d_i d_iᵀ` are linearly independent, `B ∈ 𝒦`,
`B ≻ 0`, `⟨G, B⟩ = 29/125 > 1/5 = s_max`, and Program (13) does not recover
an atom.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix

private lemma sqrt_five_sq : (Real.sqrt 5) ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma sqrt_five_mul_self : Real.sqrt 5 * Real.sqrt 5 = 5 :=
  Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma exAtoms_mem_unitSphere (i : Fin 6) : exAtoms i ∈ unitSphere 5 := by
  rw [mem_unitSphere_iff]
  unfold euclidNormSq
  rw [Fin.sum_univ_five]
  fin_cases i <;> simp [exAtoms, div_pow, sqrt_five_sq] <;> norm_num

private lemma exU_mem_unitSphere : exU ∈ unitSphere 5 := by
  rw [mem_unitSphere_iff]
  unfold euclidNormSq
  rw [Fin.sum_univ_five]
  simp only [exU, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [div_pow, sqrt_five_sq]

private lemma exAtoms_rankOne_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 6 => rankOneMat (exAtoms i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h01 : (∑ i : Fin 6, c i • rankOneMat (exAtoms i)) (0 : Fin 5) (1 : Fin 5) = 0 := by
    rw [hc]; rfl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply,
    Fin.sum_univ_six, exAtoms] at h01
  norm_num at h01
  have hc5 : c 5 = 0 := h01
  intro i
  fin_cases i
  · have h := congr_fun (congr_fun hc (0 : Fin 5)) (0 : Fin 5)
    simp [Matrix.sum_apply, rankOneMat, Fin.sum_univ_six, exAtoms, hc5] at h
    exact h
  · have h := congr_fun (congr_fun hc (1 : Fin 5)) (1 : Fin 5)
    simp [Matrix.sum_apply, rankOneMat, Fin.sum_univ_six, exAtoms, hc5] at h
    exact h
  · have h := congr_fun (congr_fun hc (2 : Fin 5)) (2 : Fin 5)
    simp [Matrix.sum_apply, rankOneMat, Fin.sum_univ_six, exAtoms, hc5] at h
    exact h
  · have h := congr_fun (congr_fun hc (3 : Fin 5)) (3 : Fin 5)
    simp [Matrix.sum_apply, rankOneMat, Fin.sum_univ_six, exAtoms, hc5] at h
    exact h
  · have h := congr_fun (congr_fun hc (4 : Fin 5)) (4 : Fin 5)
    simp [Matrix.sum_apply, rankOneMat, Fin.sum_univ_six, exAtoms, hc5] at h
    exact h
  · exact hc5

private lemma exB_eq_atom_combo :
    exB = ∑ j : Fin 5, ((6 : ℝ) / 25) • rankOneMat (exAtoms j.castSucc) +
      (-(1 : ℝ) / 5) • rankOneMat (exAtoms 5) := by
  ext a b
  have h5_inv : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = (1 : ℝ) / 5 := by
    rw [← mul_inv, sqrt_five_mul_self]; norm_num
  simp only [exB, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.one_apply, Matrix.of_apply, rankOneMat, smul_eq_mul, exAtoms]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_five, h5_inv] <;>
    norm_num

private lemma exB_mem_atomSpan : exB ∈ atomSpan exAtoms := by
  rw [exB_eq_atom_combo]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨5, rfl⟩)

private lemma exB_trace : exB.trace = 1 := by
  simp [exB, Matrix.trace, Matrix.diag]
  norm_num

private lemma exB_quadForm (v : Fin 5 → ℝ) :
    v ⬝ᵥ exB.mulVec v =
      (1 : ℝ) / 25 * (6 * (∑ r : Fin 5, (v r) ^ 2) - (∑ r : Fin 5, v r) ^ 2) := by
  simp only [exB, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_five]
  norm_num
  ring

private lemma exB_posDef : exB.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    simp [exB, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · intro v hv
    simp only [star_trivial]
    rw [exB_quadForm]
    have hcs : (∑ r : Fin 5, v r) ^ 2 ≤ 5 * ∑ r : Fin 5, (v r) ^ 2 := by
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 0 - v 3),
        sq_nonneg (v 0 - v 4), sq_nonneg (v 1 - v 2), sq_nonneg (v 1 - v 3),
        sq_nonneg (v 1 - v 4), sq_nonneg (v 2 - v 3), sq_nonneg (v 2 - v 4),
        sq_nonneg (v 3 - v 4)]
    have hpos : 0 < ∑ r : Fin 5, (v r) ^ 2 := by
      have hne : euclidNormSq v ≠ 0 := fun h0 => hv (euclidNormSq_eq_zero.mp h0)
      exact lt_of_le_of_ne (euclidNormSq_nonneg v) (Ne.symm hne)
    nlinarith

private lemma exB_mem_spectrahedron : exB ∈ spectrahedron exAtoms :=
  ⟨exB_mem_atomSpan, exB_trace, exB_posDef.posSemidef⟩

private lemma exU_frobInner_exB : frobInner (rankOneMat exU) exB = 29 / 125 := by
  rw [frobInner_comm, frobInner_rankOneMat, exB_quadForm]
  have hsum_sq : ∑ r : Fin 5, (exU r) ^ 2 = 1 :=
    mem_unitSphere_iff.mp exU_mem_unitSphere
  have hsum : (∑ r : Fin 5, exU r) ^ 2 = 1 / 5 := by
    rw [Fin.sum_univ_five]
    simp only [exU]
    norm_num
    have hring : (-1 / Real.sqrt 5 + -1 / Real.sqrt 5 + -1 / Real.sqrt 5 +
        (Real.sqrt 5)⁻¹ + (Real.sqrt 5)⁻¹) ^ 2 = ((Real.sqrt 5)⁻¹) ^ 2 := by ring
    rw [hring, inv_pow, sqrt_five_sq]
    norm_num
  rw [hsum_sq, hsum]
  norm_num

private lemma exAtoms_score (i : Fin 6) :
    atomScore exAtoms (rankOneMat exU) i = if (i : ℕ) < 5 then (1 : ℝ) / 5 else 1 / 25 := by
  have h_eq : atomScore exAtoms (rankOneMat exU) i = (exAtoms i ⬝ᵥ exU) ^ 2 := by
    unfold atomScore
    rw [← frobInner_rankOneMat, frobInner_eq_sum]
    simp only [rankOneMat, Matrix.of_apply, dotProduct]
    have : ∀ (f g : Fin 5 → ℝ),
        (∑ a : Fin 5, ∑ b : Fin 5, g a * g b * (f a * f b)) =
          (∑ a : Fin 5, f a * g a) ^ 2 := by
      intro f g
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    exact this (exAtoms i) exU
  rw [h_eq]
  have hsq5 : ((Real.sqrt 5)⁻¹) ^ 2 = (1 : ℝ) / 5 := by rw [inv_pow, sqrt_five_sq]; norm_num
  have h5_inv : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = (1 : ℝ) / 5 := by
    rw [← mul_inv, sqrt_five_mul_self]; norm_num
  fin_cases i <;> simp only [exAtoms, exU, dotProduct, Fin.sum_univ_five] <;> norm_num
  · rw [div_pow, sqrt_five_sq]; norm_num
  · rw [div_pow, sqrt_five_sq]; norm_num
  · rw [div_pow, sqrt_five_sq]; norm_num
  · have hring : ((Real.sqrt 5)⁻¹ * (-1 / Real.sqrt 5) + (Real.sqrt 5)⁻¹ * (-1 / Real.sqrt 5) +
        (Real.sqrt 5)⁻¹ * (-1 / Real.sqrt 5) + (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ +
        (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹) ^ 2 =
        ((Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹) ^ 2 := by ring
    rw [hring, h5_inv]
    norm_num

private lemma exAtoms_sMax : sMax exAtoms (rankOneMat exU) = 1 / 5 := by
  unfold sMax
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i => ?_
    rw [exAtoms_score]
    split_ifs <;> norm_num
  · have hbdd : BddAbove (Set.range (atomScore exAtoms (rankOneMat exU))) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have h0 := le_ciSup hbdd (0 : Fin 6)
    rw [exAtoms_score] at h0
    simpa using h0

/-- **C15** (Exact finite-dimensional illustration). At `p = 5`, `k = 6 < 25/4`, with
    `d_i = e_i` (`1 ≤ i ≤ 5`), `d_6 = j/√5`, `u = (-1,-1,-1,1,1)ᵀ/√5` and `G = uuᵀ`,
    the six directions and `u` are unit vectors, the six matrices `d_i d_iᵀ` are linearly independent,
    `B = (6 I₅ - j jᵀ)/25` satisfies
    `B ∈ 𝒦` and `B ≻ 0`, `⟨G, B⟩ = 29/125 > 1/5 = max_i d_iᵀ G d_i`, and hence Program (13) does
    not recover an atom. -/
theorem example_p5_k6 :
    (6 : ℝ) < 5 ^ 2 / 4 ∧ (∀ i, exAtoms i ∈ unitSphere 5) ∧ exU ∈ unitSphere 5 ∧
    LinearIndependent ℝ (fun i : Fin 6 => rankOneMat (exAtoms i)) ∧
    exB ∈ spectrahedron exAtoms ∧ exB.PosDef ∧
    frobInner (rankOneMat exU) exB = 29 / 125 ∧
    sMax exAtoms (rankOneMat exU) = 1 / 5 ∧ (1 : ℝ) / 5 < 29 / 125 ∧
    ¬ RecoversAnAtom exAtoms (rankOneMat exU) := by
  refine ⟨by norm_num, exAtoms_mem_unitSphere, exU_mem_unitSphere,
    exAtoms_rankOne_linearIndependent, exB_mem_spectrahedron, exB_posDef,
    exU_frobInner_exB, exAtoms_sMax, by norm_num, ?_⟩
  rw [not_recoversAtom_iff_exists_strict (by norm_num : 1 ≤ 6)]
  refine ⟨exB, exB_mem_spectrahedron, fun i => ?_⟩
  rw [exU_frobInner_exB, frobInner_rankOneMat]
  change atomScore exAtoms (rankOneMat exU) i < 29 / 125
  rw [exAtoms_score]
  split_ifs <;> norm_num

end OverICARecoveryThreshold
