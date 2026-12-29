/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GramSquaredOpNorm
public import OverICARecoveryThreshold.RankOneScoreScale

/-!
# Lemma 5.1 (Global Projection Asymptotic) and C14 (`dual_rankOne_projection_fails`)

Proves:
1. Exact formula `p uᵀ Π_W(u uᵀ) u = p⁻¹ zᵀ (gramSqMat D)⁻¹ z` whenever `gramSqMat D` is
   invertible, where `z_i = p (u · d_i)²`.
2. `dual_rankOne_proj_estimate`: for `p < k ≤ c₂ p (log p)²`,
   `p uᵀ Π_W(u uᵀ) u - 2k/p - k/(p+k) → 0` in probability under `jointRankOneMeasure`
   (the Frobenius-projection half of **C12**).
3. **C14** (`dual_rankOne_projection_fails`): for fixed `ε > 0` and `(1 + ε) p log p ≤ k ≤ c₂ p (log p)²`,
   `sMax D (u uᵀ) < lambdaMax (frobProj D (u uᵀ))` with probability tending to `1`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Exact formula for `uᵀ Π_W(uuᵀ) u` and `modelMInv` quadratic form -/

lemma quadForm_le_lambdaMax {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) {u : Fin p → ℝ}
    (hu : u ∈ unitSphere p) :
    u ⬝ᵥ B.mulVec u ≤ lambdaMax B := by
  unfold lambdaMax
  refine le_csSup ?_ ⟨u, hu, rfl⟩
  refine ⟨opNorm B, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h := abs_quadForm_le_opNorm B v
  rw [mem_unitSphere_iff.mp hv, mul_one] at h
  exact (le_abs_self _).trans h

/-- Whenever `gramSqMat D` is invertible, `Π_W(u uᵀ) = ∑ α_i d_i d_iᵀ` with
    `α = (gramSqMat D)⁻¹ (u · d_i)²`, and `p uᵀ Π_W(u uᵀ) u = p⁻¹ zᵀ (gramSqMat D)⁻¹ z`
    for `z_i = p (u · d_i)²`. -/
lemma rankOne_frobProj_quadForm_eq {p k : ℕ} (hp : 0 < p)
    (D : Fin k → Fin p → ℝ) (u : Fin p → ℝ)
    (hGinv : gramSqMat D * (gramSqMat D)⁻¹ = 1) :
    let z : Fin k → ℝ := fun i => (p : ℝ) * (u ⬝ᵥ D i) ^ 2
    (p : ℝ) * (u ⬝ᵥ (frobProj D (rankOneMat u)).mulVec u) =
      (p : ℝ)⁻¹ * (z ⬝ᵥ (gramSqMat D)⁻¹.mulVec z) := by
  intro z
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let c : Fin k → ℝ := fun i => (u ⬝ᵥ D i) ^ 2
  let α : Fin k → ℝ := (gramSqMat D)⁻¹.mulVec c
  let P : Matrix (Fin p) (Fin p) ℝ := ∑ i : Fin k, α i • rankOneMat (D i)
  have hP_mem : P ∈ atomSpan D := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  have hP_orth : ∀ A ∈ atomSpan D, frobInner (rankOneMat u - P) A = 0 := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨j, rfl⟩
      rw [frobInner_sub_left, frobInner_rankOneMat, quadForm_rankOneMat, dotProduct_comm (D j) u]
      have hsum_frob : frobInner P (rankOneMat (D j)) =
          ∑ i : Fin k, frobInner (α i • rankOneMat (D i)) (rankOneMat (D j)) := by
        unfold frobInner P
        rw [Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum]
      rw [hsum_frob]
      have hsum : ∑ i : Fin k, frobInner (α i • rankOneMat (D i)) (rankOneMat (D j)) = c j := by
        have hterm : ∀ i : Fin k,
            frobInner (α i • rankOneMat (D i)) (rankOneMat (D j)) =
              (gramSqMat D) j i * α i := fun i => by
          rw [frobInner_smul_left, frobInner_rankOneMat, quadForm_rankOneMat]
          simp only [gramSqMat, Matrix.of_apply]; ring
        simp_rw [hterm]
        have hmul : (gramSqMat D).mulVec α j = c j := by
          dsimp only [α]; rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using hmul
      rw [hsum]; dsimp only [c]; ring
    · simp [frobInner]
    · intro x y _ _ hx hy; rw [frobInner_add_right, hx, hy, add_zero]
    · intro r x _ hx; rw [frobInner_smul_right, hx, mul_zero]
  have hproj_eq : frobProj D (rankOneMat u) = P :=
    frobProj_eq_of_isFrobProjection ⟨hP_mem, hP_orth⟩
  rw [hproj_eq]
  dsimp only [P]
  rw [quadForm_weighted_sum_rankOne]
  have hcz : z = (p : ℝ) • c := by funext i; simp [z, c]
  have hquad_α : ∑ i : Fin k, α i * (u ⬝ᵥ D i) ^ 2 = c ⬝ᵥ (gramSqMat D)⁻¹.mulVec c := by
    simp only [dotProduct, α, c]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hquad_α, hcz, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  field_simp [ne_of_gt hpR]

/-- Exact value of `p⁻¹ zᵀ (modelMInv p k) z` in terms of empirical mean and second moment. -/
lemma modelMInv_quadForm_eq {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (z : Fin k → ℝ) :
    let m1 : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, z i
    let m2 : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, z i ^ 2
    (p : ℝ)⁻¹ * (z ⬝ᵥ (modelMInv p k).mulVec z) =
      ((k : ℝ) / ((p : ℝ) - 1)) * (m2 - ((k : ℝ) / ((p : ℝ) + (k : ℝ) - 1)) * m1 ^ 2) := by
  intro m1 m2
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmv : ∀ i : Fin k, (modelMInv p k).mulVec z i =
      ((p : ℝ) / ((p : ℝ) - 1)) * (z i - (∑ j : Fin k, z j) / ((p : ℝ) + (k : ℝ) - 1)) := fun i => by
    unfold modelMInv allOnesMat
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
      one_mul]
    ring
  have hdot : z ⬝ᵥ (modelMInv p k).mulVec z =
      ((p : ℝ) / ((p : ℝ) - 1)) *
        ((∑ i : Fin k, z i ^ 2) - (∑ i : Fin k, z i) ^ 2 / ((p : ℝ) + (k : ℝ) - 1)) := by
    simp only [dotProduct, hmv]
    have hrearr : ∑ x : Fin k, z x * ((p : ℝ) / ((p : ℝ) - 1) * (z x - (∑ j : Fin k, z j) / ((p : ℝ) + (k : ℝ) - 1))) =
        ((p : ℝ) / ((p : ℝ) - 1)) * ∑ x : Fin k, z x * (z x - (∑ j : Fin k, z j) / ((p : ℝ) + (k : ℝ) - 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hrearr]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, ← Finset.sum_mul, sq]
  rw [hdot]
  have hsum1 : ∑ i : Fin k, z i = (k : ℝ) * m1 := by
    dsimp only [m1]; rw [mul_inv_cancel_left₀ (by linarith)]
  have hsum2 : ∑ i : Fin k, z i ^ 2 = (k : ℝ) * m2 := by
    dsimp only [m2]; rw [mul_inv_cancel_left₀ (by linarith)]
  rw [hsum1, hsum2]
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpk1_ne : (p : ℝ) + (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp_ne, hp1_ne, hpk1_ne]

/-- Operator-norm bound `‖(gramSqMat D)⁻¹ - modelMInv p k‖_op ≤ 8 ‖errE D‖_op` when
    `p ≥ 2`, `k ≥ 1` and `‖errE D‖_op ≤ 1/4`. -/
lemma gramSqMat_inv_sub_modelMInv_opNorm {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    {D : Fin k → Fin p → ℝ} (hE : opNorm (errE D) ≤ 1 / 4) :
    opNorm ((gramSqMat D)⁻¹ - modelMInv p k) ≤ 8 * opNorm (errE D) := by
  have hk0 : 0 < k := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨_, hGinvL, _, hGinv_op⟩ := gramSqMat_inv_bound hp hk hE
  have hdiff : (gramSqMat D)⁻¹ - modelMInv p k = -(gramSqMat D)⁻¹ * errE D * modelMInv p k := by
    have hsplit : gramSqMat D = modelM p k + errE D := by unfold errE; abel
    have h1 : (gramSqMat D)⁻¹ * modelM p k = 1 - (gramSqMat D)⁻¹ * errE D := by
      have h2 := congrArg ((gramSqMat D)⁻¹ * ·) hsplit
      rw [hGinvL, Matrix.mul_add] at h2
      ext a b
      have hab := congrFun (congrFun h2 a) b
      simp only [Matrix.add_apply, Matrix.sub_apply] at hab ⊢
      linarith
    calc (gramSqMat D)⁻¹ - modelMInv p k
        = (gramSqMat D)⁻¹ * (modelM p k * modelMInv p k) - modelMInv p k := by
            rw [modelM_mul_modelMInv hp, Matrix.mul_one]
      _ = ((gramSqMat D)⁻¹ * modelM p k) * modelMInv p k - modelMInv p k := by
            rw [Matrix.mul_assoc]
      _ = (1 - (gramSqMat D)⁻¹ * errE D) * modelMInv p k - modelMInv p k := by rw [h1]
      _ = -(gramSqMat D)⁻¹ * errE D * modelMInv p k := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul]; abel
  have hMinv_op : opNorm (modelMInv p k) ≤ 2 := by
    obtain ⟨v, hv, hveq⟩ := opNorm_isHermitian_attained hk0 (modelMInv_isHermitian p k)
    rw [← hveq]
    have hv1 : euclidNormSq v = 1 := mem_unitSphere_iff.mp hv
    have hquad : v ⬝ᵥ (modelMInv p k).mulVec v =
        ((p : ℝ) / ((p : ℝ) - 1)) * (1 - (∑ i : Fin k, v i) ^ 2 / ((p : ℝ) + (k : ℝ) - 1)) := by
      have h1 := modelMInv_quadForm_eq hp hk v
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hpk_ne : (p : ℝ) + (k : ℝ) - 1 ≠ 0 := by linarith
      have h2 : ∑ i : Fin k, v i ^ 2 = 1 := hv1
      have hmul := congrArg ((p : ℝ) * ·) h1
      rw [← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul] at hmul
      rw [h2] at hmul
      rw [hmul]; field_simp [hp_ne, hk_ne, hpk_ne]
    rw [hquad]
    have hcs : (∑ i : Fin k, v i) ^ 2 ≤ (k : ℝ) := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := v)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have h2 : ∑ i : Fin k, v i ^ 2 = 1 := hv1
      rw [h2, mul_one] at h; exact h
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpk1_pos : (0 : ℝ) < (p : ℝ) + (k : ℝ) - 1 := by linarith
    have hfrac_nn : 0 ≤ (∑ i : Fin k, v i) ^ 2 / ((p : ℝ) + (k : ℝ) - 1) := by positivity
    have hfrac_le1 : (∑ i : Fin k, v i) ^ 2 / ((p : ℝ) + (k : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hpk1_pos]; linarith
    have hp_rat : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hp1_pos]; linarith
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    calc ((p : ℝ) / ((p : ℝ) - 1)) * (1 - (∑ i : Fin k, v i) ^ 2 / ((p : ℝ) + (k : ℝ) - 1))
        ≤ 2 * 1 := mul_le_mul hp_rat (by linarith) (by linarith) (by norm_num)
      _ = 2 := mul_one 2
  have hneg_op : opNorm (-(gramSqMat D)⁻¹ * errE D * modelMInv p k) =
      opNorm ((gramSqMat D)⁻¹ * errE D * modelMInv p k) := by
    rw [Matrix.neg_mul, Matrix.neg_mul]
    unfold opNorm; congr 1; ext r
    constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
    · rw [Matrix.neg_mulVec, euclidNorm_neg]
    · rw [Matrix.neg_mulVec, euclidNorm_neg]
  rw [hdiff, hneg_op]
  have hE_nn : 0 ≤ opNorm (errE D) := opNorm_nonneg _
  calc opNorm ((gramSqMat D)⁻¹ * errE D * modelMInv p k)
      ≤ opNorm ((gramSqMat D)⁻¹ * errE D) * opNorm (modelMInv p k) := opNorm_mul_le _ _
    _ ≤ (opNorm (gramSqMat D)⁻¹ * opNorm (errE D)) * opNorm (modelMInv p k) :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
    _ ≤ (4 * opNorm (errE D)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hGinv_op hE_nn) hMinv_op
          (opNorm_nonneg _) (mul_nonneg (by norm_num) hE_nn)
    _ = 8 * opNorm (errE D) := by ring

/-! ## 2. Global projection asymptotic `p uᵀ Π_W(uuᵀ) u = 2k/p + k/(p+k) + o_Pr(1)` -/

/-- Exact deterministic approximation for `p⁻¹ zᵀ G_D⁻¹ z - (2k/p + k/(p+k))`. -/
private lemma rankOne_proj_det_approx {p k : ℕ} (hp : 64 ≤ p) (hpk : p < k)
    (hk_hi : (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2)
    {D : Fin k → Fin p → ℝ} {u : Fin p → ℝ}
    (hE : opNorm (errE D) ≤ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)))
    (hE14 : 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 4)
    (hm1 : |(k : ℝ)⁻¹ * (∑ i : Fin k, (p : ℝ) * (u ⬝ᵥ D i) ^ 2) - 1| ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)))
    (hm2 : |(k : ℝ)⁻¹ * (∑ i : Fin k, ((p : ℝ) * (u ⬝ᵥ D i) ^ 2) ^ 2) -
        3 * (p : ℝ) / ((p : ℝ) + 2)| ≤ (p : ℝ) ^ (-(1 / 4 : ℝ))) :
    |(p : ℝ) * (u ⬝ᵥ (frobProj D (rankOneMat u)).mulVec u) -
        2 * (k : ℝ) / (p : ℝ) - (k : ℝ) / ((p : ℝ) + (k : ℝ))| ≤
      200 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hp0 : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hk1 : 1 ≤ k := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hpkR : (p : ℝ) < k := by exact_mod_cast hpk
  have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hp14_le18 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hp14_le1 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hp1_le18 : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set z : Fin k → ℝ := fun i => (p : ℝ) * (u ⬝ᵥ D i) ^ 2
  set m1 : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, z i
  set m2 : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, z i ^ 2
  obtain ⟨_, _, hGinvR, _⟩ := gramSqMat_inv_bound hp2 hk1 (hE.trans hE14)
  rw [rankOne_frobProj_quadForm_eq hp0 D u hGinvR]
  -- Split `p⁻¹ zᵀ G⁻¹ z = p⁻¹ zᵀ M⁻¹ z + p⁻¹ zᵀ (G⁻¹ - M⁻¹) z`
  have hsplit : (p : ℝ)⁻¹ * (z ⬝ᵥ (gramSqMat D)⁻¹.mulVec z) =
      (p : ℝ)⁻¹ * (z ⬝ᵥ (modelMInv p k).mulVec z) +
      (p : ℝ)⁻¹ * (z ⬝ᵥ ((gramSqMat D)⁻¹ - modelMInv p k).mulVec z) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, mul_sub]; ring
  rw [hsplit, modelMInv_quadForm_eq hp2 hk1 z]
  -- Bound `|p⁻¹ zᵀ (G⁻¹ - M⁻¹) z|`
  have hm2_le4 : m2 ≤ 4 := by
    have h1 := (abs_le.mp hm2).2
    have h3 : 3 * (p : ℝ) / ((p : ℝ) + 2) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hsum_z2 : euclidNormSq z ≤ 4 * (k : ℝ) := by
    have heq : euclidNormSq z = (k : ℝ) * m2 := by
      dsimp only [m2, euclidNormSq]; rw [mul_inv_cancel_left₀ (by linarith)]
    rw [heq]; nlinarith
  have hrem_op : opNorm ((gramSqMat D)⁻¹ - modelMInv p k) ≤ 16 * (p : ℝ) ^ (-(1 / 8 : ℝ)) :=
    (gramSqMat_inv_sub_modelMInv_opNorm hp2 hk1 (hE.trans hE14)).trans (by linarith)
  have hrem_bd : |(p : ℝ)⁻¹ * (z ⬝ᵥ ((gramSqMat D)⁻¹ - modelMInv p k).mulVec z)| ≤
      64 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [abs_mul, abs_inv, abs_of_pos (by linarith)]
    have hq := abs_quadForm_le_opNorm ((gramSqMat D)⁻¹ - modelMInv p k) z
    calc (p : ℝ)⁻¹ * |z ⬝ᵥ ((gramSqMat D)⁻¹ - modelMInv p k).mulVec z|
        ≤ (p : ℝ)⁻¹ * (opNorm ((gramSqMat D)⁻¹ - modelMInv p k) * euclidNormSq z) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ((16 * (p : ℝ) ^ (-(1 / 8 : ℝ))) * (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrem_op hsum_z2 (euclidNormSq_nonneg z) (by positivity))
            (by positivity)
      _ = 64 * ((k : ℝ) / (p : ℝ)) * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
      _ ≤ 64 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hkp : (k : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkp (by norm_num))
            (Real.rpow_nonneg (by linarith) _)
  -- Bound main term `|k/(p-1) * (m2 - k/(p+k-1) m1²) - (2k/p + k/(p+k))|`
  have htarget_eq : 2 * (k : ℝ) / (p : ℝ) + (k : ℝ) / ((p : ℝ) + (k : ℝ)) =
      ((k : ℝ) / (p : ℝ)) * (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))) := by
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + k)]
    ring
  have hkp_le : (k : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpk1_pos : (0 : ℝ) < (p : ℝ) + (k : ℝ) - 1 := by linarith
  have hkp1_le : (k : ℝ) / ((p : ℝ) - 1) ≤ 2 * Real.log (p : ℝ) ^ 2 := by
    rw [div_le_iff₀ hp1_pos]
    have h1 : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by linarith
    nlinarith [sq_nonneg (Real.log (p : ℝ))]
  have hrat_p : |(k : ℝ) / ((p : ℝ) - 1) - (k : ℝ) / (p : ℝ)| ≤ 2 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have heq : (k : ℝ) / ((p : ℝ) - 1) - (k : ℝ) / (p : ℝ) = ((k : ℝ) / ((p : ℝ) - 1)) * (1 / (p : ℝ)) := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt hp1_pos]; ring
    rw [heq, abs_of_nonneg (by positivity)]
    exact mul_le_mul hkp1_le hp1_le18 (by positivity) (by positivity)
  have hm2_diff : |m2 - 3| ≤ 7 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h3 : |3 * (p : ℝ) / ((p : ℝ) + 2) - 3| ≤ 6 * (1 / (p : ℝ)) := by
      have heq : 3 * (p : ℝ) / ((p : ℝ) + 2) - 3 = -(6 / ((p : ℝ) + 2)) := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity), mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have htri : |m2 - 3| ≤ |m2 - 3 * (p : ℝ) / ((p : ℝ) + 2)| + |3 * (p : ℝ) / ((p : ℝ) + 2) - 3| := by
      simpa [sub_add_sub_cancel] using abs_add_le (m2 - 3 * (p : ℝ) / ((p : ℝ) + 2)) (3 * (p : ℝ) / ((p : ℝ) + 2) - 3)
    linarith only [htri, hm2, hp14_le18, h3, hp1_le18]
  have hm1_sq : |m1 ^ 2 - 1| ≤ 3 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : m1 ^ 2 - 1 = (m1 - 1) * (m1 + 1) := by ring
    rw [h1, abs_mul]
    have hm1_bd : |m1 + 1| ≤ 3 := by
      have := abs_le.mp hm1
      rw [abs_le]; constructor <;> linarith
    calc |m1 - 1| * |m1 + 1| ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) * 3 := mul_le_mul hm1 hm1_bd (abs_nonneg _) (by positivity)
      _ ≤ 3 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by linarith
  have hrat_pk : |(k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) - (k : ℝ) / ((p : ℝ) + (k : ℝ))| ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have heq : (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) - (k : ℝ) / ((p : ℝ) + (k : ℝ)) =
        ((k : ℝ) / ((p : ℝ) + (k : ℝ) - 1)) * (1 / ((p : ℝ) + (k : ℝ))) := by
      field_simp [ne_of_gt hpk1_pos, ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + k)]; ring
    rw [heq, abs_of_nonneg (by positivity)]
    have h1 : (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) ≤ 1 := by rw [div_le_one hpk1_pos]; linarith
    have h2 : 1 / ((p : ℝ) + (k : ℝ)) ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    exact (mul_le_mul h1 (h2.trans hp1_le18) (by positivity) zero_le_one).trans_eq (one_mul _)
  have hinner_diff : |(m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
      (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ)))| ≤ 11 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have heq : (m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) - (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))) =
        (m2 - 3) - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * (m1 ^ 2 - 1) -
        ((k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) - (k : ℝ) / ((p : ℝ) + (k : ℝ))) := by ring
    rw [heq]
    have htri : |(m2 - 3) - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * (m1 ^ 2 - 1) -
        ((k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) - (k : ℝ) / ((p : ℝ) + (k : ℝ)))| ≤
        |m2 - 3| + |(k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * (m1 ^ 2 - 1)| +
        |(k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) - (k : ℝ) / ((p : ℝ) + (k : ℝ))| :=
      (abs_sub ((m2 - 3) - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * (m1 ^ 2 - 1)) _).trans
        (add_le_add (abs_sub (m2 - 3) _) le_rfl)
    rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) hpk1_pos.le)] at htri
    have h1 : (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * |m1 ^ 2 - 1| ≤ 3 * (p : ℝ) ^ (-(1 / 8 : ℝ)) :=
      (mul_le_mul (show (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) ≤ 1 by rw [div_le_one hpk1_pos]; linarith)
        hm1_sq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [htri, hm2_diff, h1, hrat_pk]
  have hmain_diff : |((k : ℝ) / ((p : ℝ) - 1)) * (m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
      (2 * (k : ℝ) / (p : ℝ) + (k : ℝ) / ((p : ℝ) + (k : ℝ)))| ≤
      28 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [htarget_eq]
    have heq : ((k : ℝ) / ((p : ℝ) - 1)) * (m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
        ((k : ℝ) / (p : ℝ)) * (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))) =
        ((k : ℝ) / ((p : ℝ) - 1)) * ((m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
          (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ)))) +
        ((k : ℝ) / ((p : ℝ) - 1) - (k : ℝ) / (p : ℝ)) * (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))) := by ring
    rw [heq]
    have htri := abs_add_le
      (((k : ℝ) / ((p : ℝ) - 1)) * ((m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
          (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ)))))
      (((k : ℝ) / ((p : ℝ) - 1) - (k : ℝ) / (p : ℝ)) * (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))))
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (by positivity) hp1_pos.le)] at htri
    have h3k : |3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))| ≤ 3 := by
      have h1 : 0 ≤ (k : ℝ) / ((p : ℝ) + (k : ℝ)) := by positivity
      have h2 : (k : ℝ) / ((p : ℝ) + (k : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [abs_le]; constructor <;> linarith
    have ha : ((k : ℝ) / ((p : ℝ) - 1)) *
        |(m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) - (3 - (k : ℝ) / ((p : ℝ) + (k : ℝ)))| ≤
        22 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
      calc _ ≤ (2 * Real.log (p : ℝ) ^ 2) * (11 * (p : ℝ) ^ (-(1 / 8 : ℝ))) :=
            mul_le_mul hkp1_le hinner_diff (abs_nonneg _) (by positivity)
        _ = 22 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
    have hb : |(k : ℝ) / ((p : ℝ) - 1) - (k : ℝ) / (p : ℝ)| * |3 - (k : ℝ) / ((p : ℝ) + (k : ℝ))| ≤
        6 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
      calc _ ≤ (2 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ))) * 3 :=
            mul_le_mul hrat_p h3k (abs_nonneg _) (by positivity)
        _ = 6 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
    linarith only [htri, ha, hb]
  have hsub_tot : ((k : ℝ) / ((p : ℝ) - 1)) * (m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) +
      (p : ℝ)⁻¹ * (z ⬝ᵥ ((gramSqMat D)⁻¹ - modelMInv p k).mulVec z) -
      2 * (k : ℝ) / (p : ℝ) - (k : ℝ) / ((p : ℝ) + (k : ℝ)) =
      (((k : ℝ) / ((p : ℝ) - 1)) * (m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
        (2 * (k : ℝ) / (p : ℝ) + (k : ℝ) / ((p : ℝ) + (k : ℝ)))) +
      (p : ℝ)⁻¹ * (z ⬝ᵥ ((gramSqMat D)⁻¹ - modelMInv p k).mulVec z) := by ring
  rw [hsub_tot]
  have htri := abs_add_le
    (((k : ℝ) / ((p : ℝ) - 1)) * (m2 - (k : ℝ) / ((p : ℝ) + (k : ℝ) - 1) * m1 ^ 2) -
      (2 * (k : ℝ) / (p : ℝ) + (k : ℝ) / ((p : ℝ) + (k : ℝ))))
    ((p : ℝ)⁻¹ * (z ⬝ᵥ ((gramSqMat D)⁻¹ - modelMInv p k).mulVec z))
  have hnn : 0 ≤ Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  linarith only [htri, hmain_diff, hrem_bd, hnn]

/-- **C12 (projection half):** For `p < k ≤ c₂ p (log p)²`,
    `p uᵀ Π_W(u uᵀ) u - 2k/p - k/(p+k) → 0` in probability under `jointRankOneMeasure`. -/
theorem dual_rankOne_proj_estimate (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .rankOne p) :
    TendstoZeroInProb (fun p => jointRankOneMeasure p (kseq p)) (fun p x =>
      (p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) -
        2 * (kseq p : ℝ) / (p : ℝ) - (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ))) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η₀ hη₀
  let η : ℝ := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  -- Asymptotic inequalities
  have hlog_pow : ∀ (C a : ℝ) (r : ℕ), 0 ≤ C → 0 < a → ∀ᶠ p : ℕ in atTop,
      C * Real.log (p : ℝ) ^ r ≤ (p : ℝ) ^ a := by
    intro C a r hC ha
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
  have hev : ∀ᶠ p : ℕ in atTop,
      64 ≤ p ∧ kseq p ∈ recoveryRange .rankOne p ∧
      132 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (5 / 8 : ℝ) ∧
      2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 4 ∧
      200 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < ε ∧
      ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ) +
        3 / (p : ℝ) ^ (1 / 2 : ℝ) + 105 / (p : ℝ) ^ (1 / 2 : ℝ) ≤ η := by
    have hE_small : ∀ᶠ p : ℕ in atTop, 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 4 := by
      filter_upwards [hlog_pow 8 (1 / 8) 0 (by norm_num) (by norm_num), Filter.eventually_ge_atTop 4] with p hp h4
      have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
      simp only [pow_zero, mul_one] at hp
      rw [Real.rpow_neg (by linarith), mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    have h200 : ∀ᶠ p : ℕ in atTop, 200 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < ε := by
      filter_upwards [hlog_pow (400 / ε) (1 / 8) 2 (by positivity) (by norm_num), Filter.eventually_ge_atTop 4] with p hp h4
      have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
      rw [Real.rpow_neg (by linarith), mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have h1 := mul_le_mul_of_nonneg_left hp hε.le
      have h2 : ε * (400 / ε * Real.log (p : ℝ) ^ 2) = 400 * Real.log (p : ℝ) ^ 2 := by field_simp [ne_of_gt hε]
      have hpos : 0 < ε * (p : ℝ) ^ (1 / 8 : ℝ) := by positivity
      linarith
    have hη_ev : ∀ᶠ p : ℕ in atTop,
        ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ) +
          3 / (p : ℝ) ^ (1 / 2 : ℝ) + 105 / (p : ℝ) ^ (1 / 2 : ℝ) ≤ η := by
      filter_upwards [hlog_pow (3000000 / η) (1 / 2) 6 (by positivity) (by norm_num),
        Filter.eventually_ge_atTop 20] with p hp h20
      have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
      have hlog_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
      have hlog6 : (1 : ℝ) ≤ Real.log (p : ℝ) ^ 6 := one_le_pow₀ hlog_gt1.le
      have hsp_eq : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      rw [hsp_eq, ← one_div]
      have hsum : 1 / (p : ℝ) ^ (1 / 2 : ℝ) + 2000000 * Real.log (p : ℝ) ^ 6 / (p : ℝ) ^ (1 / 2 : ℝ) +
          3 / (p : ℝ) ^ (1 / 2 : ℝ) + 105 / (p : ℝ) ^ (1 / 2 : ℝ) =
          (109 + 2000000 * Real.log (p : ℝ) ^ 6) / (p : ℝ) ^ (1 / 2 : ℝ) := by ring
      rw [hsum, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have h1 := mul_le_mul_of_nonneg_left hp hη.le
      have h2 : η * (3000000 / η * Real.log (p : ℝ) ^ 6) = 3000000 * Real.log (p : ℝ) ^ 6 := by field_simp [ne_of_gt hη]
      linarith
    filter_upwards [Filter.eventually_ge_atTop 64, hk,
      hlog_pow 132 (5 / 8) 2 (by norm_num) (by norm_num), hE_small, h200, hη_ev] with
      p h64 hk_m hbig hE14 h200 hηb
    exact ⟨h64, hk_m, hbig, hE14, h200, hηb⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P0, hP0⟩ := hev
  refine ⟨P0, fun p hp => ?_⟩
  obtain ⟨h64, ⟨hpk, hk_hi⟩, hbig, hE14, h200, hηb⟩ := hP0 p hp
  have hp0 : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hk1 : 1 ≤ kseq p := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast h64
  have hpkR : (p : ℝ) < (kseq p : ℝ) := by exact_mod_cast hpk
  have hk_hi' : (kseq p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    have h1 : (kseq p : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
      simpa [ObjectiveLaw.a] using hk_hi
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (sq_nonneg (Real.log (p : ℝ)))]
  -- Bound the bad event via a measurable orthogonally invariant superset `BadInv`
  let BadInv : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE x.1) ∨
      (p : ℝ) ^ (-(1 / 4 : ℝ)) < |(kseq p : ℝ)⁻¹ * (∑ i : Fin (kseq p), (p : ℝ) * (x.2 ⬝ᵥ x.1 i) ^ 2) - 1| ∨
      (p : ℝ) ^ (-(1 / 4 : ℝ)) < |(kseq p : ℝ)⁻¹ * (∑ i : Fin (kseq p), ((p : ℝ) * (x.2 ⬝ᵥ x.1 i) ^ 2) ^ 2) -
        3 * (p : ℝ) / ((p : ℝ) + 2)|}
  have hBadInv_meas : MeasurableSet BadInv := by
    have hE_cont : Continuous (fun x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) => errE x.1) := by
      refine continuous_matrix fun a b => ?_
      simp only [errE, gramSqMat, Matrix.sub_apply, Matrix.of_apply]
      have hdot : Continuous (fun x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) => x.1 a ⬝ᵥ x.1 b) :=
        ((continuous_apply a).comp continuous_fst).dotProduct ((continuous_apply b).comp continuous_fst)
      exact (hdot.pow 2).sub continuous_const
    have h1 : MeasurableSet {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) |
        2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE x.1)} :=
      measurableSet_lt measurable_const ((opNorm_continuous (kseq p)).comp hE_cont).measurable
    have hz_cont : ∀ i : Fin (kseq p), Continuous (fun x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) =>
        (p : ℝ) * (x.2 ⬝ᵥ x.1 i) ^ 2) := fun i =>
      continuous_const.mul ((continuous_snd.dotProduct ((continuous_apply i).comp continuous_fst)).pow 2)
    have h2 : MeasurableSet {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) |
        (p : ℝ) ^ (-(1 / 4 : ℝ)) < |(kseq p : ℝ)⁻¹ * (∑ i : Fin (kseq p), (p : ℝ) * (x.2 ⬝ᵥ x.1 i) ^ 2) - 1|} :=
      measurableSet_lt measurable_const
        (((continuous_const.mul (continuous_finsetSum _ fun i _ => hz_cont i)).sub continuous_const).abs).measurable
    have h3 : MeasurableSet {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) |
        (p : ℝ) ^ (-(1 / 4 : ℝ)) < |(kseq p : ℝ)⁻¹ * (∑ i : Fin (kseq p), ((p : ℝ) * (x.2 ⬝ᵥ x.1 i) ^ 2) ^ 2) -
          3 * (p : ℝ) / ((p : ℝ) + 2)|} :=
      measurableSet_lt measurable_const
        (((continuous_const.mul (continuous_finsetSum _ fun i _ => (hz_cont i).pow 2)).sub continuous_const).abs).measurable
    exact h1.union (h2.union h3)
  have hBadInv_rot : ∀ (O : Matrix (Fin p) (Fin p) ℝ), Oᵀ * O = 1 →
      ∀ (D : Fin (kseq p) → Fin p → ℝ) (u : Fin p → ℝ),
        ((fun i => O.mulVec (D i)), O.mulVec u) ∈ BadInv ↔ (D, u) ∈ BadInv := by
    intro O hO D u
    have hdot_eq : ∀ a b : Fin p → ℝ, O.mulVec a ⬝ᵥ O.mulVec b = a ⬝ᵥ b := fun a b => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
    have hE_eq : errE (fun i => O.mulVec (D i)) = errE D := by
      ext a b; simp [errE, gramSqMat, hdot_eq]
    simp only [BadInv, Set.mem_ofPred_eq, hE_eq, hdot_eq]
  have hsub : {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) |
      ε ≤ |(p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) -
        2 * (kseq p : ℝ) / (p : ℝ) - (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ))|} ⊆ BadInv := by
    intro x hx
    by_contra hnot
    simp only [BadInv, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    obtain ⟨hE, hm1, hm2⟩ := hnot
    have hlt := (rankOne_proj_det_approx h64 hpk hk_hi' hE hE14 hm1 hm2).trans_lt h200
    exact not_lt_of_ge hx hlt
  have hmeas_le : jointRankOneMeasure p (kseq p) BadInv ≤ ENNReal.ofReal η := by
    rw [jointRankOneMeasure_rot_invariant hp0 hBadInv_meas hBadInv_rot]
    let e0 : Fin p → ℝ := Pi.single ⟨0, hp0⟩ 1
    have he0 : e0 ∈ unitSphere p := piSingle_one_mem_unitSphere ⟨0, hp0⟩
    let S1 : Set (Fin (kseq p) → Fin p → ℝ) := {D | 2 * (p : ℝ) ^ (-(1 / 8 : ℝ)) < opNorm (errE D)}
    let S2 : Set (Fin (kseq p) → Fin p → ℝ) :=
      {D | (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ |(kseq p : ℝ)⁻¹ * (∑ i : Fin (kseq p), (p : ℝ) * (e0 ⬝ᵥ D i) ^ 2) - 1|}
    let S3 : Set (Fin (kseq p) → Fin p → ℝ) :=
      {D | (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ |(kseq p : ℝ)⁻¹ * (∑ i : Fin (kseq p), ((p : ℝ) * (e0 ⬝ᵥ D i) ^ 2) ^ 2) -
        3 * (p : ℝ) / ((p : ℝ) + 2)|}
    have hslice_sub : {D : Fin (kseq p) → Fin p → ℝ | (D, e0) ∈ BadInv} ⊆ S1 ∪ S2 ∪ S3 := by
      rintro D (h1 | h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2.le)
      · exact Or.inr h3.le
    -- S1 via `gramSq_errE_opNorm_tail` with `Q = 1`, `F = Set.univ`
    have hS1 : atomsMeasure p (kseq p) S1 ≤
        ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) := by
      have hcond_univ : condAtomsMeasure p (kseq p) Set.univ = atomsMeasure p (kseq p) := by
        unfold condAtomsMeasure condSphereMeasure ProbabilityTheory.cond atomsMeasure
        simp [measure_univ]
      have hQ1 : (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * 1 = 1 := by simp
      have htail := gramSq_errE_opNorm_tail h64 (by linarith : (p : ℝ) / 2 ≤ (p : ℝ)) le_rfl (by omega)
        hk_hi' hbig hQ1 MeasurableSet.univ (by simp [measure_univ])
      rw [hcond_univ] at htail
      refine (measure_mono_ae ?_).trans htail
      filter_upwards [atomsMeasure_ae_mem_unitSphere (k := kseq p) hp0] with D hD hD1
      have hproj_eq : (fun b : Fin (kseq p) => projUnit (1 : Matrix (Fin p) (Fin p) ℝ) (D b)) = D := by
        funext b; unfold projUnit
        rw [Matrix.transpose_one, Matrix.one_mulVec]
        have hne : D b ≠ 0 := by
          intro h0; have h1 := mem_unitSphere_iff.mp (hD b); rw [h0] at h1; simp [euclidNormSq] at h1
        rw [unitNormalize_of_ne_zero hne, hD b, inv_one, one_smul]
      simpa [S1, hproj_eq] using hD1
    -- Exact moments of `z(d) = p (e₀ · d)²` under `sphereMeasure p`
    let zf : (Fin p → ℝ) → ℝ := fun d => (p : ℝ) * (e0 ⬝ᵥ d) ^ 2
    have hzf_cont : Continuous zf := continuous_const.mul ((continuous_const.dotProduct continuous_id).pow 2)
    have hzf_m : Measurable zf := hzf_cont.measurable
    have hdot_e0 : ∀ d : Fin p → ℝ, e0 ⬝ᵥ d = d ⟨0, hp0⟩ := fun d => by
      dsimp only [e0]; rw [dotProduct_comm, dotProduct_single, mul_one]
    have hzf_mean : (∫ d, zf d ∂(sphereMeasure p)) = 1 := by
      have hm1 := spherical_moment_eq hp0 he0 1
      simp only [pow_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, zero_add, add_zero] at hm1
      rw [show zf = fun d => (p : ℝ) * (e0 ⬝ᵥ d) ^ 2 from rfl, hm1,
        mul_one_div_cancel (by linarith)]
    have hzf2_mean : (∫ d, zf d ^ 2 ∂(sphereMeasure p)) = 3 * (p : ℝ) / ((p : ℝ) + 2) := by
      have hm2 := spherical_moment_eq hp0 he0 2
      simp only [Finset.prod_range_succ, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, zero_add, add_zero] at hm2
      rw [show (fun d => zf d ^ 2) = fun d => ((p : ℝ) * (e0 ⬝ᵥ d) ^ 2) ^ 2 from rfl, hm2]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < (p : ℝ) + 2)]
      ring
    have hzf2_int : Integrable (fun d => zf d ^ 2) (sphereMeasure p) :=
      (integrable_const ((p : ℝ) ^ 2)).mono' (hzf_cont.pow 2).aestronglyMeasurable (by
        filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hcs := abs_dotProduct_le_euclidNorm_mul e0 d
        rw [he0, hd, mul_one] at hcs
        have hsq : (e0 ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (e0 ⬝ᵥ d)]
        dsimp only [zf]; rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (sq_nonneg _) hsq) (sq_nonneg _)).trans_eq (mul_one _))
    have hzf4_int_le : Integrable (fun d => (zf d ^ 2) ^ 2) (sphereMeasure p) ∧
        (∫ d, (zf d ^ 2) ^ 2 ∂(sphereMeasure p)) ≤ 105 := by
      have hQ1 : (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * 1 = 1 := by simp
      obtain ⟨⟨h8_int, h8_le⟩, _⟩ := projUnit_moments (p := p) (q := p) (by omega) le_rfl hQ1 he0
      have hae : (fun d => (zf d ^ 2) ^ 2) =ᵐ[sphereMeasure p]
          fun d => (p : ℝ) ^ 4 * ((e0 ⬝ᵥ projUnit (1 : Matrix (Fin p) (Fin p) ℝ) d) ^ 2) ^ 4 := by
        filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
        have hne : d ≠ 0 := by intro h0; have h1 := mem_unitSphere_iff.mp hd; rw [h0] at h1; simp [euclidNormSq] at h1
        have hpr : projUnit (1 : Matrix (Fin p) (Fin p) ℝ) d = d := by
          unfold projUnit; rw [Matrix.transpose_one, Matrix.one_mulVec, unitNormalize_of_ne_zero hne, hd, inv_one, one_smul]
        rw [hpr]; dsimp only [zf]; ring
      refine ⟨(h8_int.const_mul ((p : ℝ) ^ 4)).congr hae.symm, ?_⟩
      rw [integral_congr_ae hae, integral_const_mul]
      calc (p : ℝ) ^ 4 * ∫ d, ((e0 ⬝ᵥ projUnit 1 d) ^ 2) ^ 4 ∂(sphereMeasure p)
          ≤ (p : ℝ) ^ 4 * (105 / (p : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h8_le (by positivity)
        _ = 105 := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < p)]
    -- S2 & S3 via `pi_mean_chebyshev`
    have hS2 : atomsMeasure p (kseq p) S2 ≤ ENNReal.ofReal (3 / (p : ℝ) ^ (1 / 2 : ℝ)) := by
      have hch := pi_mean_chebyshev (ν := sphereMeasure p) hk1 hzf_m hzf2_int
        (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) (-(1 / 4 : ℝ)))
      rw [hzf_mean] at hch
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hzf2_mean]
      have hnum : 3 * (p : ℝ) / ((p : ℝ) + 2) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hden : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (kseq p : ℝ) * ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have h1 : (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := by
          calc (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ ((1 : ℝ) + -(1 / 4 : ℝ) * (2 : ℕ)) := by norm_num
            _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := Real.rpow_add (by linarith) _ _
            _ = (p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := by rw [Real.rpow_one]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hpkR.le (Real.rpow_nonneg (by linarith) _)
      exact div_le_div₀ (by norm_num) hnum (Real.rpow_pos_of_pos (by linarith) _) hden
    have hS3 : atomsMeasure p (kseq p) S3 ≤ ENNReal.ofReal (105 / (p : ℝ) ^ (1 / 2 : ℝ)) := by
      have hch := pi_mean_chebyshev (ν := sphereMeasure p) hk1 (hzf_m.pow_const 2) hzf4_int_le.1
        (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) (-(1 / 4 : ℝ)))
      rw [hzf2_mean] at hch
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      have hden : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (kseq p : ℝ) * ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have h1 : (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := by
          calc (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ ((1 : ℝ) + -(1 / 4 : ℝ) * (2 : ℕ)) := by norm_num
            _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := Real.rpow_add (by linarith) _ _
            _ = (p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) := by rw [Real.rpow_one]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hpkR.le (Real.rpow_nonneg (by linarith) _)
      exact div_le_div₀ (by norm_num) hzf4_int_le.2 (Real.rpow_pos_of_pos (by linarith) _) hden
    calc atomsMeasure p (kseq p) {D | (D, e0) ∈ BadInv}
        ≤ atomsMeasure p (kseq p) (S1 ∪ S2 ∪ S3) := measure_mono hslice_sub
      _ ≤ atomsMeasure p (kseq p) S1 + atomsMeasure p (kseq p) S2 + atomsMeasure p (kseq p) S3 :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ)) +
          ENNReal.ofReal (3 / (p : ℝ) ^ (1 / 2 : ℝ)) + ENNReal.ofReal (105 / (p : ℝ) ^ (1 / 2 : ℝ)) :=
          add_le_add (add_le_add hS1 hS2) hS3
      _ = ENNReal.ofReal (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ + 2000000 * Real.log (p : ℝ) ^ 6 / Real.sqrt (p : ℝ) +
            3 / (p : ℝ) ^ (1 / 2 : ℝ) + 105 / (p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hηb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle : (jointRankOneMeasure p (kseq p) {x |
      ε ≤ |(p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) -
        2 * (kseq p : ℝ) / (p : ℝ) - (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ))|}).toReal ≤ η :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hmeas_le)).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  exact hle.trans_lt (half_lt_self hη₀)

/-! ## 3. C14 (`dual_rankOne_projection_fails`) -/

/-- **C14** (Dual statements, `a = 2`). For fixed `ε > 0` and `k ≥ (1 + ε) p log p` within
    `p < k ≤ c_2 p (log p)²`, the minimum Frobenius norm score match `Π_W(uuᵀ)` has largest
    eigenvalue strictly above `s_max` with probability tending to one. -/
theorem dual_rankOne_projection_fails (ε : ℝ) (hε : 0 < ε) (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p : ℕ in atTop, (1 + ε) * (p : ℝ) * Real.log (p : ℝ) ≤ (kseq p : ℝ) ∧
      kseq p ∈ recoveryRange .rankOne p) :
    Tendsto (fun p => (jointRankOneMeasure p (kseq p)
      {x | sMax x.1 (rankOneMat x.2) < lambdaMax (frobProj x.1 (rankOneMat x.2))}).toReal)
      atTop (𝓝 1) := by
  have hk_range : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .rankOne p :=
    hk.mono fun _ h => h.2
  have hproj := dual_rankOne_proj_estimate kseq hk_range 1 one_pos
  have hsmax := jointRankOneMeasure_sMax_upper_sharp (half_pos hε) kseq hk_range
  -- Eventually `(2 + ε/2) * (log p + 2 log (log p)) < 2 (1 + ε) log p - 1`
  have hgap : ∀ᶠ p : ℕ in atTop,
      20 ≤ p ∧
      (2 + ε / 2) * (Real.log (p : ℝ) + 2 * Real.log (Real.log (p : ℝ))) <
        2 * (1 + ε) * Real.log (p : ℝ) - 1 := by
    have hlog_o := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Asymptotics.isLittleO_iff] at hlog_o
    have hlog_tend : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ p : ℕ in atTop, Real.log (Real.log (p : ℝ)) ≤ (ε / (4 * (2 + ε / 2))) * Real.log (p : ℝ) := by
      have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (ε / (4 * (2 + ε / 2))) * x := by
        filter_upwards [hlog_o (show 0 < ε / (4 * (2 + ε / 2)) by positivity),
          Filter.eventually_ge_atTop (4 : ℝ)] with x hx h4
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        have hx_le : x ^ (1 / 2 : ℝ) ≤ x := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : Real.sqrt x ^ 2 ≤ x ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
          exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
        exact hx.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))
      exact hlog_tend.eventually hsmall
    have h2 : ∀ᶠ p : ℕ in atTop, 4 / ε < Real.log (p : ℝ) :=
      hlog_tend.eventually (Filter.eventually_gt_atTop (4 / ε))
    filter_upwards [Filter.eventually_ge_atTop 20, h1, h2] with p h20 hll hbig
    refine ⟨h20, ?_⟩
    have hmul : (2 + ε / 2) * (2 * Real.log (Real.log (p : ℝ))) ≤ (ε / 2) * Real.log (p : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_left hll (show 0 ≤ 2 * (2 + ε / 2) by positivity)
      have hsimp : 2 * (2 + ε / 2) * (ε / (4 * (2 + ε / 2)) * Real.log (p : ℝ)) = (ε / 2) * Real.log (p : ℝ) := by
        field_simp [ne_of_gt (show 0 < 2 + ε / 2 by positivity)]; ring
      linarith
    have hεL : 4 < ε * Real.log (p : ℝ) := (div_lt_iff₀ hε).mp hbig |> fun h => by linarith
    linarith
  rw [Metric.tendsto_atTop]
  intro γ hγ
  rw [Metric.tendsto_atTop] at hproj hsmax
  obtain ⟨P1, hP1⟩ := hproj (γ / 3) (by positivity)
  obtain ⟨P2, hP2⟩ := hsmax (γ / 3) (by positivity)
  have hev : ∀ᶠ p : ℕ in atTop, P1 ≤ p ∧ P2 ≤ p ∧
      ((1 + ε) * (p : ℝ) * Real.log (p : ℝ) ≤ (kseq p : ℝ) ∧ kseq p ∈ recoveryRange .rankOne p) ∧
      20 ≤ p ∧
      (2 + ε / 2) * (Real.log (p : ℝ) + 2 * Real.log (Real.log (p : ℝ))) <
        2 * (1 + ε) * Real.log (p : ℝ) - 1 := by
    filter_upwards [Filter.eventually_ge_atTop P1, Filter.eventually_ge_atTop P2, hk, hgap] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1, h4.2⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P0, hP0⟩ := hev
  refine ⟨P0, fun p hp => ?_⟩
  obtain ⟨hp1, hp2, ⟨hk_lo, hpk, hk_hi⟩, h20, hgap_p⟩ := hP0 p hp
  have hp0 : 0 < p := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hk_hi' : (kseq p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    have h1 : (kseq p : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
      simpa [ObjectiveLaw.a] using hk_hi
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (sq_nonneg (Real.log (p : ℝ)))]
  have hlogk_le : Real.log (kseq p : ℝ) ≤ Real.log (p : ℝ) + 2 * Real.log (Real.log (p : ℝ)) := by
    have h1 : Real.log (kseq p : ℝ) ≤ Real.log ((p : ℝ) * Real.log (p : ℝ) ^ 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < kseq p)) hk_hi'
    rw [Real.log_mul (by linarith) (ne_of_gt (sq_pos_of_pos hlogp_pos)), Real.log_pow] at h1
    simpa using h1
  let Egood : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | sMax x.1 (rankOneMat x.2) < lambdaMax (frobProj x.1 (rankOneMat x.2))}
  let B1 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | 1 ≤ |(p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) -
      2 * (kseq p : ℝ) / (p : ℝ) - (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ))|}
  let B2 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) :=
    {x | (2 + ε / 2) * Real.log (kseq p : ℝ) < (p : ℝ) * sMax x.1 (rankOneMat x.2)}
  let B3 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ)) := {x | x.2 ∉ unitSphere p}
  have hsub : Egoodᶜ ⊆ B1 ∪ B2 ∪ B3 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, B1, B2, B3, Set.mem_ofPred_eq, not_or, not_le, not_lt, not_not] at hnot
    obtain ⟨⟨hb1, hb2⟩, hu⟩ := hnot
    have hproj_lo : 2 * (1 + ε) * Real.log (p : ℝ) - 1 <
        (p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) := by
      have h1 := (abs_lt.mp hb1).1
      have h2k : 2 * (1 + ε) * Real.log (p : ℝ) ≤ 2 * (kseq p : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hnn : 0 ≤ (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ)) := by positivity
      linarith
    have hsmax_hi : (p : ℝ) * sMax x.1 (rankOneMat x.2) ≤
        (2 + ε / 2) * (Real.log (p : ℝ) + 2 * Real.log (Real.log (p : ℝ))) :=
      hb2.trans (mul_le_mul_of_nonneg_left hlogk_le (by positivity))
    have hray : x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2 ≤
        lambdaMax (frobProj x.1 (rankOneMat x.2)) := quadForm_le_lambdaMax _ hu
    have hlt_p : (p : ℝ) * sMax x.1 (rankOneMat x.2) < (p : ℝ) * lambdaMax (frobProj x.1 (rankOneMat x.2)) :=
      lt_of_le_of_lt hsmax_hi (lt_of_lt_of_le (hgap_p.trans hproj_lo)
        (mul_le_mul_of_nonneg_left hray (by linarith)))
    exact hx (lt_of_mul_lt_mul_left hlt_p (by linarith))
  have hB1_lt : (jointRankOneMeasure p (kseq p) B1).toReal < γ / 3 := by
    have h := hP1 p hp1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  have hB2_lt : (jointRankOneMeasure p (kseq p) B2).toReal < γ / 3 := by
    have h := hP2 p hp2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  have hB3_zero : jointRankOneMeasure p (kseq p) B3 = 0 := by
    have hrew : B3 = Set.univ ×ˢ (unitSphere p)ᶜ := by ext ⟨D, u⟩; simp [B3]
    rw [hrew, jointRankOneMeasure, Measure.prod_prod, measure_univ, one_mul]
    exact ae_iff.mp (sphereMeasure_ae_mem_unitSphere hp0)
  have hcomp_le : (jointRankOneMeasure p (kseq p) Egoodᶜ).toReal ≤
      (jointRankOneMeasure p (kseq p) B1).toReal + (jointRankOneMeasure p (kseq p) B2).toReal := by
    have hm : jointRankOneMeasure p (kseq p) Egoodᶜ ≤
        jointRankOneMeasure p (kseq p) B1 + jointRankOneMeasure p (kseq p) B2 := by
      calc jointRankOneMeasure p (kseq p) Egoodᶜ
          ≤ jointRankOneMeasure p (kseq p) (B1 ∪ B2 ∪ B3) := measure_mono hsub
        _ ≤ jointRankOneMeasure p (kseq p) B1 + jointRankOneMeasure p (kseq p) B2 +
              jointRankOneMeasure p (kseq p) B3 :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ = jointRankOneMeasure p (kseq p) B1 + jointRankOneMeasure p (kseq p) B2 := by
            rw [hB3_zero, add_zero]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hm
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have h1 : (1 : ENNReal) ≤ jointRankOneMeasure p (kseq p) Egood + jointRankOneMeasure p (kseq p) Egoodᶜ := by
    rw [← measure_univ (μ := jointRankOneMeasure p (kseq p))]
    exact (measure_mono (by intro x _; exact em (x ∈ Egood))).trans (measure_union_le _ _)
  have h1r : (1 : ℝ) ≤ (jointRankOneMeasure p (kseq p) Egood).toReal +
      (jointRankOneMeasure p (kseq p) Egoodᶜ).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have hle1 : (jointRankOneMeasure p (kseq p) Egood).toReal ≤ 1 := by
    calc (jointRankOneMeasure p (kseq p) Egood).toReal
        ≤ (jointRankOneMeasure p (kseq p) Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp [measure_univ]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OverICARecoveryThreshold
