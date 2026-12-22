/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.BulkBridge

/-!
# Lemma 3.3 Core: Gram-squared algebra, 1D Bernstein, and Parts (2)–(4)

Provides:
1. Deterministic matrix algebra for `gramSqMat y`, `modelM q n`, `modelMInv q n`, and `errE y`,
   plus `opNorm_mul_le`, `opNorm_pow_four_le_trace`, and `gramSqMat_inv_bound`.
2. General 1D bounded Bernstein inequality `pi_bounded_bernstein` on `Measure.pi` via `e^u ≤ 1+u+u²`.
3. Coordinate-splitting `piDropCoordEquiv` for conditioning on a single atom `D i`.
4. Lemma 3.3 Parts (2), (3), and (4) under `condAtomsMeasure p n F`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Deterministic Gram-squared matrix algebra -/

/-- Entrywise squared Gram matrix `(G_y)_{ij} = (y_i · y_j)²`. -/
def gramSqMat {q n : ℕ} (y : Fin n → Fin q → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (y i ⬝ᵥ y j) ^ 2

/-- All-ones `n × n` matrix `1 1ᵀ`. -/
def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

/-- Idealized Gram-squared baseline `M = (1 - 1/q) I_n + (1/q) 1 1ᵀ`. -/
noncomputable def modelM (q n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - 1 / (q : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / (q : ℝ)) • allOnesMat n

/-- Explicit inverse `M⁻¹ = (q/(q-1)) (I_n - (1/(q + n - 1)) 1 1ᵀ)`. -/
noncomputable def modelMInv (q n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((q : ℝ) / ((q : ℝ) - 1)) •
    ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / ((q : ℝ) + (n : ℝ) - 1)) • allOnesMat n)

/-- Off-diagonal Gram-squared fluctuation `E = G_y - M`. -/
noncomputable def errE {q n : ℕ} (y : Fin n → Fin q → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gramSqMat y - modelM q n

lemma gramSqMat_isHermitian {q n : ℕ} (y : Fin n → Fin q → ℝ) :
    (gramSqMat y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gramSqMat, Matrix.of_apply, star_trivial,
    dotProduct_comm]

lemma modelM_isHermitian (q n : ℕ) : (modelM q n).IsHermitian := by
  ext i j
  simp [modelM, allOnesMat, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

lemma modelMInv_isHermitian (q n : ℕ) : (modelMInv q n).IsHermitian := by
  ext i j
  simp [modelMInv, allOnesMat, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

lemma errE_isHermitian {q n : ℕ} (y : Fin n → Fin q → ℝ) :
    (errE y).IsHermitian :=
  (gramSqMat_isHermitian y).sub (modelM_isHermitian q n)

lemma errE_apply_diag {q n : ℕ} {y : Fin n → Fin q → ℝ} (hy : ∀ i, y i ∈ unitSphere q)
    (i : Fin n) : errE y i i = 0 := by
  simp only [errE, gramSqMat, modelM, allOnesMat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp (hy i)]
  ring

lemma errE_apply_offdiag {q n : ℕ} (y : Fin n → Fin q → ℝ) {i j : Fin n} (hij : i ≠ j) :
    errE y i j = (y i ⬝ᵥ y j) ^ 2 - 1 / (q : ℝ) := by
  simp only [errE, gramSqMat, modelM, allOnesMat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
    zero_add, mul_one]

lemma allOnesMat_mul_allOnesMat (n : ℕ) :
    allOnesMat n * allOnesMat n = (n : ℝ) • allOnesMat n := by
  ext i j
  simp [allOnesMat, Matrix.mul_apply]

lemma modelM_mul_modelMInv {q n : ℕ} (hq : 2 ≤ q) :
    modelM q n * modelMInv q n = 1 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqn : (q : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold modelM modelMInv
  rw [Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, allOnesMat_mul_allOnesMat]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    allOnesMat, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> field_simp [hq0, hq1, hqn] <;> ring

lemma modelMInv_mul_modelM {q n : ℕ} (hq : 2 ≤ q) :
    modelMInv q n * modelM q n = 1 := by
  have h := congrArg Matrix.transpose (modelM_mul_modelMInv (n := n) hq)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h
  have hM : (modelM q n)ᵀ = modelM q n := by simpa [Matrix.IsHermitian] using modelM_isHermitian q n
  have hMi : (modelMInv q n)ᵀ = modelMInv q n := by
    simpa [Matrix.IsHermitian] using modelMInv_isHermitian q n
  rwa [hM, hMi] at h

lemma modelMInv_mulVec_centered {q n : ℕ} {ξ : Fin n → ℝ} (hξ : ∑ i : Fin n, ξ i = 0) :
    (modelMInv q n).mulVec ξ = ((q : ℝ) / ((q : ℝ) - 1)) • ξ := by
  ext i
  simp only [modelMInv, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hall : (allOnesMat n).mulVec ξ i = 0 := by
    simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, hξ]
  rw [hall, mul_zero, sub_zero]

lemma modelMInv_row_abs_sum_le {q n : ℕ} (hq : 2 ≤ q) (i : Fin n) :
    ∑ j : Fin n, |modelMInv q n i j| ≤ 4 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hr_le2 : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hqn_pos : 0 < (q : ℝ) + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hentry : ∀ j : Fin n,
      |modelMInv q n i j| ≤ ((q : ℝ) / ((q : ℝ) - 1)) *
        ((if i = j then (1 : ℝ) else 0) + 1 / ((q : ℝ) + (n : ℝ) - 1)) := by
    intro j
    simp only [modelMInv, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, allOnesMat,
      Matrix.of_apply, smul_eq_mul, mul_one]
    rw [abs_mul, abs_of_nonneg hr_nn]
    refine mul_le_mul_of_nonneg_left ?_ hr_nn
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (by positivity)]
  calc ∑ j : Fin n, |modelMInv q n i j|
      ≤ ∑ j : Fin n, ((q : ℝ) / ((q : ℝ) - 1)) *
          ((if i = j then (1 : ℝ) else 0) + 1 / ((q : ℝ) + (n : ℝ) - 1)) :=
          Finset.sum_le_sum fun j _ => hentry j
    _ = ((q : ℝ) / ((q : ℝ) - 1)) * (1 + (n : ℝ) / ((q : ℝ) + (n : ℝ) - 1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
            if_pos (Finset.mem_univ i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one_div]
    _ ≤ 2 * (1 + 1) := by
          have hfrac : (n : ℝ) / ((q : ℝ) + (n : ℝ) - 1) ≤ 1 := by
            rw [div_le_one hqn_pos]; linarith
          exact mul_le_mul hr_le2 (by linarith) (by positivity) (by norm_num)
    _ = 4 := by norm_num

lemma modelM_quadForm_ge {q n : ℕ} (hq : 2 ≤ q) (v : Fin n → ℝ) :
    (1 / 2 : ℝ) * euclidNormSq v ≤ v ⬝ᵥ (modelM q n).mulVec v := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_inv : 1 / (q : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hall : v ⬝ᵥ (allOnesMat n).mulVec v = (∑ i : Fin n, v i) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, sq, Finset.sum_mul]
  rw [modelM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← euclidNormSq_eq_dotProduct, hall]
  have hsq : 0 ≤ (1 / (q : ℝ)) * (∑ i : Fin n, v i) ^ 2 := by positivity
  nlinarith [euclidNormSq_nonneg v]

lemma opNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  refine opNorm_le_of_forall (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B)) fun v hv => ?_
  rw [← Matrix.mulVec_mulVec]
  calc euclidNorm (A.mulVec (B.mulVec v))
      ≤ opNorm A * euclidNorm (B.mulVec v) := euclidNorm_mulVec_le_opNorm A (B.mulVec v)
    _ ≤ opNorm A * (opNorm B * euclidNorm v) :=
        mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le_opNorm B v) (opNorm_nonneg A)
    _ = opNorm A * opNorm B := by rw [hv, mul_one]

lemma opNorm_modelMInv_le {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    opNorm (modelMInv q n) ≤ 2 := by
  refine opNorm_le_of_forall (by norm_num) fun v hv => ?_
  set w := (modelMInv q n).mulVec v
  have hMw : (modelM q n).mulVec w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, modelM_mul_modelMInv hq, Matrix.one_mulVec]
  have hge := modelM_quadForm_ge (n := n) hq w
  rw [hMw] at hge
  have hcs := abs_dotProduct_le_euclidNorm_mul w v
  rw [hv, mul_one] at hcs
  have hle : (1 / 2 : ℝ) * euclidNorm w ^ 2 ≤ euclidNorm w := by
    rw [euclidNorm_sq]; exact hge.trans ((le_abs_self _).trans hcs)
  have hnn : 0 ≤ euclidNorm w := euclidNorm_nonneg w
  nlinarith

/-- If `‖E‖_op ≤ 1/4`, then `G_y = M + E` is invertible and `‖G_y⁻¹‖_op ≤ 4`. -/
lemma gramSqMat_inv_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {y : Fin n → Fin q → ℝ} (hE : opNorm (errE y) ≤ 1 / 4) :
    IsUnit (gramSqMat y).det ∧
    (gramSqMat y)⁻¹ * gramSqMat y = 1 ∧
    gramSqMat y * (gramSqMat y)⁻¹ = 1 ∧
    opNorm (gramSqMat y)⁻¹ ≤ 4 := by
  have hquad : ∀ v : Fin n → ℝ, (1 / 4 : ℝ) * euclidNormSq v ≤ v ⬝ᵥ (gramSqMat y).mulVec v := by
    intro v
    have hsplit : gramSqMat y = modelM q n + errE y := by unfold errE; abel
    rw [hsplit, Matrix.add_mulVec, dotProduct_add]
    have hM := modelM_quadForm_ge (n := n) hq v
    have hE' := abs_quadForm_le_opNorm (errE y) v
    have hE'' : -(1 / 4 : ℝ) * euclidNormSq v ≤ v ⬝ᵥ (errE y).mulVec v := by
      have h1 := (abs_le.mp hE').1
      nlinarith [euclidNormSq_nonneg v]
    linarith
  have hdet : IsUnit (gramSqMat y).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hq' := hquad u
    rw [hu, dotProduct_zero] at hq'
    have hsq : euclidNormSq u = 0 := le_antisymm (by linarith) (euclidNormSq_nonneg u)
    exact hu0 (euclidNormSq_eq_zero.mp hsq)
  have hmulL : (gramSqMat y)⁻¹ * gramSqMat y = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmulR : gramSqMat y * (gramSqMat y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  refine ⟨hdet, hmulL, hmulR, ?_⟩
  refine opNorm_le_of_forall (by norm_num) fun v hv => ?_
  set w := (gramSqMat y)⁻¹.mulVec v
  have hGw : (gramSqMat y).mulVec w = v := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
  have hge := hquad w
  rw [hGw] at hge
  have hcs := abs_dotProduct_le_euclidNorm_mul w v
  rw [hv, mul_one] at hcs
  have hle : (1 / 4 : ℝ) * euclidNorm w ^ 2 ≤ euclidNorm w := by
    rw [euclidNorm_sq]; exact hge.trans ((le_abs_self _).trans hcs)
  nlinarith [euclidNorm_nonneg w]

/-- For a real symmetric matrix `A`, `(opNorm A)⁴ ≤ tr(A⁴)`. -/
lemma opNorm_pow_four_le_trace {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    opNorm A ^ 4 ≤ (A * A * A * A).trace := by
  obtain ⟨U, μ, hUTU, hUUT, hspec⟩ := isHermitian_spectral_decomp hA
  have hdiag4 : A * A * A * A = U * Matrix.diagonal (fun r => μ r ^ 4) * Uᵀ := by
    have hmul : ∀ a b : Fin n → ℝ,
        (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ) =
          U * Matrix.diagonal (fun r => a r * b r) * Uᵀ := by
      intro a b
      calc (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ)
          = U * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᵀ := by
              rw [hUTU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal a) (Matrix.diagonal b)]
        _ = U * Matrix.diagonal (fun r => a r * b r) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
    have hA2 : A * A = U * Matrix.diagonal (fun r => μ r * μ r) * Uᵀ := by
      rw [hspec]; exact hmul μ μ
    calc A * A * A * A = (A * A) * (A * A) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun r => (μ r * μ r) * (μ r * μ r)) * Uᵀ := by
          rw [hA2]; exact hmul _ _
      _ = U * Matrix.diagonal (fun r => μ r ^ 4) * Uᵀ := by
          congr 2; ext r; ring
  have htr : (A * A * A * A).trace = ∑ r : Fin n, μ r ^ 4 := by
    rw [hdiag4, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
  have hop : opNorm A = opNorm (Matrix.diagonal μ) := by
    rw [hspec]
    exact opNorm_conj_orth hUTU (Matrix.diagonal μ)
  rw [htr, hop]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne (fun r : Fin n => |μ r|)
  have hsup_eq : (Finset.univ.sup' hne fun r : Fin n => |μ r|) = |μ r₀| := hr₀
  have hop_le : opNorm (Matrix.diagonal μ) ≤ |μ r₀| := by
    refine opNorm_le_of_forall (abs_nonneg _) fun v hv => ?_
    have hle_sq : euclidNormSq ((Matrix.diagonal μ).mulVec v) ≤ |μ r₀| ^ 2 := by
      unfold euclidNormSq
      have hterm : ∀ r : Fin n, ((Matrix.diagonal μ).mulVec v r) ^ 2 ≤ |μ r₀| ^ 2 * v r ^ 2 := fun r => by
        rw [Matrix.mulVec_diagonal, mul_pow, ← sq_abs (μ r)]
        have hr_le : |μ r| ≤ |μ r₀| := by
          have hle := Finset.le_sup' (f := fun s : Fin n => |μ s|) (Finset.mem_univ r)
          rwa [hsup_eq] at hle
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr_le 2) (sq_nonneg _)
      calc ∑ r : Fin n, ((Matrix.diagonal μ).mulVec v r) ^ 2
          ≤ ∑ r : Fin n, |μ r₀| ^ 2 * v r ^ 2 := Finset.sum_le_sum fun r _ => hterm r
        _ = |μ r₀| ^ 2 * euclidNormSq v := (Finset.mul_sum _ _ _).symm
        _ = |μ r₀| ^ 2 := by rw [mem_unitSphere_iff.mp hv, mul_one]
    have hsq : euclidNorm ((Matrix.diagonal μ).mulVec v) ^ 2 ≤ |μ r₀| ^ 2 := by
      rwa [euclidNorm_sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) hsq
  have habs4 : |μ r₀| ^ 4 = μ r₀ ^ 4 := by
    have : |μ r₀| ^ 4 = (|μ r₀| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  calc opNorm (Matrix.diagonal μ) ^ 4 ≤ |μ r₀| ^ 4 :=
        pow_le_pow_left₀ (opNorm_nonneg _) hop_le 4
    _ = μ r₀ ^ 4 := habs4
    _ ≤ ∑ r : Fin n, μ r ^ 4 :=
        Finset.single_le_sum (f := fun r : Fin n => μ r ^ 4) (fun r _ => by positivity)
          (Finset.mem_univ r₀)

/-! ## 2. General 1D bounded Bernstein inequality on `Measure.pi` -/

/-- Elementary bound `e^u ≤ 1 + u + u²` for all `u ≤ 1`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  by_cases hneg : u ≤ 0
  · let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hderiv : ∀ x : ℝ, HasDerivAt g (x - 1 + Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        have := ((hasDerivAt_pow 2 x).div_const 2); convert this using 1; ring
      have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      convert (h1.add h2).sub h3 using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x _ => by rw [(hderiv x).deriv]; linarith [Real.add_one_le_exp (-x)])
    have hge : g 0 ≤ g (-u) := hmono (le_refl (0 : ℝ)) (show (0 : ℝ) ≤ -u by linarith) (by linarith)
    dsimp only [g] at hge
    have h0 : (1 : ℝ) - 0 + 0 ^ 2 / 2 - Real.exp (-0) = 0 := by norm_num
    have h1 : 1 - -u + (-u) ^ 2 / 2 - Real.exp (- -u) = 1 + u + u ^ 2 / 2 - Real.exp u := by
      rw [neg_neg]; ring
    rw [h0, h1] at hge
    nlinarith [sq_nonneg u]
  · push Not at hneg
    have h3 := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_pos hneg]; exact hu) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h3
    have hle := (abs_le.mp h3).2
    have hsub : Real.exp u ≤ 1 + u + |u| ^ 2 * ((2 + 1) / (2 * 2)) := by
      norm_num [Nat.succ_eq_add_one] at hle ⊢
      linarith
    rw [abs_of_pos hneg] at hsub
    nlinarith [sq_nonneg u]

/-- One-sided Bernstein inequality for i.i.d. upper-bounded variables on `Measure.pi`:
    if `X x - m ≤ B` a.e. (`m = ∫ X dν`), `|X x| ≤ M_bd`, and `∫ (X - m)² dν ≤ v2`, then
    `Pr(∑_{j=1}^n (X_j - m) ≥ t) ≤ exp(-min(t² / (4 n v2), t / (2 B)))`. -/
theorem pi_bounded_bernstein {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    {X : α → ℝ} (hX_meas : Measurable X) {Mbd B v2 t : ℝ}
    (hB : 0 < B) (hv2 : 0 < v2) (ht : 0 < t)
    (hX_abs : ∀ x, |X x| ≤ Mbd)
    (hX_upper : ∀ x, X x - (∫ y, X y ∂ν) ≤ B)
    (hvar : ∫ x, (X x - ∫ y, X y ∂ν) ^ 2 ∂ν ≤ v2) :
    (Measure.pi fun _ : Fin n => ν)
        {D : Fin n → α | t ≤ ∑ j : Fin n, (X (D j) - ∫ y, X y ∂ν)} ≤
      ENNReal.ofReal (Real.exp (-min (t ^ 2 / (4 * (n : ℝ) * v2)) (t / (2 * B)))) := by
  set m : ℝ := ∫ y, X y ∂ν
  let Y : α → ℝ := fun x => X x - m
  have hY_meas : Measurable Y := hX_meas.sub measurable_const
  have hX_int : Integrable X ν :=
    (integrable_const Mbd).mono' hX_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hX_abs x)
  have hY_int : Integrable Y ν := hX_int.sub (integrable_const m)
  have hY_mean : (∫ x, Y x ∂ν) = 0 := by
    dsimp only [Y]; rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self]
  have hY_bd : ∀ x, |Y x| ≤ Mbd + |m| := fun x => by
    dsimp only [Y]; exact (abs_sub _ _).trans (add_le_add (hX_abs x) le_rfl)
  have hY2_int : Integrable (fun x => Y x ^ 2) ν := by
    refine (integrable_const ((Mbd + |m|) ^ 2)).mono' (hY_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd x) 2
  let lam : ℝ := min (1 / B) (t / (2 * (n : ℝ) * v2))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamB : lam * B ≤ 1 := by
    have h1 : lam ≤ 1 / B := min_le_left _ _
    have := mul_le_mul_of_nonneg_right h1 hB.le
    rwa [one_div_mul_cancel (ne_of_gt hB)] at this
  have hint_e : Integrable (fun x => Real.exp (lam * Y x)) ν :=
    (integrable_const (Real.exp (lam * (Mbd + |m|)))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hY_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hY_bd x)) hlam_pos.le))
  have hmgf : (∫ x, Real.exp (lam * Y x) ∂ν) ≤ Real.exp (lam ^ 2 * v2) := by
    have hpt : ∀ x, Real.exp (lam * Y x) ≤ (1 + lam * Y x) + lam ^ 2 * Y x ^ 2 := fun x => by
      have hu : lam * Y x ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hX_upper x) hlam_pos.le).trans hlamB
      have h1 := exp_le_one_add_add_sq hu
      linarith [show (lam * Y x) ^ 2 = lam ^ 2 * Y x ^ 2 by ring]
    have h12 : Integrable (fun x => 1 + lam * Y x) ν :=
      (integrable_const (1 : ℝ)).add (hY_int.const_mul lam)
    have h123 : Integrable (fun x => (1 + lam * Y x) + lam ^ 2 * Y x ^ 2) ν :=
      h12.add (hY2_int.const_mul (lam ^ 2))
    have hmono := integral_mono hint_e h123 hpt
    rw [integral_add h12 (hY2_int.const_mul (lam ^ 2)),
      integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul lam),
      integral_const, probReal_univ, one_smul, integral_const_mul, hY_mean, mul_zero, add_zero,
      integral_const_mul] at hmono
    calc ∫ x, Real.exp (lam * Y x) ∂ν
        ≤ 1 + lam ^ 2 * ∫ x, Y x ^ 2 ∂ν := hmono
      _ ≤ 1 + lam ^ 2 * v2 := by nlinarith [sq_nonneg lam]
      _ ≤ Real.exp (lam ^ 2 * v2) := by linarith [Real.add_one_le_exp (lam ^ 2 * v2)]
  have htail := prod_sum_tail_of_mgf (ν := ν) (n := n) (Z := Y) (s := lam)
    (K := lam ^ 2 * v2) (t := t) hY_meas hlam_pos hint_e hmgf
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  apply Real.exp_le_exp.mpr
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hcase : 1 / B ≤ t / (2 * (n : ℝ) * v2)
  · have hlam_eq : lam = 1 / B := min_eq_left hcase
    rw [hlam_eq]
    have h1 : (n : ℝ) * ((1 / B) ^ 2 * v2) ≤ t / (2 * B) := by
      have hmul := mul_le_mul_of_nonneg_left hcase (show 0 ≤ (n : ℝ) * v2 / B by positivity)
      have hl : (n : ℝ) * v2 / B * (1 / B) = (n : ℝ) * ((1 / B) ^ 2 * v2) := by ring
      have hr : (n : ℝ) * v2 / B * (t / (2 * (n : ℝ) * v2)) = t / (2 * B) := by
        field_simp [ne_of_gt hnR, ne_of_gt hv2, ne_of_gt hB]
      linarith
    have hmin : min (t ^ 2 / (4 * (n : ℝ) * v2)) (t / (2 * B)) ≤ t / (2 * B) := min_le_right _ _
    have h2 : (n : ℝ) * ((1 / B) ^ 2 * v2) - 1 / B * t ≤ -(t / (2 * B)) := by
      have htb : 1 / B * t = 2 * (t / (2 * B)) := by ring
      linarith
    linarith
  · push Not at hcase
    have hlam_eq : lam = t / (2 * (n : ℝ) * v2) := min_eq_right hcase.le
    rw [hlam_eq]
    have hmin : min (t ^ 2 / (4 * (n : ℝ) * v2)) (t / (2 * B)) ≤ t ^ 2 / (4 * (n : ℝ) * v2) :=
      min_le_left _ _
    have heq : (n : ℝ) * ((t / (2 * (n : ℝ) * v2)) ^ 2 * v2) - t / (2 * (n : ℝ) * v2) * t =
        -(t ^ 2 / (4 * (n : ℝ) * v2)) := by
      field_simp [ne_of_gt hnR, ne_of_gt hv2]; ring
    rw [heq]; linarith [hmin]

/-! ## 3. Coordinate-splitting equivalence for conditioning on one atom `D i` -/

/-- Splits `Fin (n + 1) → α` into `(D i, fun j => D (i.succAbove j))`. -/
def piDropCoordEquiv {α : Type*} [MeasurableSpace α] {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i

lemma piDropCoordEquiv_measurePreserving {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (piDropCoordEquiv (α := α) i)
      (Measure.pi fun _ : Fin (n + 1) => ν)
      (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i

/-! ## 4. Lemma 3.3 Parts (4), (2), and (3) under `condAtomsMeasure` -/

/-- **Lemma 3.3(4):** Sample covariance upper bound
    `Pr_cond(‖∑_j ŷ_j ŷ_jᵀ‖_op > 32 n / q) ≤ exp(-0.7 q)` when `q ≤ n` and `p_τ ≤ 1/2`. -/
theorem gramSq_sample_cov_tail {p q n : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hqn : q ≤ n)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          32 * (n : ℝ) / (q : ℝ) < opNorm (∑ j : Fin n, rankOneMat (projUnit Q (D j)))} ≤
      ENNReal.ofReal (Real.exp (-0.7 * (q : ℝ))) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  obtain ⟨𝒩, h𝒩_sph, h𝒩_card, h𝒩_cov⟩ := exists_quarter_net hq0
  have hsub : {D : Fin n → Fin p → ℝ |
      32 * (n : ℝ) / (q : ℝ) < opNorm (∑ j : Fin n, rankOneMat (projUnit Q (D j)))} ⊆
      ⋃ v ∈ 𝒩, {D : Fin n → Fin p → ℝ |
        16 * (n : ℝ) ≤ ∑ j : Fin n, (q : ℝ) * (v ⬝ᵥ projUnit Q (D j)) ^ 2} := by
    intro D hD
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hHerm : (∑ j : Fin n, rankOneMat (projUnit Q (D j))).IsHermitian := by
      simpa using weighted_sum_rankOne_isHermitian (fun _ : Fin n => (1 : ℝ))
        (fun j => projUnit Q (D j))
    have hnet := opNorm_le_two_mul_net hq0 hHerm h𝒩_sph h𝒩_cov (t := 16 * (n : ℝ) / (q : ℝ))
      fun v hv => by
        rw [quadForm_sum_rankOne, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          le_div_iff₀ hqR, mul_comm, Finset.mul_sum]
        exact (hnot v hv).le
    have hD' : 32 * (n : ℝ) / (q : ℝ) < opNorm (∑ j : Fin n, rankOneMat (projUnit Q (D j))) := hD
    linarith [show 2 * (16 * (n : ℝ) / (q : ℝ)) = 32 * (n : ℝ) / (q : ℝ) by ring]
  have hdir : ∀ v ∈ 𝒩,
      condAtomsMeasure p n F {D : Fin n → Fin p → ℝ |
        16 * (n : ℝ) ≤ ∑ j : Fin n, (q : ℝ) * (v ⬝ᵥ projUnit Q (D j)) ^ 2} ≤
      ENNReal.ofReal (Real.exp (-2.9 * (q : ℝ))) := by
    intro v hv
    let X : (Fin p → ℝ) → ℝ := fun d => (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2
    have hX_meas : Measurable X :=
      measurable_const.mul
        (((continuous_const.dotProduct continuous_id).measurable.comp
          (sphereMeasure_proj_unitNormalize_mp hq hqp hQ).measurable).pow_const 2)
    have hX_bd : ∀ d : Fin p → ℝ, 0 ≤ X d ∧ X d ≤ (q : ℝ) := fun d => by
      dsimp only [X]
      have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
      rw [h𝒩_sph v hv, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
      have hsq : (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
      exact ⟨by positivity, by nlinarith⟩
    have hint_unif : Integrable (fun d => Real.exp ((1 / 4 : ℝ) * X d)) (sphereMeasure p) :=
      (integrable_const (Real.exp ((1 / 4 : ℝ) * (q : ℝ)))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr (by linarith [(hX_bd d).2]))
    have hint_cond : Integrable (fun d => Real.exp ((1 / 4 : ℝ) * X d)) (condSphereMeasure p F) :=
      integrable_condSphereMeasure_of_integrable hpτ hint_unif
    have hmgf_unif : (∫ d, Real.exp ((1 / 4 : ℝ) * X d) ∂(sphereMeasure p)) ≤ Real.sqrt 2 := by
      have hmp := sphereMeasure_proj_unitNormalize_mp hq hqp hQ
      have hcont : Continuous (fun y : Fin q → ℝ => Real.exp ((1 / 4 : ℝ) * (q : ℝ) * (v ⬝ᵥ y) ^ 2)) :=
        by fun_prop
      have hmap := integral_map (μ := sphereMeasure p) hmp.measurable.aemeasurable
        hcont.aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      have hrew : (∫ d, Real.exp ((1 / 4 : ℝ) * X d) ∂(sphereMeasure p)) =
          ∫ y, Real.exp ((1 / 4 : ℝ) * (q : ℝ) * (v ⬝ᵥ y) ^ 2) ∂(sphereMeasure q) := by
        convert hmap.symm using 2; funext d; dsimp only [X, projUnit]; ring
      rw [hrew]
      have hm := spherical_mgf_le hq0 (h𝒩_sph v hv) (lam := 1 / 4) (by norm_num) (by norm_num)
      have hsqrt2 : (Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹ = Real.sqrt 2 := by
        rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
      rwa [hsqrt2] at hm
    have hmgf_cond : (∫ d, Real.exp ((1 / 4 : ℝ) * X d) ∂(condSphereMeasure p F)) ≤
        Real.exp (1.1 : ℝ) := by
      have h1 := integral_condSphereMeasure_le_two_mul hF hpτ
        (fun _ _ => Real.exp_nonneg _) (fun _ _ => le_rfl) (fun _ => Real.exp_nonneg _) hint_unif
      have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by
        have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have h3e : (3 : ℝ) ≤ Real.exp (1.1 : ℝ) := by
        have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h11 : (3 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 11 := by
          have hnum : (3 : ℝ) ^ 10 ≤ (2.71828 : ℝ) ^ 11 := by norm_num
          exact hnum.trans (pow_le_pow_left₀ (by norm_num) he.le 11)
        rw [← Real.exp_nat_mul] at h11
        have h10 : (3 : ℝ) ^ 10 ≤ (Real.exp (1.1 : ℝ)) ^ 10 := by
          rw [← Real.exp_nat_mul, show (10 : ℕ) * (1.1 : ℝ) = (11 : ℕ) * 1 by norm_num]
          exact h11
        exact le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (Real.exp_nonneg _) h10
      calc ∫ d, Real.exp ((1 / 4 : ℝ) * X d) ∂(condSphereMeasure p F)
          ≤ 2 * ∫ d, Real.exp ((1 / 4 : ℝ) * X d) ∂(sphereMeasure p) := h1
        _ ≤ 2 * Real.sqrt 2 := mul_le_mul_of_nonneg_left hmgf_unif (by norm_num)
        _ ≤ 3 := h2s2
        _ ≤ Real.exp (1.1 : ℝ) := h3e
    have htail := prod_sum_tail_of_mgf (ν := condSphereMeasure p F) (n := n) (Z := X)
      (s := 1 / 4) (K := 1.1) (t := 16 * (n : ℝ)) hX_meas (by norm_num) hint_cond hmgf_cond
    refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
    apply Real.exp_le_exp.mpr
    have hqnR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
    nlinarith
  calc condAtomsMeasure p n F {D | 32 * (n : ℝ) / (q : ℝ) <
          opNorm (∑ j : Fin n, rankOneMat (projUnit Q (D j)))}
      ≤ condAtomsMeasure p n F (⋃ v ∈ 𝒩, {D | 16 * (n : ℝ) ≤
          ∑ j : Fin n, (q : ℝ) * (v ⬝ᵥ projUnit Q (D j)) ^ 2}) := measure_mono hsub
    _ ≤ ∑ v ∈ 𝒩, condAtomsMeasure p n F {D | 16 * (n : ℝ) ≤
          ∑ j : Fin n, (q : ℝ) * (v ⬝ᵥ projUnit Q (D j)) ^ 2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ 𝒩, ENNReal.ofReal (Real.exp (-2.9 * (q : ℝ))) :=
          Finset.sum_le_sum fun v hv => hdir v hv
    _ = ENNReal.ofReal ((𝒩.card : ℝ) * Real.exp (-2.9 * (q : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.exp (-0.7 * (q : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hN : (𝒩.card : ℝ) ≤ Real.exp (2.2 * (q : ℝ)) :=
            (by exact_mod_cast h𝒩_card : (𝒩.card : ℝ) ≤ (9 : ℝ) ^ q).trans
              (nine_pow_le_exp_two_point_two q)
          calc (𝒩.card : ℝ) * Real.exp (-2.9 * (q : ℝ))
              ≤ Real.exp (2.2 * (q : ℝ)) * Real.exp (-2.9 * (q : ℝ)) :=
                mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)
            _ = Real.exp (-0.7 * (q : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Lemma 3.3(2):** Pairwise inner-product bound under `condAtomsMeasure p n F`:
    `Pr_cond(∃ i ≠ j, 10 log p < q (ŷ_i · ŷ_j)²) ≤ 2 √5 n² / p⁴`. -/
theorem gramSq_pairwise_tail {p q n : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          ∃ i j : Fin n, i ≠ j ∧ 10 * Real.log (p : ℝ) <
            (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 4) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hq0 : 0 < q := by omega
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hproj_meas : Measurable (projUnit Q) :=
    (sphereMeasure_proj_unitNormalize_mp hq hqp hQ).measurable
  have hpair : ∀ (i j : Fin n), i ≠ j →
      condAtomsMeasure p n F {D : Fin n → Fin p → ℝ |
        10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
    intro i j hij
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      let e := piDropCoordEquiv (α := Fin p → ℝ) i
      have hmp := piDropCoordEquiv_measurePreserving (condSphereMeasure p F) i
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
      let B : Set ((Fin p → ℝ) × (Fin m → Fin p → ℝ)) :=
        {x | 10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q x.1 ⬝ᵥ projUnit Q (x.2 j')) ^ 2}
      have hB_meas : MeasurableSet B := by
        have hm1 : Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) => projUnit Q x.1) :=
          hproj_meas.comp measurable_fst
        have hm2 : Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) => projUnit Q (x.2 j')) :=
          hproj_meas.comp ((measurable_pi_apply j').comp measurable_snd)
        have hdot : Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
            (q : ℝ) * (projUnit Q x.1 ⬝ᵥ projUnit Q (x.2 j')) ^ 2) :=
          measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
            ((measurable_pi_apply r).comp hm1).mul ((measurable_pi_apply r).comp hm2)).pow_const 2)
        exact measurableSet_lt measurable_const hdot
      have hpre : {D : Fin (m + 1) → Fin p → ℝ |
          10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2} =
          e ⁻¹' B := by
        ext D
        change 10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 ↔
          10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (e D).1 ⬝ᵥ projUnit Q ((e D).2 j')) ^ 2
        have he1 : (e D).1 = D i := rfl
        have he2 : (e D).2 j' = D (i.succAbove j') := rfl
        rw [he1, he2, hj']
      rw [hpre]
      unfold condAtomsMeasure
      rw [hmp.measure_preimage hB_meas.nullMeasurableSet, Measure.prod_apply hB_meas]
      have hslice : ∀ d₁ : Fin p → ℝ,
          condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' B) ≤
            ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
        intro d₁
        set v : Fin q → ℝ := projUnit Q d₁
        have hv : v ∈ unitSphere q := projUnit_mem_unitSphere hq0 Q d₁
        let A : Set (Fin p → ℝ) := {d₂ | 10 * Real.log (p : ℝ) ≤ (q : ℝ) * (v ⬝ᵥ projUnit Q d₂) ^ 2}
        have hA_meas : MeasurableSet A :=
          measurableSet_le measurable_const
            (measurable_const.mul (((continuous_const.dotProduct continuous_id).measurable.comp
              hproj_meas).pow_const 2))
        have hsub_s : Prod.mk d₁ ⁻¹' B ⊆ (fun D : Fin m → Fin p → ℝ => D j') ⁻¹' A := by
          intro D hD
          change 10 * Real.log (p : ℝ) ≤ (q : ℝ) * (v ⬝ᵥ projUnit Q (D j')) ^ 2
          exact le_of_lt (show 10 * Real.log (p : ℝ) < (q : ℝ) * (v ⬝ᵥ projUnit Q (D j')) ^ 2 from hD)
        have hev := measurePreserving_eval (fun _ : Fin m => condSphereMeasure p F) j'
        have hA_bd : condSphereMeasure p F A ≤ ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
          have h1 := condSphereMeasure_le_two_mul hF hpτ A
          have hmpQ := sphereMeasure_proj_unitNormalize_mp hq hqp hQ
          have hA_pre : A = (fun d => unitNormalize (Qᵀ.mulVec d)) ⁻¹'
              {y : Fin q → ℝ | 10 * Real.log (p : ℝ) ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} := rfl
          have hAq_meas : MeasurableSet
              {y : Fin q → ℝ | 10 * Real.log (p : ℝ) ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} :=
            measurableSet_le measurable_const
              (measurable_const.mul (((continuous_const.dotProduct continuous_id).pow 2).measurable))
          rw [hA_pre, hmpQ.measure_preimage hAq_meas.nullMeasurableSet] at h1
          have ht := spherical_coord_sq_tail hq0 hv (t := 10 * Real.log (p : ℝ)) (by positivity)
          have hexp : Real.exp (-2 * (10 * Real.log (p : ℝ)) / 5) = ((p : ℝ) ^ 4)⁻¹ := by
            rw [show -2 * (10 * Real.log (p : ℝ)) / 5 = -((4 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpR]
          rw [hexp] at ht
          calc condSphereMeasure p F A
              ≤ 2 * sphereMeasure q {y | 10 * Real.log (p : ℝ) ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} := h1
            _ ≤ 2 * ENNReal.ofReal (Real.sqrt 5 * ((p : ℝ) ^ 4)⁻¹) := mul_le_mul_right ht 2
            _ = ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
                rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
        calc condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' B)
            ≤ condAtomsMeasure p m F ((fun D : Fin m → Fin p → ℝ => D j') ⁻¹' A) :=
              measure_mono hsub_s
          _ = condSphereMeasure p F A := hev.measure_preimage hA_meas.nullMeasurableSet
          _ ≤ ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := hA_bd
      calc ∫⁻ d₁, condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' B) ∂(condSphereMeasure p F)
          ≤ ∫⁻ _d₁, ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) ∂(condSphereMeasure p F) :=
            lintegral_mono hslice
        _ = ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
            rw [lintegral_const, measure_univ, mul_one]
  have hsub : {D : Fin n → Fin p → ℝ |
      ∃ i j : Fin n, i ≠ j ∧ 10 * Real.log (p : ℝ) <
        (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2} ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j),
        {D | 10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2} := by
    intro D ⟨i, j, hij, hlt⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hlt⟩⟩⟩
  calc condAtomsMeasure p n F _
      ≤ condAtomsMeasure p n F (⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j),
          {D | 10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2}) :=
          measure_mono hsub
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, condAtomsMeasure p n F (⋃ (_ : i ≠ j),
          {D | 10 * Real.log (p : ℝ) < (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2}) :=
          (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · simp [hij]
          · simp only [Set.iUnion_true, hij, ne_eq, not_false_eq_true]
            exact hpair i j hij
    _ = ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc]
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- **Lemma 3.3(3):** Row `ℓ₂`-norm bound on `E = G_ŷ - M` under `condAtomsMeasure p n F`:
    for `p ≥ 64`, `2 ≤ q ≤ p`, `2 ≤ n`, `1 - ℙ(F) ≤ 1/2`,
    `Pr_cond(∃ i, 16 n / q² < ‖E_{i,·}‖₂²) ≤ 2 √5 n² / p⁴ + n exp(-min(0.25 n, 3 n / (50 (log p)²)))`. -/
theorem gramSq_row_l2_tail {p q n : ℕ} (hp : 64 ≤ p) (hq : 2 ≤ q) (hqp : q ≤ p) (hn : 2 ≤ n)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          ∃ i : Fin n, 16 * (n : ℝ) / (q : ℝ) ^ 2 <
            euclidNormSq (errE (fun j => projUnit Q (D j)) i)} ≤
      ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 4 +
        (n : ℝ) * Real.exp (-min ((n : ℝ) / 4) (3 * (n : ℝ) / (50 * Real.log (p : ℝ) ^ 2)))) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogp : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp0)]
    have he := Real.exp_one_lt_d9
    have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hproj_meas : Measurable (projUnit Q) :=
    (sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ).measurable
  let PairBad : Set (Fin n → Fin p → ℝ) :=
    {D | ∃ i j : Fin n, i ≠ j ∧ 10 * Real.log (p : ℝ) <
      (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2}
  let L : ℝ := 10 * Real.log (p : ℝ)
  let B : ℝ := L ^ 2
  have hB_pos : 0 < B := by dsimp only [B, L]; positivity
  -- Truncated squared variable `W(v, d) = min((q (v·ŷ)² - 1)², L²)`
  let W : (Fin q → ℝ) → (Fin p → ℝ) → ℝ := fun v d =>
    min (((q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2 - 1) ^ 2) B
  have hrow : ∀ i : Fin n,
      condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          16 * (n : ℝ) < ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j)} ≤
      ENNReal.ofReal (Real.exp (-min ((n : ℝ) / 4) (3 * (n : ℝ) / (50 * Real.log (p : ℝ) ^ 2)))) := by
    intro i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    let e := piDropCoordEquiv (α := Fin p → ℝ) i
    have hmp := piDropCoordEquiv_measurePreserving (condSphereMeasure p F) i
    let Sset : Set ((Fin p → ℝ) × (Fin m → Fin p → ℝ)) :=
      {x | 16 * ((m + 1 : ℕ) : ℝ) < ∑ j : Fin m, W (projUnit Q x.1) (x.2 j)}
    have hS_meas : MeasurableSet Sset := by
      have hm_term : ∀ j : Fin m, Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
          W (projUnit Q x.1) (x.2 j)) := fun j => by
        have hm1' : Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) => projUnit Q x.1) :=
          hproj_meas.comp measurable_fst
        have hm2' : Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) => projUnit Q (x.2 j)) :=
          hproj_meas.comp ((measurable_pi_apply j).comp measurable_snd)
        have hdot : Measurable (fun x : (Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
            ((q : ℝ) * (projUnit Q x.1 ⬝ᵥ projUnit Q (x.2 j)) ^ 2 - 1) ^ 2) :=
          ((measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
            ((measurable_pi_apply r).comp hm1').mul ((measurable_pi_apply r).comp hm2')).pow_const 2)).sub
              measurable_const).pow_const 2
        exact hdot.min measurable_const
      exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ => hm_term j)
    have hpre : {D : Fin (m + 1) → Fin p → ℝ |
        16 * ((m + 1 : ℕ) : ℝ) < ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j)} =
        e ⁻¹' Sset := by
      ext D
      change 16 * ((m + 1 : ℕ) : ℝ) < ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j) ↔
        16 * ((m + 1 : ℕ) : ℝ) < ∑ j : Fin m, W (projUnit Q (e D).1) ((e D).2 j)
      have he1 : (e D).1 = D i := rfl
      have he2 : ∀ j : Fin m, (e D).2 j = D (i.succAbove j) := fun _ => rfl
      simp_rw [he1, he2]
      have hsum_eq : ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j) =
          ∑ j : Fin m, W (projUnit Q (D i)) (D (i.succAbove j)) := by
        refine (Finset.sum_bij (fun (j : Fin m) _ => i.succAbove j)
          (fun j _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
          (fun k hk => by
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
            exact ⟨j, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hsum_eq]
    rw [hpre]
    unfold condAtomsMeasure
    rw [hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
    have hslice : ∀ d₁ : Fin p → ℝ,
        condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' Sset) ≤
          ENNReal.ofReal (Real.exp (-min (((m + 1 : ℕ) : ℝ) / 4)
            (3 * ((m + 1 : ℕ) : ℝ) / (50 * Real.log (p : ℝ) ^ 2)))) := by
      intro d₁
      set v : Fin q → ℝ := projUnit Q d₁
      have hv : v ∈ unitSphere q := projUnit_mem_unitSphere hq0 Q d₁
      have hW_meas : Measurable (W v) :=
        (((measurable_const.mul (((continuous_const.dotProduct continuous_id).measurable.comp
          hproj_meas).pow_const 2)).sub measurable_const).pow_const 2).min measurable_const
      have hW_nn : ∀ d, 0 ≤ W v d := fun d => le_min (sq_nonneg _) hB_pos.le
      have hW_leB : ∀ d, W v d ≤ B := fun d => min_le_right _ _
      have hW_abs : ∀ d, |W v d| ≤ B := fun d => by rw [abs_of_nonneg (hW_nn d)]; exact hW_leB d
      -- Unconditioned moments via `projUnit_centered_fourth_moment`
      obtain ⟨hcent4_int, hcent4_le⟩ := projUnit_centered_fourth_moment hq hqp hQ hv
      have hW_le_q2 : ∀ d, W v d ≤ (q : ℝ) ^ 2 * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 2 := fun d => by
        refine (min_le_left _ _).trans_eq ?_
        have h1 : (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2 - 1 =
            (q : ℝ) * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) := by
          field_simp [ne_of_gt hqR]
        rw [h1, mul_pow]
      have hW2_le_q4 : ∀ d, W v d ^ 2 ≤ (q : ℝ) ^ 4 * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 := fun d => by
        have h1 := pow_le_pow_left₀ (hW_nn d) (hW_le_q2 d) 2
        linarith [show ((q : ℝ) ^ 2 * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 2) ^ 2 =
          (q : ℝ) ^ 4 * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 by ring]
      have hW_int_u : Integrable (W v) (sphereMeasure p) :=
        (integrable_const B).mono' hW_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hW_abs d)
      have hW2_int_u : Integrable (fun d => W v d ^ 2) (sphereMeasure p) :=
        (integrable_const (B ^ 2)).mono' (hW_meas.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs d) 2)
      have hEW2_u : (∫ d, W v d ^ 2 ∂(sphereMeasure p)) ≤ 60 := by
        calc ∫ d, W v d ^ 2 ∂(sphereMeasure p)
            ≤ ∫ d, (q : ℝ) ^ 4 * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 ∂(sphereMeasure p) :=
              integral_mono hW2_int_u (hcent4_int.const_mul _) hW2_le_q4
          _ = (q : ℝ) ^ 4 * ∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 4 ∂(sphereMeasure p) :=
              integral_const_mul _ _
          _ ≤ (q : ℝ) ^ 4 * (60 / (q : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hcent4_le (by positivity)
          _ = 60 := by field_simp [ne_of_gt hqR]
      have hEW2_c : (∫ d, W v d ^ 2 ∂(condSphereMeasure p F)) ≤ 120 := by
        calc ∫ d, W v d ^ 2 ∂(condSphereMeasure p F)
            ≤ 2 * ∫ d, W v d ^ 2 ∂(sphereMeasure p) :=
              integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => sq_nonneg _)
                (fun _ _ => le_rfl) (fun _ => sq_nonneg _) hW2_int_u
          _ ≤ 2 * 60 := mul_le_mul_of_nonneg_left hEW2_u (by norm_num)
          _ = 120 := by norm_num
      -- Second moment of centered `q (v·ŷ)² - 1` under `sphereMeasure` is `2 q / (q+2) ≤ 2`
      have hEW_c : (∫ d, W v d ∂(condSphereMeasure p F)) ≤ 4 := by
        have hEW_u : (∫ d, W v d ∂(sphereMeasure p)) ≤ 2 := by
          have hq2_int : Integrable (fun d => ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 2) (sphereMeasure p) :=
            integrable_sq_of_pow_four
              ((((continuous_const.dotProduct continuous_id).measurable.comp hproj_meas).pow_const 2).sub
                measurable_const).aestronglyMeasurable
              hcent4_int
          have hmpQ := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
          let M : Matrix (Fin q) (Fin q) ℝ := rankOneMat v - (1 / (q : ℝ)) • 1
          have hM_herm : M.IsHermitian :=
            (rankOneMat_isHermitian v).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
          have hM_tr : M.trace = 0 := by
            dsimp only [M]
            rw [Matrix.trace_sub, rankOneMat_trace, mem_unitSphere_iff.mp hv, Matrix.trace_smul,
              Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
            field_simp [ne_of_gt hqR]; ring
          have hM_frob : frobNormSq M ≤ 1 := by
            have hv1 : euclidNormSq v = 1 := mem_unitSphere_iff.mp hv
            have heq : frobNormSq M = 1 - 1 / (q : ℝ) := by
              dsimp only [M]
              rw [frobNormSq, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
                frobInner_smul_left, frobInner_smul_right, frobInner_smul_left, frobInner_smul_right,
                frobInner_rankOneMat, frobInner_comm (rankOneMat v) 1,
                frobInner_one_left, frobInner_one_left,
                rankOneMat_trace, hv1, Matrix.trace_one, Fintype.card_fin]
              have hvdot : v ⬝ᵥ (rankOneMat v).mulVec v = 1 := by
                rw [quadForm_rankOneMat, ← euclidNormSq_eq_dotProduct, hv1, one_pow]
              rw [hvdot]; field_simp [ne_of_gt hqR]; ring
            rw [heq]; linarith [show (0 : ℝ) ≤ 1 / q by positivity]
          have hmom2 := (spherical_traceless_quad_moments hq hM_herm hM_tr hM_herm hM_tr).2.1
          have hcont2 : Continuous (fun y : Fin q → ℝ => ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 2) := by
            fun_prop
          have hmap2 := integral_map (μ := sphereMeasure p) hmpQ.measurable.aemeasurable
            hcont2.aestronglyMeasurable
          rw [hmpQ.map_eq] at hmap2
          have hae2 : (fun y : Fin q → ℝ => ((v ⬝ᵥ y) ^ 2 - 1 / (q : ℝ)) ^ 2) =ᵐ[sphereMeasure q]
              fun y => (y ⬝ᵥ M.mulVec y) ^ 2 := by
            filter_upwards [sphereMeasure_ae_mem_unitSphere hq0] with y hy
            dsimp only [M]
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul, quadForm_rankOneMat, dotProduct_comm y v,
              ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hy, mul_one]
          have hint2_eq : (∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 2 ∂(sphereMeasure p)) =
              2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq M := by
            unfold projUnit
            rw [← hmap2, integral_congr_ae hae2, hmom2]
          calc ∫ d, W v d ∂(sphereMeasure p)
              ≤ ∫ d, (q : ℝ) ^ 2 * ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) ^ 2 ∂(sphereMeasure p) :=
                integral_mono hW_int_u (hq2_int.const_mul _) hW_le_q2
            _ = (q : ℝ) ^ 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * frobNormSq M) := by
                rw [integral_const_mul, hint2_eq]
            _ ≤ (q : ℝ) ^ 2 * (2 / ((q : ℝ) * ((q : ℝ) + 2)) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_frob (by positivity))
                  (by positivity)
            _ ≤ 2 := by
                rw [mul_one, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        calc ∫ d, W v d ∂(condSphereMeasure p F)
            ≤ 2 * ∫ d, W v d ∂(sphereMeasure p) :=
              integral_condSphereMeasure_le_two_mul hF hpτ (fun d _ => hW_nn d) (fun _ _ => le_rfl)
                hW_nn hW_int_u
          _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left hEW_u (by norm_num)
          _ = 4 := by norm_num
      have hEW_nn : 0 ≤ ∫ d, W v d ∂(condSphereMeasure p F) := integral_nonneg hW_nn
      have hvar_c : ∫ d, (W v d - ∫ y, W v y ∂(condSphereMeasure p F)) ^ 2
          ∂(condSphereMeasure p F) ≤ 120 := by
        set μc := ∫ y, W v y ∂(condSphereMeasure p F)
        have hW_int_c : Integrable (W v) (condSphereMeasure p F) :=
          integrable_condSphereMeasure_of_integrable hpτ hW_int_u
        have hW2_int_c : Integrable (fun d => W v d ^ 2) (condSphereMeasure p F) :=
          integrable_condSphereMeasure_of_integrable hpτ hW2_int_u
        have heq : (fun d => (W v d - μc) ^ 2) = fun d => (W v d ^ 2 + (-2 * μc) * W v d) + μc ^ 2 := by
          funext d; ring
        have h12 : Integrable (fun d => W v d ^ 2 + (-2 * μc) * W v d) (condSphereMeasure p F) :=
          hW2_int_c.add (hW_int_c.const_mul (-2 * μc))
        rw [heq, integral_add h12 (integrable_const _), integral_add hW2_int_c (hW_int_c.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        nlinarith [sq_nonneg μc]
      have hsub_t : Prod.mk d₁ ⁻¹' Sset ⊆
          {D : Fin m → Fin p → ℝ |
            12 * ((m + 1 : ℕ) : ℝ) ≤ ∑ j : Fin m, (W v (D j) - ∫ y, W v y ∂(condSphereMeasure p F))} := by
        intro D hD
        have hD' : 16 * ((m + 1 : ℕ) : ℝ) < ∑ j : Fin m, W v (D j) := hD
        change 12 * ((m + 1 : ℕ) : ℝ) ≤ ∑ j : Fin m, (W v (D j) - ∫ y, W v y ∂(condSphereMeasure p F))
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmle : (m : ℝ) * (∫ y, W v y ∂(condSphereMeasure p F)) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        linarith
      have hbern := pi_bounded_bernstein (ν := condSphereMeasure p F) (n := m) hm1
        (X := W v) hW_meas (Mbd := B) (B := B) (v2 := 120) (t := 12 * ((m + 1 : ℕ) : ℝ))
        hB_pos (by norm_num) (by positivity) hW_abs
        (fun d => by linarith [hW_leB d, hEW_nn]) hvar_c
      refine (measure_mono hsub_t).trans (hbern.trans (ENNReal.ofReal_le_ofReal ?_))
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have h1 : ((m + 1 : ℕ) : ℝ) / 4 ≤
          (12 * ((m + 1 : ℕ) : ℝ)) ^ 2 / (4 * (m : ℝ) * 120) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have h2 : 3 * ((m + 1 : ℕ) : ℝ) / (50 * Real.log (p : ℝ) ^ 2) ≤
          12 * ((m + 1 : ℕ) : ℝ) / (2 * B) := by
        have hBeq : 2 * B = 200 * Real.log (p : ℝ) ^ 2 := by dsimp only [B, L]; ring
        rw [hBeq]
        exact le_of_eq (by ring)
      exact le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) h2)
    calc ∫⁻ d₁, condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' Sset) ∂(condSphereMeasure p F)
        ≤ ∫⁻ _d₁, ENNReal.ofReal (Real.exp (-min (((m + 1 : ℕ) : ℝ) / 4)
            (3 * ((m + 1 : ℕ) : ℝ) / (50 * Real.log (p : ℝ) ^ 2)))) ∂(condSphereMeasure p F) :=
          lintegral_mono hslice
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  -- On `PairBadᶜ`, `q² ‖E_{i,·}‖₂² = ∑_{j ≠ i} W(ŷ_i, d_j)`
  have hsub : {D : Fin n → Fin p → ℝ |
      ∃ i : Fin n, 16 * (n : ℝ) / (q : ℝ) ^ 2 <
        euclidNormSq (errE (fun j => projUnit Q (D j)) i)} ⊆
      PairBad ∪ ⋃ i : Fin n,
        {D : Fin n → Fin p → ℝ |
          16 * (n : ℝ) < ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j)} := by
    intro D ⟨i, hi⟩
    by_cases hpb : D ∈ PairBad
    · exact Or.inl hpb
    · refine Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      have hpair_ok : ∀ j ∈ Finset.univ.erase i,
          (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 ≤ L := by
        intro j hj
        by_contra hgt
        exact hpb ⟨i, j, (Finset.mem_erase.mp hj).1.symm, not_le.mp hgt⟩
      have hnorm_eq : (q : ℝ) ^ 2 * euclidNormSq (errE (fun j => projUnit Q (D j)) i) =
          ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j) := by
        unfold euclidNormSq
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          errE_apply_diag (fun j => projUnit_mem_unitSphere hq0 Q (D j)) i, zero_pow two_ne_zero,
          mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [errE_apply_offdiag _ (Finset.mem_erase.mp hj).1.symm]
        have hqmul : (q : ℝ) ^ 2 * ((projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 - 1 / (q : ℝ)) ^ 2 =
            ((q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 - 1) ^ 2 := by
          field_simp [ne_of_gt hqR]
        rw [hqmul]
        have hleL : ((q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 - 1) ^ 2 ≤ B := by
          dsimp only [B]
          have h1 := hpair_ok j hj
          have h0 : 0 ≤ (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 := by positivity
          have habs : |(q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 - 1| ≤ L := by
            rw [abs_le]; constructor <;> linarith
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact (min_eq_left hleL).symm
      have hmul := mul_lt_mul_of_pos_left hi (show 0 < (q : ℝ) ^ 2 by positivity)
      rw [mul_div_cancel₀ _ (by positivity), hnorm_eq] at hmul
      exact hmul
  calc condAtomsMeasure p n F _
      ≤ condAtomsMeasure p n F (PairBad ∪ ⋃ i : Fin n,
          {D | 16 * (n : ℝ) < ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j)}) :=
          measure_mono hsub
    _ ≤ condAtomsMeasure p n F PairBad +
          ∑ i : Fin n, condAtomsMeasure p n F
            {D | 16 * (n : ℝ) < ∑ j ∈ Finset.univ.erase i, W (projUnit Q (D i)) (D j)} :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 4) +
          ∑ _i : Fin n, ENNReal.ofReal
            (Real.exp (-min ((n : ℝ) / 4) (3 * (n : ℝ) / (50 * Real.log (p : ℝ) ^ 2)))) :=
          add_le_add (gramSq_pairwise_tail (by omega) hq1 hqp hQ hF hpτ)
            (Finset.sum_le_sum fun i _ => hrow i)
    _ = ENNReal.ofReal (2 * Real.sqrt 5 * (n : ℝ) ^ 2 / (p : ℝ) ^ 4 +
          (n : ℝ) * Real.exp (-min ((n : ℝ) / 4) (3 * (n : ℝ) / (50 * Real.log (p : ℝ) ^ 2)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]

end OverICARecoveryThreshold
