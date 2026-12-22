/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.GramSquaredOpNorm

/-!
# Lemma 3.5: Error of the inverse Gram-squared fit

Given `f_j = h(d_j) + η_j`, `f̄ = n⁻¹ ∑ f_j`, `ξ = f - f̄ 1`, `r = q/(q-1)`, and
`δ = G_ŷ⁻¹ ξ - r ξ`, bounds `‖∑_j δ_j ŷ_j ŷ_jᵀ‖_op` by combining:
1. Deterministic matrix algebra (`inverse_gram_fit_det`) using Lemma 3.3 bounds on `E = G_ŷ - M`
   and `M⁻¹`, and
2. A two-sided row-wise Bernstein bound (`condAtomsMeasure_E_mul_h_tail`) on
   `max_i |∑_{j ≠ i} E_{ij} h(d_j)|` via `pi_bounded_bernstein` and Hölder `(4, 4, 2)`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Deterministic inverse-Gram perturbation bound -/

/-- Exact identity `δ = G_y⁻¹ ξ - r ξ = -r (M⁻¹ E ξ) + M⁻¹ E M⁻¹ E (G_y⁻¹ ξ)` for centered `ξ`
    (`∑ ξ_j = 0`) when `G_y = M + E` is invertible. -/
lemma inverse_gram_delta_identity {q n : ℕ} (hq : 2 ≤ q) {y : Fin n → Fin q → ℝ}
    (hG_invL : (gramSqMat y)⁻¹ * gramSqMat y = 1)
    (hG_invR : gramSqMat y * (gramSqMat y)⁻¹ = 1)
    {ξ : Fin n → ℝ} (hξ : ∑ i : Fin n, ξ i = 0) :
    let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    let β : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ
    let E := errE y
    let Minv := modelMInv q n
    β - r • ξ = -(r • Minv.mulVec (E.mulVec ξ)) +
      Minv.mulVec (E.mulVec (Minv.mulVec (E.mulVec β))) := by
  intro r β E Minv
  have hMξ : Minv.mulVec ξ = r • ξ := modelMInv_mulVec_centered hξ
  have hM_mul : Minv * modelM q n = 1 := modelMInv_mul_modelM hq
  have hsplit : modelM q n + E = gramSqMat y := by unfold E errE; abel
  have hGβ : (gramSqMat y).mulVec β = ξ := by
    dsimp only [β]; rw [Matrix.mulVec_mulVec, hG_invR, Matrix.one_mulVec]
  have hMβ : (modelM q n).mulVec β = ξ - E.mulVec β := by
    have h1 : (modelM q n).mulVec β + E.mulVec β = ξ := by
      rw [← Matrix.add_mulVec, hsplit, hGβ]
    ext i; have := congrFun h1 i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
  have hβ_eq : β = r • ξ - Minv.mulVec (E.mulVec β) := by
    calc β = (Minv * modelM q n).mulVec β := by rw [hM_mul, Matrix.one_mulVec]
      _ = Minv.mulVec ((modelM q n).mulVec β) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Minv.mulVec (ξ - E.mulVec β) := by rw [hMβ]
      _ = Minv.mulVec ξ - Minv.mulVec (E.mulVec β) := Matrix.mulVec_sub _ _ _
      _ = r • ξ - Minv.mulVec (E.mulVec β) := by rw [hMξ]
  have hsub1 : β - r • ξ = -Minv.mulVec (E.mulVec β) := by
    ext i; have := congrFun hβ_eq i; simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢; linarith
  rw [hsub1]
  conv_lhs => rw [hβ_eq]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
  ext i; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Deterministic bound on `‖∑_j δ_j y_j y_jᵀ‖_op` from Lemma 3.3 bounds and a row-sum bound on
    `E h`. -/
theorem inverse_gram_fit_det {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {y : Fin n → Fin q → ℝ} (hy : ∀ j, y j ∈ unitSphere q)
    {εE : ℝ} (hεE_nn : 0 ≤ εE) (hεE_le : εE ≤ 1 / 4)
    (hE_op : opNorm (errE y) ≤ εE)
    (hE_row : ∀ i : Fin n, euclidNormSq (errE y i) ≤ 16 * (n : ℝ) / (q : ℝ) ^ 2)
    (hCov : opNorm (∑ j : Fin n, rankOneMat (y j)) ≤ 32 * (n : ℝ) / (q : ℝ))
    {h η : Fin n → ℝ} {ηmax fbarMax BEh : ℝ}
    (hη_nn : 0 ≤ ηmax) (hfbar_nn : 0 ≤ fbarMax) (hBEh_nn : 0 ≤ BEh)
    (hh_le : ∀ j, |h j| ≤ 5) (hη_le : ∀ j, |η j| ≤ ηmax) (hη_fbar_le1 : ηmax + fbarMax ≤ 1)
    (hfbar_le : |(n : ℝ)⁻¹ * ∑ j : Fin n, (h j + η j)| ≤ fbarMax)
    (hEh_le : ∀ i : Fin n, |∑ j ∈ Finset.univ.erase i, errE y i j * h j| ≤ BEh) :
    let f : Fin n → ℝ := fun j => h j + η j
    let fbar : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, f j
    let ξ : Fin n → ℝ := fun j => f j - fbar
    let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    let δ : Fin n → ℝ := (gramSqMat y)⁻¹.mulVec ξ - r • ξ
    opNorm (∑ j : Fin n, δ j • rankOneMat (y j)) ≤
      (32 * (n : ℝ) / (q : ℝ)) *
        (8 * BEh + 32 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) +
          768 * ((n : ℝ) / (q : ℝ)) * εE) := by
  intro f fbar ξ r δ
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ_sum : ∑ j : Fin n, ξ j = 0 := by
    dsimp only [ξ, fbar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul, sub_self]
  obtain ⟨_, hGinvL, hGinvR, hGinv_op⟩ := gramSqMat_inv_bound hq hn (hE_op.trans hεE_le)
  have hMinv_op : opNorm (modelMInv q n) ≤ 2 := opNorm_modelMInv_le hq hn
  have hE_l1 : ∀ i : Fin n, ∑ j : Fin n, |errE y i j| ≤ 4 * (n : ℝ) / (q : ℝ) := by
    intro i
    have hcs := abs_dotProduct_le_euclidNorm_mul (fun j : Fin n => |errE y i j|) (fun _ => (1 : ℝ))
    have h1 : euclidNorm (fun _ : Fin n => (1 : ℝ)) = Real.sqrt (n : ℝ) := by
      simp [euclidNorm, euclidNormSq]
    have h2 : euclidNorm (fun j : Fin n => |errE y i j|) ≤ 4 * Real.sqrt (n : ℝ) / (q : ℝ) := by
      have hsq : euclidNorm (fun j : Fin n => |errE y i j|) ^ 2 ≤ (4 * Real.sqrt (n : ℝ) / (q : ℝ)) ^ 2 := by
        rw [euclidNorm_sq, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have heq : euclidNormSq (fun j : Fin n => |errE y i j|) = euclidNormSq (errE y i) := by
          unfold euclidNormSq; exact Finset.sum_congr rfl fun j _ => sq_abs _
        rw [heq]; linarith [hE_row i, show (4 : ℝ) ^ 2 * (n : ℝ) / (q : ℝ) ^ 2 = 16 * (n : ℝ) / (q : ℝ) ^ 2 by ring]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hdot : (fun j : Fin n => |errE y i j|) ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ j : Fin n, |errE y i j| := by
      simp [dotProduct]
    rw [hdot, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), h1] at hcs
    calc ∑ j : Fin n, |errE y i j|
        ≤ (4 * Real.sqrt (n : ℝ) / (q : ℝ)) * Real.sqrt (n : ℝ) :=
          hcs.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
      _ = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (q : ℝ) := by ring
      _ = 4 * (n : ℝ) / (q : ℝ) := by rw [Real.mul_self_sqrt (by linarith)]
  -- Sup norm of `E ξ`
  have hEξ_le : ∀ i : Fin n, |(errE y).mulVec ξ i| ≤ BEh + 4 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) := by
    intro i
    have hsplit : (errE y).mulVec ξ i =
        (∑ j ∈ Finset.univ.erase i, errE y i j * h j) +
        ∑ j : Fin n, errE y i j * (η j - fbar) := by
      have h1 : (errE y).mulVec ξ i =
          (∑ j : Fin n, errE y i j * h j) + ∑ j : Fin n, errE y i j * (η j - fbar) := by
        simp only [Matrix.mulVec, dotProduct, ξ, f, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), errE_apply_diag hy i, zero_mul, zero_add]
    rw [hsplit]
    have hrem : |∑ j : Fin n, errE y i j * (η j - fbar)| ≤
        4 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) := by
      calc |∑ j : Fin n, errE y i j * (η j - fbar)|
          ≤ ∑ j : Fin n, |errE y i j * (η j - fbar)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, |errE y i j| * (ηmax + fbarMax) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (add_le_add (hη_le j) hfbar_le)) (abs_nonneg _)
        _ = (∑ j : Fin n, |errE y i j|) * (ηmax + fbarMax) := (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * (n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) :=
            mul_le_mul_of_nonneg_right (hE_l1 i) (by linarith)
        _ = 4 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) := by ring
    exact (abs_add_le _ _).trans (add_le_add (hEh_le i) hrem)
  -- `ℓ₂` bound on `ξ` and `β`
  have hξ_norm : euclidNorm ξ ≤ 6 * Real.sqrt (n : ℝ) := by
    have hsq : euclidNorm ξ ^ 2 ≤ (6 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [euclidNorm_sq, mul_pow, Real.sq_sqrt (by linarith)]
      unfold euclidNormSq
      calc ∑ j : Fin n, ξ j ^ 2
          ≤ ∑ _j : Fin n, (6 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have habs : |ξ j| ≤ 6 := by
              dsimp only [ξ, f]
              have h1 := (abs_sub (h j + η j) fbar).trans (add_le_add ((abs_add_le _ _).trans
                (add_le_add (hh_le j) (hη_le j))) hfbar_le)
              linarith
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (6 : ℝ) ^ 2 * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  set β := (gramSqMat y)⁻¹.mulVec ξ
  have hβ_norm : euclidNorm β ≤ 24 * Real.sqrt (n : ℝ) := by
    calc euclidNorm β ≤ opNorm (gramSqMat y)⁻¹ * euclidNorm ξ := euclidNorm_mulVec_le_opNorm _ _
      _ ≤ 4 * (6 * Real.sqrt (n : ℝ)) := mul_le_mul hGinv_op hξ_norm (euclidNorm_nonneg _) (by norm_num)
      _ = 24 * Real.sqrt (n : ℝ) := by ring
  set w := (modelMInv q n).mulVec ((errE y).mulVec β)
  have hw_norm : euclidNorm w ≤ 48 * εE * Real.sqrt (n : ℝ) := by
    calc euclidNorm w ≤ opNorm (modelMInv q n) * euclidNorm ((errE y).mulVec β) :=
          euclidNorm_mulVec_le_opNorm _ _
      _ ≤ 2 * (opNorm (errE y) * euclidNorm β) :=
          mul_le_mul hMinv_op (euclidNorm_mulVec_le_opNorm _ _) (euclidNorm_nonneg _) (by norm_num)
      _ ≤ 2 * (εE * (24 * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE_op hβ_norm (euclidNorm_nonneg _) hεE_nn) (by norm_num)
      _ = 48 * εE * Real.sqrt (n : ℝ) := by ring
  have hEw_le : ∀ i : Fin n, |(errE y).mulVec w i| ≤ 192 * ((n : ℝ) / (q : ℝ)) * εE := by
    intro i
    have hcs := abs_dotProduct_le_euclidNorm_mul (errE y i) w
    have hrow_n : euclidNorm (errE y i) ≤ 4 * Real.sqrt (n : ℝ) / (q : ℝ) := by
      have hsq : euclidNorm (errE y i) ^ 2 ≤ (4 * Real.sqrt (n : ℝ) / (q : ℝ)) ^ 2 := by
        rw [euclidNorm_sq, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        linarith [hE_row i, show (4 : ℝ) ^ 2 * (n : ℝ) / (q : ℝ) ^ 2 = 16 * (n : ℝ) / (q : ℝ) ^ 2 by ring]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    calc |(errE y).mulVec w i|
        ≤ euclidNorm (errE y i) * euclidNorm w := hcs
      _ ≤ (4 * Real.sqrt (n : ℝ) / (q : ℝ)) * (48 * εE * Real.sqrt (n : ℝ)) :=
          mul_le_mul hrow_n hw_norm (euclidNorm_nonneg _) (by positivity)
      _ = 192 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) / (q : ℝ)) * εE := by ring
      _ = 192 * ((n : ℝ) / (q : ℝ)) * εE := by rw [Real.mul_self_sqrt (by linarith)]
  -- Sup norm of `δ` via `inverse_gram_delta_identity`
  have hMinv_inf : ∀ (z : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ j, |z j| ≤ B) →
      ∀ i : Fin n, |(modelMInv q n).mulVec z i| ≤ 4 * B := by
    intro z B hB hz i
    calc |(modelMInv q n).mulVec z i|
        = |∑ j : Fin n, modelMInv q n i j * z j| := rfl
      _ ≤ ∑ j : Fin n, |modelMInv q n i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, |modelMInv q n i j| * B :=
          Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = (∑ j : Fin n, |modelMInv q n i j|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * B := mul_le_mul_of_nonneg_right (modelMInv_row_abs_sum_le hq i) hB
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr_le2 : r ≤ 2 := by dsimp only [r]; rw [div_le_iff₀ (by linarith)]; linarith
  have hδ_le : ∀ i : Fin n, |δ i| ≤
      8 * BEh + 32 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) + 768 * ((n : ℝ) / (q : ℝ)) * εE := by
    intro i
    have hid := congrFun (inverse_gram_delta_identity hq hGinvL hGinvR hξ_sum) i
    change δ i = -(r * (modelMInv q n).mulVec ((errE y).mulVec ξ) i) + (modelMInv q n).mulVec ((errE y).mulVec w) i at hid
    rw [hid]
    have h1 := hMinv_inf ((errE y).mulVec ξ) (BEh + 4 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax))
      (by positivity) hEξ_le i
    have h2 := hMinv_inf ((errE y).mulVec w) (192 * ((n : ℝ) / (q : ℝ)) * εE)
      (by positivity) hEw_le i
    have ht1 : |-(r * (modelMInv q n).mulVec ((errE y).mulVec ξ) i)| ≤
        8 * (BEh + 4 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax)) := by
      rw [abs_neg, abs_mul, abs_of_nonneg hr_nn]
      exact (mul_le_mul hr_le2 h1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  set Bδ : ℝ := 8 * BEh + 32 * ((n : ℝ) / (q : ℝ)) * (ηmax + fbarMax) + 768 * ((n : ℝ) / (q : ℝ)) * εE
  have hBδ_nn : 0 ≤ Bδ := by dsimp only [Bδ]; positivity
  calc opNorm (∑ j : Fin n, δ j • rankOneMat (y j))
      ≤ Bδ * opNorm (∑ j : Fin n, rankOneMat (y j)) := opNorm_weighted_rankOne_le hq0 y δ hBδ_nn hδ_le
    _ ≤ Bδ * (32 * (n : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hCov hBδ_nn
    _ = (32 * (n : ℝ) / (q : ℝ)) * Bδ := mul_comm _ _

/-! ## 2. Row-wise Bernstein bound on `max_i |∑_{j ≠ i} E_{ij} h(d_j)|` -/

/-- Row-wise concentration of `∑_{j ≠ i} E_{ij} h(d_j)` over `Vgood`:
    if `∫ h⁴ ∂cond ≤ H4`, `cond(|h| > 5) ≤ ph5`, and every `v ∈ Vgood` satisfies
    `|∫ ((v·ŷ)² - 1/q) h ∂cond| ≤ μeh`, then on the event
    `{∀ i, ŷ_i ∈ Vgood ∧ |h(d_i)| ≤ 5} ∩ {∀ i ≠ j, q (ŷ_i · ŷ_j)² ≤ 10 log p}`,
    `max_i |∑_{j ≠ i} E_{ij} h(d_j)|` exceeds
    `n * (μeh + (4 / q) * H4^{1/4} * √(ph5 + 2 √5 / p⁴)) + 400 log p * √(n log p) / q`
    with probability at most `2 n exp(-min(16 log p, 2 √(n log p)))`. -/
theorem condAtomsMeasure_E_mul_h_tail {p q n : ℕ} (hp : 64 ≤ p) (hq : 2 ≤ q) (hqp : q ≤ p)
    (hn : 2 ≤ n) {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    {h : (Fin p → ℝ) → ℝ} (hh_meas : Measurable h)
    {H4 ph5 μeh : ℝ} (hH4 : 0 ≤ H4) (hph5 : 0 ≤ ph5) (hμeh : 0 ≤ μeh)
    (hh4_int : Integrable (fun d => h d ^ 4) (condSphereMeasure p F))
    (hh4_le : ∫ d, h d ^ 4 ∂(condSphereMeasure p F) ≤ H4)
    (hh5_tail : condSphereMeasure p F {d | 5 < |h d|} ≤ ENNReal.ofReal ph5)
    (Vgood : Set (Fin q → ℝ))
    (hmean_v : ∀ v ∈ Vgood,
      |∫ d, ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * h d ∂(condSphereMeasure p F)| ≤ μeh) :
    let L : ℝ := Real.log (p : ℝ)
    let BEh : ℝ := (n : ℝ) * (μeh + (4 / (q : ℝ)) * H4 ^ (1 / 4 : ℝ) *
        Real.sqrt (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) +
      400 * L * Real.sqrt ((n : ℝ) * L) / (q : ℝ)
    condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          (∀ j : Fin n, projUnit Q (D j) ∈ Vgood ∧ |h (D j)| ≤ 5) ∧
          (∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 ≤ 10 * L) ∧
          ∃ i : Fin n, BEh < |∑ j ∈ Finset.univ.erase i,
            errE (fun r => projUnit Q (D r)) i j * h (D j)|} ≤
      ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-min (16 * L) (2 * Real.sqrt ((n : ℝ) * L)))) := by
  intro L BEh
  have hp0 : 0 < p := by omega
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL_gt1 : (1 : ℝ) < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hL_pos : 0 < L := by linarith
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hproj_meas : Measurable (projUnit Q) :=
    (sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ).measurable
  -- Truncated variable `Z(v, d) = ((v·ŷ)² - 1/q) * h(d)` on `{|h| ≤ 5 ∧ q(v·ŷ)² ≤ 10 L}` else `0`
  let Z : (Fin q → ℝ) → (Fin p → ℝ) → ℝ := fun v d =>
    if |h d| ≤ 5 ∧ (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 10 * L then
      ((v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)) * h d
    else 0
  let Bz : ℝ := 50 * L / (q : ℝ)
  have hBz_pos : 0 < Bz := by dsimp only [Bz]; positivity
  have hZ_abs : ∀ v d, |Z v d| ≤ Bz := fun v d => by
    dsimp only [Z, Bz]
    split_ifs with hc
    · rw [abs_mul]
      have h1 : |(v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)| ≤ 10 * L / (q : ℝ) := by
        have hle : (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 10 * L / (q : ℝ) := by
          rw [le_div_iff₀ (by linarith), mul_comm]; exact hc.2
        have h1q : 1 / (q : ℝ) ≤ 10 * L / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        rw [abs_le]; constructor <;> linarith [sq_nonneg (v ⬝ᵥ projUnit Q d), show (0 : ℝ) ≤ 1 / q by positivity]
      calc |(v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)| * |h d|
          ≤ (10 * L / (q : ℝ)) * 5 := mul_le_mul h1 hc.1 (abs_nonneg _) (by positivity)
        _ = 50 * L / (q : ℝ) := by ring
    · simp; positivity
  let dev : ℝ := 400 * L * Real.sqrt ((n : ℝ) * L) / (q : ℝ)
  have hdev_pos : 0 < dev := by dsimp only [dev]; positivity
  -- Single-row bound for fixed `i : Fin n`
  have hrow : ∀ i : Fin n,
      condAtomsMeasure p n F
        {D : Fin n → Fin p → ℝ |
          projUnit Q (D i) ∈ Vgood ∧
          BEh < |∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j)|} ≤
      ENNReal.ofReal (2 * Real.exp (-min (16 * L) (2 * Real.sqrt ((n : ℝ) * L)))) := by
    intro i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    let e := piDropCoordEquiv (α := Fin p → ℝ) i
    have hmp := piDropCoordEquiv_measurePreserving (condSphereMeasure p F) i
    -- Drop `Vgood` measurability issue by taking the measurable superset `{D | dev ≤ |∑ (Z - m)|}` inside each `d₁ ∈ Vgood` slice!
    -- Specifically, define a measurable set `Sset` using `d₁`-independent condition or `Vgood` indicator on `Sset`:
    -- Wait: `Vgood` is NOT assumed measurable, so we instead bound on `{D | ∃ ...}` using a measurable set `Sgood` that checks the integral bound!
    let GoodRow : Set ((Fin p → ℝ) × (Fin m → Fin p → ℝ)) :=
      {x | dev < |∑ j : Fin m, (Z (projUnit Q x.1) (x.2 j) -
        ∫ d, Z (projUnit Q x.1) d ∂(condSphereMeasure p F))|}
    -- First show for EVERY `d₁` with `projUnit Q d₁ ∈ Vgood`, the mean `|∫ Z|` is bounded!
    have hmean_Z : ∀ d₁ : Fin p → ℝ, projUnit Q d₁ ∈ Vgood →
        |∫ d, Z (projUnit Q d₁) d ∂(condSphereMeasure p F)| ≤
          μeh + (4 / (q : ℝ)) * H4 ^ (1 / 4 : ℝ) *
            Real.sqrt (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
      intro d₁ hv_good
      set v : Fin q → ℝ := projUnit Q d₁
      have hv : v ∈ unitSphere q := projUnit_mem_unitSphere hq0 Q d₁
      set ev : (Fin p → ℝ) → ℝ := fun d => (v ⬝ᵥ projUnit Q d) ^ 2 - 1 / (q : ℝ)
      have hev_meas : Measurable ev :=
        (((continuous_const.dotProduct continuous_id).measurable.comp hproj_meas).pow_const 2).sub
          measurable_const
      set Tset : Set (Fin p → ℝ) :=
        {d | 5 < |h d| ∨ 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2}
      have hTset_meas : MeasurableSet Tset :=
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hh_meas)).union
          (measurableSet_lt measurable_const
            (measurable_const.mul (((continuous_const.dotProduct continuous_id).measurable.comp
              hproj_meas).pow_const 2)))
      have hZ_meas : Measurable (Z v) := by
        have hcond : MeasurableSet {d : Fin p → ℝ |
            |h d| ≤ 5 ∧ (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 10 * L} :=
          (measurableSet_le (continuous_abs.measurable.comp hh_meas) measurable_const).inter
            (measurableSet_le (measurable_const.mul
              (((continuous_const.dotProduct continuous_id).measurable.comp hproj_meas).pow_const 2))
              measurable_const)
        exact (hev_meas.mul hh_meas).ite hcond measurable_const
      have hZ_int : Integrable (Z v) (condSphereMeasure p F) :=
        (integrable_const Bz).mono' hZ_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hZ_abs v d)
      obtain ⟨hev4_int_u, hev4_le_u⟩ := projUnit_centered_fourth_moment hq hqp hQ hv
      have hev4_int_c : Integrable (fun d => ev d ^ 4) (condSphereMeasure p F) :=
        integrable_condSphereMeasure_of_integrable hpτ hev4_int_u
      have hev4_le_c : (∫ d, ev d ^ 4 ∂(condSphereMeasure p F)) ≤ 120 / (q : ℝ) ^ 4 := by
        calc ∫ d, ev d ^ 4 ∂(condSphereMeasure p F)
            ≤ 2 * ∫ d, ev d ^ 4 ∂(sphereMeasure p) :=
              integral_condSphereMeasure_le_two_mul hF hpτ (fun _ _ => by positivity)
                (fun _ _ => le_rfl) (fun _ => by positivity) hev4_int_u
          _ ≤ 2 * (60 / (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hev4_le_u (by norm_num)
          _ = 120 / (q : ℝ) ^ 4 := by ring
      have hevh_int : Integrable (fun d => ev d * h d) (condSphereMeasure p F) :=
        integrable_mul_of_sq hev_meas.aestronglyMeasurable hh_meas.aestronglyMeasurable
          (integrable_sq_of_pow_four hev_meas.aestronglyMeasurable hev4_int_c)
          (integrable_sq_of_pow_four hh_meas.aestronglyMeasurable hh4_int)
      have hdiff_le : ∀ d, |Z v d - ev d * h d| ≤ |ev d * h d * Tset.indicator (fun _ => (1 : ℝ)) d| := by
        intro d
        dsimp only [Z, ev]
        by_cases hc : |h d| ≤ 5 ∧ (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 10 * L
        · rw [if_pos hc, sub_self, abs_zero]; exact abs_nonneg _
        · have hdT : d ∈ Tset := by
            simp only [Tset, Set.mem_ofPred_eq]; rw [not_and_or] at hc
            exact hc.imp not_le.mp not_le.mp
          rw [if_neg hc, zero_sub, abs_neg, Set.indicator_of_mem hdT, mul_one]
      have hTset_meas_le : (condSphereMeasure p F Tset).toReal ≤
          ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4 := by
        have hsubT : Tset = {d | 5 < |h d|} ∪ {d | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2} := rfl
        have htail2 : condSphereMeasure p F {d | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2} ≤
            ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
          have h1 := condSphereMeasure_le_two_mul hF hpτ
            {d | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2}
          have hmpQ := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
          have hsub_ge : {d : Fin p → ℝ | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2} ⊆
              projUnit Q ⁻¹' {y : Fin q → ℝ | 10 * L ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} :=
            fun d hd => le_of_lt (show 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2 from hd)
          have hAq_meas : MeasurableSet {y : Fin q → ℝ | 10 * L ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} :=
            measurableSet_le measurable_const
              (measurable_const.mul (((continuous_const.dotProduct continuous_id).pow 2).measurable))
          have h2 : sphereMeasure p {d | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2} ≤
              sphereMeasure q {y | 10 * L ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} := by
            rw [← hmpQ.measure_preimage hAq_meas.nullMeasurableSet]; exact measure_mono hsub_ge
          have ht := spherical_coord_sq_tail hq0 hv (t := 10 * L) (by positivity)
          have hexp : Real.exp (-2 * (10 * L) / 5) = ((p : ℝ) ^ 4)⁻¹ := by
            dsimp only [L]
            rw [show -2 * (10 * Real.log (p : ℝ)) / 5 = -((4 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
          rw [hexp] at ht
          calc condSphereMeasure p F {d | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2}
              ≤ 2 * sphereMeasure q {y | 10 * L ≤ (q : ℝ) * (v ⬝ᵥ y) ^ 2} :=
                h1.trans (mul_le_mul_right h2 2)
            _ ≤ 2 * ENNReal.ofReal (Real.sqrt 5 * ((p : ℝ) ^ 4)⁻¹) := mul_le_mul_right ht 2
            _ = ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
                rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
        have hunion : condSphereMeasure p F Tset ≤
            ENNReal.ofReal (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
          rw [hsubT]
          calc condSphereMeasure p F _
              ≤ condSphereMeasure p F {d | 5 < |h d|} +
                  condSphereMeasure p F {d | 10 * L < (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2} :=
                measure_union_le _ _
            _ ≤ ENNReal.ofReal ph5 + ENNReal.ofReal (2 * Real.sqrt 5 / (p : ℝ) ^ 4) :=
                add_le_add hh5_tail htail2
            _ = ENNReal.ofReal (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
                rw [← ENNReal.ofReal_add hph5 (by positivity)]
        calc (condSphereMeasure p F Tset).toReal
            ≤ (ENNReal.ofReal (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion
          _ = ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4 := ENNReal.toReal_ofReal (by positivity)
      have hind2_int : Integrable (fun d => (Tset.indicator (fun _ => (1 : ℝ)) d) ^ 2)
          (condSphereMeasure p F) := by
        have heq : (fun d : Fin p → ℝ => (Tset.indicator (fun _ => (1 : ℝ)) d) ^ 2) =
            Tset.indicator (fun _ => (1 : ℝ)) := by funext d; by_cases hd : d ∈ Tset <;> simp [hd]
        rw [heq]; exact (integrable_const (1 : ℝ)).indicator hTset_meas
      have hind2_eq : (∫ d, (Tset.indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(condSphereMeasure p F)) =
          (condSphereMeasure p F Tset).toReal := by
        have heq : (fun d : Fin p → ℝ => (Tset.indicator (fun _ => (1 : ℝ)) d) ^ 2) =
            Tset.indicator (fun _ => (1 : ℝ)) := by funext d; by_cases hd : d ∈ Tset <;> simp [hd]
        rw [heq, integral_indicator_const _ hTset_meas, smul_eq_mul, mul_one, Measure.real]
      have hhold := integral_abs_mul_three_le_holder442 (μ := condSphereMeasure p F)
        hev_meas.aestronglyMeasurable hh_meas.aestronglyMeasurable
        (measurable_const.indicator hTset_meas).aestronglyMeasurable hev4_int_c hh4_int hind2_int
      have hdiff_int : Integrable (fun d => |ev d * h d * Tset.indicator (fun _ => (1 : ℝ)) d|)
          (condSphereMeasure p F) := by
        have h1 : Integrable (fun d => |ev d * h d| * |Tset.indicator (fun _ => (1 : ℝ)) d|)
            (condSphereMeasure p F) :=
          integrable_mul_of_sq
            (continuous_abs.measurable.comp (hev_meas.mul hh_meas)).aestronglyMeasurable
            (continuous_abs.measurable.comp
              ((measurable_const (a := (1 : ℝ))).indicator hTset_meas)).aestronglyMeasurable
            (by
              have hsq := integrable_mul_of_sq (hev_meas.pow_const 2).aestronglyMeasurable
                (hh_meas.pow_const 2).aestronglyMeasurable
                (by convert hev4_int_c using 1; funext d; ring)
                (by convert hh4_int using 1; funext d; ring)
              convert hsq using 1; funext d; rw [sq_abs, mul_pow])
            (by convert hind2_int using 1; funext d; exact sq_abs _)
        exact h1.congr (Filter.Eventually.of_forall fun d => (abs_mul _ _).symm)
      have h120_rpow : (120 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) := by
        have hle : 120 / (q : ℝ) ^ 4 ≤ (4 / (q : ℝ)) ^ 4 := by
          rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        calc (120 / (q : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ ((4 / (q : ℝ)) ^ 4) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle (by norm_num)
          _ = 4 / (q : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hshift_bd : |(∫ d, Z v d ∂(condSphereMeasure p F)) -
          ∫ d, ev d * h d ∂(condSphereMeasure p F)| ≤
          (4 / (q : ℝ)) * H4 ^ (1 / 4 : ℝ) * Real.sqrt (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
        rw [← integral_sub hZ_int hevh_int]
        calc |∫ d, (Z v d - ev d * h d) ∂(condSphereMeasure p F)|
            ≤ ∫ d, |Z v d - ev d * h d| ∂(condSphereMeasure p F) := abs_integral_le_integral_abs
          _ ≤ ∫ d, |ev d * h d * Tset.indicator (fun _ => (1 : ℝ)) d| ∂(condSphereMeasure p F) :=
              integral_mono (hZ_int.sub hevh_int).abs hdiff_int hdiff_le
          _ ≤ (∫ d, ev d ^ 4 ∂(condSphereMeasure p F)) ^ (1 / 4 : ℝ) *
                (∫ d, h d ^ 4 ∂(condSphereMeasure p F)) ^ (1 / 4 : ℝ) *
                (∫ d, (Tset.indicator (fun _ => (1 : ℝ)) d) ^ 2 ∂(condSphereMeasure p F)) ^ (1 / 2 : ℝ) :=
              hhold
          _ ≤ (4 / (q : ℝ)) * H4 ^ (1 / 4 : ℝ) * Real.sqrt (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
              rw [hind2_eq, ← Real.sqrt_eq_rpow]
              have hA : (∫ d, ev d ^ 4 ∂(condSphereMeasure p F)) ^ (1 / 4 : ℝ) ≤ 4 / (q : ℝ) :=
                (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hev4_le_c (by norm_num)).trans h120_rpow
              have hB : (∫ d, h d ^ 4 ∂(condSphereMeasure p F)) ^ (1 / 4 : ℝ) ≤ H4 ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hh4_le (by norm_num)
              have hC : Real.sqrt (condSphereMeasure p F Tset).toReal ≤
                  Real.sqrt (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := Real.sqrt_le_sqrt hTset_meas_le
              exact mul_le_mul (mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
                (by positivity)) hC (Real.sqrt_nonneg _) (by positivity)
      have htri := abs_sub_abs_le_abs_sub (∫ d, Z v d ∂(condSphereMeasure p F))
        (∫ d, ev d * h d ∂(condSphereMeasure p F))
      linarith [hmean_v v hv_good]
    -- Show `{D | projUnit Q (D i) ∈ Vgood ∧ BEh < |∑_{j≠i} Z|}` is contained in `e ⁻¹' GoodRow`
    have hsub_good : {D : Fin (m + 1) → Fin p → ℝ |
        projUnit Q (D i) ∈ Vgood ∧
        BEh < |∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j)|} ⊆ e ⁻¹' GoodRow := by
      intro D ⟨hv_good, hgt⟩
      change dev < |∑ j : Fin m, (Z (projUnit Q (D i)) (D (i.succAbove j)) -
        ∫ d, Z (projUnit Q (D i)) d ∂(condSphereMeasure p F))|
      have hsum_eq : ∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j) =
          ∑ j : Fin m, Z (projUnit Q (D i)) (D (i.succAbove j)) := by
        refine (Finset.sum_bij (fun (j : Fin m) _ => i.succAbove j)
          (fun j _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
          (fun k hk => by
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
            exact ⟨j, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hsum_eq] at hgt
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htri := abs_sub_abs_le_abs_sub (∑ j : Fin m, Z (projUnit Q (D i)) (D (i.succAbove j)))
        ((m : ℝ) * ∫ d, Z (projUnit Q (D i)) d ∂(condSphereMeasure p F))
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hm_bd : |(m : ℝ) * ∫ d, Z (projUnit Q (D i)) d ∂(condSphereMeasure p F)| ≤
          ((m + 1 : ℕ) : ℝ) * (μeh + (4 / (q : ℝ)) * H4 ^ (1 / 4 : ℝ) *
            Real.sqrt (ph5 + 2 * Real.sqrt 5 / (p : ℝ) ^ 4)) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact mul_le_mul hm_le (hmean_Z (D i) hv_good) (abs_nonneg _) (by positivity)
      dsimp only [BEh, dev] at hgt ⊢
      linarith
    -- Check `GoodRow` is measurable!
    have hZ_joint_meas : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) => Z (projUnit Q x.1) x.2) := by
      have hm1 : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) => projUnit Q x.1) :=
        hproj_meas.comp measurable_fst
      have hm2 : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) => projUnit Q x.2) :=
        hproj_meas.comp measurable_snd
      have hdot : Measurable (fun x : (Fin p → ℝ) × (Fin p → ℝ) =>
          (projUnit Q x.1 ⬝ᵥ projUnit Q x.2) ^ 2) :=
        (Finset.measurable_sum _ fun r _ =>
          ((measurable_pi_apply r).comp hm1).mul ((measurable_pi_apply r).comp hm2)).pow_const 2
      have hcond : MeasurableSet {x : (Fin p → ℝ) × (Fin p → ℝ) |
          |h x.2| ≤ 5 ∧ (q : ℝ) * (projUnit Q x.1 ⬝ᵥ projUnit Q x.2) ^ 2 ≤ 10 * L} :=
        (measurableSet_le (continuous_abs.measurable.comp (hh_meas.comp measurable_snd)) measurable_const).inter
          (measurableSet_le (measurable_const.mul hdot) measurable_const)
      exact ((hdot.sub measurable_const).mul (hh_meas.comp measurable_snd)).ite hcond measurable_const
    have hmean_meas : Measurable (fun d₁ : Fin p → ℝ =>
        ∫ d₂, Z (projUnit Q d₁) d₂ ∂(condSphereMeasure p F)) :=
      hZ_joint_meas.stronglyMeasurable.integral_prod_right.measurable
    have hGoodRow_meas : MeasurableSet GoodRow := by
      refine measurableSet_lt measurable_const ?_
      refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ => ?_)
      exact (hZ_joint_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).sub
        (hmean_meas.comp measurable_fst)
    -- Bound every `d₁`-slice of `GoodRow` via two-sided `pi_bounded_bernstein`
    have hslice : ∀ d₁ : Fin p → ℝ,
        condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' GoodRow) ≤
          ENNReal.ofReal (2 * Real.exp (-min (16 * L) (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L)))) := by
      intro d₁
      set v : Fin q → ℝ := projUnit Q d₁
      have hZv_meas : Measurable (Z v) := hZ_joint_meas.comp (measurable_const.prodMk measurable_id)
      have hmean_abs : |∫ d, Z v d ∂(condSphereMeasure p F)| ≤ Bz := by
        calc |∫ d, Z v d ∂(condSphereMeasure p F)|
            ≤ ∫ d, |Z v d| ∂(condSphereMeasure p F) := abs_integral_le_integral_abs
          _ ≤ ∫ _d, Bz ∂(condSphereMeasure p F) :=
              integral_mono ((integrable_const Bz).mono' hZv_meas.aestronglyMeasurable
                (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hZ_abs v d)).abs
                (integrable_const Bz) (hZ_abs v)
          _ = Bz := by rw [integral_const, probReal_univ, one_smul]
      have hvar_bd : ∀ sgn : ℝ, |sgn| = 1 →
          ∫ d, (sgn * Z v d - ∫ y, sgn * Z v y ∂(condSphereMeasure p F)) ^ 2
            ∂(condSphereMeasure p F) ≤ Bz ^ 2 := by
        intro sgn hsgn
        have hZ_int : Integrable (fun d => sgn * Z v d) (condSphereMeasure p F) :=
          (integrable_const Bz).mono' (measurable_const.mul hZv_meas).aestronglyMeasurable
            (Filter.Eventually.of_forall fun d => by
              rw [Real.norm_eq_abs, abs_mul, hsgn, one_mul]; exact hZ_abs v d)
        have hZ2_int : Integrable (fun d => (sgn * Z v d) ^ 2) (condSphereMeasure p F) :=
          (integrable_const (Bz ^ 2)).mono' ((measurable_const.mul hZv_meas).pow_const 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun d => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul, hsgn, one_mul]
              exact pow_le_pow_left₀ (abs_nonneg _) (hZ_abs v d) 2)
        set μs := ∫ y, sgn * Z v y ∂(condSphereMeasure p F)
        have heq : (fun d => (sgn * Z v d - μs) ^ 2) =
            fun d => ((sgn * Z v d) ^ 2 + (-2 * μs) * (sgn * Z v d)) + μs ^ 2 := by funext d; ring
        have h12 : Integrable (fun d => (sgn * Z v d) ^ 2 + (-2 * μs) * (sgn * Z v d))
            (condSphereMeasure p F) := hZ2_int.add (hZ_int.const_mul _)
        rw [heq, integral_add h12 (integrable_const _), integral_add hZ2_int (hZ_int.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        have h2 : (∫ d, (sgn * Z v d) ^ 2 ∂(condSphereMeasure p F)) ≤ Bz ^ 2 := by
          calc ∫ d, (sgn * Z v d) ^ 2 ∂(condSphereMeasure p F)
              ≤ ∫ _d, Bz ^ 2 ∂(condSphereMeasure p F) :=
                integral_mono hZ2_int (integrable_const _) fun d => by
                  rw [← sq_abs, abs_mul, hsgn, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_abs v d) 2
            _ = Bz ^ 2 := by rw [integral_const, probReal_univ, one_smul]
        nlinarith [sq_nonneg μs]
      have hbern_side : ∀ sgn : ℝ, |sgn| = 1 →
          condAtomsMeasure p m F {D : Fin m → Fin p → ℝ |
            dev ≤ ∑ j : Fin m, (sgn * Z v (D j) - ∫ y, sgn * Z v y ∂(condSphereMeasure p F))} ≤
          ENNReal.ofReal (Real.exp (-min (16 * L) (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L)))) := by
        intro sgn hsgn
        have hb := pi_bounded_bernstein (ν := condSphereMeasure p F) (n := m) hm1
          (X := fun d => sgn * Z v d) (measurable_const.mul hZv_meas)
          (Mbd := Bz) (B := 2 * Bz) (v2 := Bz ^ 2) (t := dev)
          (by positivity) (by positivity) hdev_pos
          (fun d => by rw [abs_mul, hsgn, one_mul]; exact hZ_abs v d)
          (fun d => by
            have h1 : |sgn * Z v d| ≤ Bz := by rw [abs_mul, hsgn, one_mul]; exact hZ_abs v d
            have h2 : |∫ y, sgn * Z v y ∂(condSphereMeasure p F)| ≤ Bz := by
              rw [integral_const_mul, abs_mul, hsgn, one_mul]; exact hmean_abs
            linarith [(abs_le.mp h1).2, (abs_le.mp h2).1])
          (hvar_bd sgn hsgn)
        refine hb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_)))
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h1 : 16 * L ≤ dev ^ 2 / (4 * (m : ℝ) * Bz ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          dsimp only [dev, Bz]
          have hqne : (q : ℝ) ≠ 0 := by linarith
          have hsq : (400 * L * Real.sqrt (((m + 1 : ℕ) : ℝ) * L) / (q : ℝ)) ^ 2 =
              160000 * L ^ 3 * ((m + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hsq]
          have hrhs : 16 * L * (4 * (m : ℝ) * (50 * L / (q : ℝ)) ^ 2) =
              160000 * L ^ 3 * (m : ℝ) / (q : ℝ) ^ 2 := by ring
          rw [hrhs]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_le (by positivity)) (by positivity)
        have h2 : 2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L) ≤ dev / (2 * (2 * Bz)) := by
          dsimp only [dev, Bz]
          have hqne : (q : ℝ) ≠ 0 := by linarith
          have hLne : L ≠ 0 := ne_of_gt hL_pos
          have heq : 400 * L * Real.sqrt (((m + 1 : ℕ) : ℝ) * L) / (q : ℝ) / (2 * (2 * (50 * L / (q : ℝ)))) =
              2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L) := by
            field_simp [hqne, hLne]; ring
          linarith
        exact le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) h2)
      have hsub_two : Prod.mk d₁ ⁻¹' GoodRow ⊆
          {D : Fin m → Fin p → ℝ | dev ≤ ∑ j : Fin m, (1 * Z v (D j) - ∫ y, 1 * Z v y ∂(condSphereMeasure p F))} ∪
          {D : Fin m → Fin p → ℝ | dev ≤ ∑ j : Fin m, ((-1) * Z v (D j) - ∫ y, (-1) * Z v y ∂(condSphereMeasure p F))} := by
        intro D hD
        have hD' : dev < |∑ j : Fin m, (Z v (D j) - ∫ y, Z v y ∂(condSphereMeasure p F))| := hD
        rcases le_abs.mp hD'.le with hpos | hneg
        · refine Or.inl ?_
          simpa using hpos
        · refine Or.inr ?_
          change dev ≤ ∑ j : Fin m, ((-1) * Z v (D j) - ∫ y, (-1) * Z v y ∂(condSphereMeasure p F))
          have hrew : ∑ j : Fin m, ((-1) * Z v (D j) - ∫ y, (-1) * Z v y ∂(condSphereMeasure p F)) =
              -(∑ j : Fin m, (Z v (D j) - ∫ y, Z v y ∂(condSphereMeasure p F))) := by
            simp only [neg_one_mul, integral_neg, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrew]; exact hneg
      calc condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' GoodRow)
          ≤ condAtomsMeasure p m F _ + condAtomsMeasure p m F _ :=
            (measure_mono hsub_two).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (Real.exp (-min (16 * L) (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L)))) +
              ENNReal.ofReal (Real.exp (-min (16 * L) (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L)))) :=
            add_le_add (hbern_side 1 (by norm_num)) (hbern_side (-1) (by norm_num))
        _ = ENNReal.ofReal (2 * Real.exp (-min (16 * L) (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L)))) := by
            rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; congr 1; ring
    have : IsProbabilityMeasure (condAtomsMeasure p m F) := by
      unfold condAtomsMeasure; infer_instance
    calc condAtomsMeasure p (m + 1) F _
        ≤ condAtomsMeasure p (m + 1) F (e ⁻¹' GoodRow) := measure_mono hsub_good
      _ = ((condSphereMeasure p F).prod (condAtomsMeasure p m F)) GoodRow :=
          hmp.measure_preimage hGoodRow_meas.nullMeasurableSet
      _ = ∫⁻ d₁, condAtomsMeasure p m F (Prod.mk d₁ ⁻¹' GoodRow) ∂(condSphereMeasure p F) :=
          Measure.prod_apply hGoodRow_meas
      _ ≤ ∫⁻ _d₁, ENNReal.ofReal (2 * Real.exp (-min (16 * L) (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * L))))
            ∂(condSphereMeasure p F) := lintegral_mono hslice
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  -- On the untruncated event, `errE i j * h(D j) = Z(ŷ_i, D j)` for all `j ≠ i`
  have hsub : {D : Fin n → Fin p → ℝ |
      (∀ j : Fin n, projUnit Q (D j) ∈ Vgood ∧ |h (D j)| ≤ 5) ∧
      (∀ i j : Fin n, i ≠ j → (q : ℝ) * (projUnit Q (D i) ⬝ᵥ projUnit Q (D j)) ^ 2 ≤ 10 * L) ∧
      ∃ i : Fin n, BEh < |∑ j ∈ Finset.univ.erase i,
        errE (fun r => projUnit Q (D r)) i j * h (D j)|} ⊆
      ⋃ i : Fin n, {D : Fin n → Fin p → ℝ |
        projUnit Q (D i) ∈ Vgood ∧
        BEh < |∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j)|} := by
    intro D ⟨hV, hpair, i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, (hV i).1, ?_⟩
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j) =
        ∑ j ∈ Finset.univ.erase i, errE (fun r => projUnit Q (D r)) i j * h (D j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [errE_apply_offdiag _ hij]
      dsimp only [Z]
      rw [if_pos ⟨(hV j).2, hpair i j hij⟩]
    rwa [hsum_eq]
  calc condAtomsMeasure p n F _
      ≤ condAtomsMeasure p n F (⋃ i : Fin n, {D | projUnit Q (D i) ∈ Vgood ∧
          BEh < |∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j)|}) := measure_mono hsub
    _ ≤ ∑ i : Fin n, condAtomsMeasure p n F {D | projUnit Q (D i) ∈ Vgood ∧
          BEh < |∑ j ∈ Finset.univ.erase i, Z (projUnit Q (D i)) (D j)|} :=
          measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * Real.exp (-min (16 * L) (2 * Real.sqrt ((n : ℝ) * L)))) :=
          Finset.sum_le_sum fun i _ => hrow i
    _ = ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-min (16 * L) (2 * Real.sqrt ((n : ℝ) * L)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; ring

end OverICARecoveryThreshold
