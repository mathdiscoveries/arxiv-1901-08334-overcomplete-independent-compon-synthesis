/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Instances.Matrix
public import OverICARecoveryThreshold.DualCertificate
public import OverICARecoveryThreshold.Concentration

/-!
# Measurable Orthogonal Complements, Dual Basis Bounds, and Subset-Split Conditioning

Provides the shared deterministic and measure-theoretic plumbing for Sections 4 and 5:
1. `dualBasisRows` and `topProjMat` are measurable formulas for `B_+ = (D_+ D_+ᵀ)⁻¹ D_+`
   and `P_top = D_+ᵀ (D_+ D_+ᵀ)⁻¹ D_+`. Invertibility of the Gram matrix gives biorthogonality.
   If `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`, the weighted sum of squared dual coordinates is at most
   `(4/3) ‖P_top v‖₂²` for weights at most one. `BulkBridge` uses this for score gaps
   in `[0,c_*]` with `c_* > 0`.
2. When `m + q = p` and the top Gram matrix is invertible, `orthComplementCols`
   applies deterministic measurable Gram–Schmidt to the columns of
   `P_⊥ = I_p - P_top`, yielding a measurable `Q_⊥ : Matrix (Fin p) (Fin q) ℝ` with
   `Q_⊥ᵀ Q_⊥ = I_q`, `Q_⊥ Q_⊥ᵀ = P_⊥`, `Q_⊥ᵀ d_i = 0` on `I_+`, and `ker(Q_⊥ᵀ) = span(I_+)`.
3. `splitCoordsEquiv` and `atomsMeasure_split_subset_le`: exact measure-preserving splitting
   of `atomsMeasure p k` along a deterministic subset `S : Finset (Fin k)`, turning
   conditioning on `(I_+, D_+)` into a finite sum over `S` of `condAtomsMeasure p n F`
   slice bounds with zero disintegration overhead.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Measurable matrix inverse, dual basis, and `P_top` -/

lemma matrix_inv_measurable {n : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) := by
  have hrew : (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) =
      fun A => (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hrew]
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hdet : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) :=
    continuous_id.matrix_det
  have hadj : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.adjugate i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)
  exact hdet.measurable.inv.mul hadj.measurable

/-- Row matrix `D_+ ∈ ℝ^{m × p}` formed from `m` vectors in `ℝ^p`. -/
def rowsMat {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of Dpos

/-- Gram matrix `D_+ D_+ᵀ ∈ ℝ^{m × m}`. -/
def gramMat {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  rowsMat Dpos * (rowsMat Dpos)ᵀ

/-- `B_+ = (D_+ D_+ᵀ)⁻¹ D_+` gives dual rows when the Gram matrix is invertible. -/
noncomputable def dualBasisRows {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) : Fin m → Fin p → ℝ :=
  fun a r => ((gramMat Dpos)⁻¹ * rowsMat Dpos) a r

/-- `P_top = D_+ᵀ (D_+ D_+ᵀ)⁻¹ D_+` projects orthogonally onto `span(D_+)`
    when the Gram matrix is invertible. -/
noncomputable def topProjMat {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (rowsMat Dpos)ᵀ * (gramMat Dpos)⁻¹ * rowsMat Dpos

/-- `P_⊥ = I_p - P_top` projects onto the orthogonal complement of the top row span
    when the Gram matrix is invertible. -/
noncomputable def perpProjMat {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - topProjMat Dpos

private lemma measurable_coord {p m : ℕ} (a : Fin m) (r : Fin p) :
    Measurable (fun Dpos : Fin m → Fin p → ℝ => Dpos a r) :=
  (measurable_pi_apply r).comp (measurable_pi_apply a)

lemma rowsMat_measurable (p m : ℕ) :
    Measurable (rowsMat (p := p) (m := m)) :=
  Measurable.of_eval_matrix _ fun a r => measurable_coord a r

lemma gramMat_measurable (p m : ℕ) :
    Measurable (gramMat (p := p) (m := m)) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [gramMat, Matrix.mul_apply, Matrix.transpose_apply, rowsMat, Matrix.of_apply]
  exact Finset.measurable_sum _ fun r _ => (measurable_coord a r).mul (measurable_coord b r)

lemma dualBasisRows_measurable (p m : ℕ) :
    Measurable (dualBasisRows (p := p) (m := m)) := by
  have hInv : Measurable (fun Dpos : Fin m → Fin p → ℝ => (gramMat Dpos)⁻¹) :=
    matrix_inv_measurable.comp (gramMat_measurable p m)
  refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun r => ?_
  simp only [dualBasisRows, Matrix.mul_apply, rowsMat, Matrix.of_apply]
  exact Finset.measurable_sum _ fun b _ =>
    (hInv.eval_matrix (i := a) (j := b)).mul (measurable_coord b r)

lemma topProjMat_measurable (p m : ℕ) :
    Measurable (topProjMat (p := p) (m := m)) := by
  have hInv : Measurable (fun Dpos : Fin m → Fin p → ℝ => (gramMat Dpos)⁻¹) :=
    matrix_inv_measurable.comp (gramMat_measurable p m)
  refine Measurable.of_eval_matrix _ fun r c => ?_
  simp only [topProjMat, Matrix.mul_apply, Matrix.transpose_apply, rowsMat, Matrix.of_apply]
  refine Finset.measurable_sum _ fun b _ => (Finset.measurable_sum _ fun a _ => ?_).mul
    (measurable_coord b c)
  exact (measurable_coord a r).mul (hInv.eval_matrix (i := a) (j := b))

lemma perpProjMat_measurable (p m : ℕ) :
    Measurable (perpProjMat (p := p) (m := m)) := by
  refine Measurable.of_eval_matrix _ fun r c => ?_
  simp only [perpProjMat, Matrix.sub_apply]
  exact measurable_const.sub ((topProjMat_measurable p m).eval_matrix (i := r) (j := c))

lemma gramMat_isHermitian {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) :
    (gramMat Dpos).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, gramMat, Matrix.mul_apply,
    Matrix.transpose_apply, rowsMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma gramMat_quadForm_ge {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4) (u : Fin m → ℝ) :
    (3 / 4 : ℝ) * euclidNormSq u ≤ u ⬝ᵥ (gramMat Dpos).mulVec u := by
  have h1 : gramMat Dpos = 1 + (gramMat Dpos - 1) := by abel
  rw [h1, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← euclidNormSq_eq_dotProduct]
  have habs := abs_quadForm_le_opNorm (gramMat Dpos - 1) u
  have hlo : -(opNorm (gramMat Dpos - 1) * euclidNormSq u) ≤ u ⬝ᵥ (gramMat Dpos - 1).mulVec u :=
    (abs_le.mp habs).1
  have hu0 := euclidNormSq_nonneg u
  nlinarith

lemma gramMat_isUnit_det {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4) :
    IsUnit (gramMat Dpos).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hq := gramMat_quadForm_ge hgram u
  rw [hu, dotProduct_zero] at hq
  have hsq : euclidNormSq u = 0 := le_antisymm (by linarith) (euclidNormSq_nonneg u)
  exact hu0 (euclidNormSq_eq_zero.mp hsq)

lemma dualBasisRows_biorth {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hdet : IsUnit (gramMat Dpos).det) (a b : Fin m) :
    dualBasisRows Dpos a ⬝ᵥ Dpos b = if a = b then 1 else 0 := by
  have hprod : ((gramMat Dpos)⁻¹ * rowsMat Dpos) * (rowsMat Dpos)ᵀ = 1 := by
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ hdet
  have h := congr_fun (congr_fun hprod a) b
  simpa [dotProduct, dualBasisRows, Matrix.mul_apply, Matrix.transpose_apply, rowsMat,
    Matrix.of_apply, Matrix.one_apply] using h

lemma topProjMat_transpose {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) :
    (topProjMat Dpos)ᵀ = topProjMat Dpos := by
  have hsym : (gramMat Dpos)ᵀ = gramMat Dpos := by
    simpa [Matrix.IsHermitian] using gramMat_isHermitian Dpos
  have hinv : ((gramMat Dpos)⁻¹)ᵀ = (gramMat Dpos)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  unfold topProjMat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv,
    Matrix.mul_assoc]

lemma topProjMat_mul_self {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hdet : IsUnit (gramMat Dpos).det) :
    topProjMat Dpos * topProjMat Dpos = topProjMat Dpos := by
  unfold topProjMat
  calc ((rowsMat Dpos)ᵀ * (gramMat Dpos)⁻¹ * rowsMat Dpos) *
        ((rowsMat Dpos)ᵀ * (gramMat Dpos)⁻¹ * rowsMat Dpos)
      = (rowsMat Dpos)ᵀ * (gramMat Dpos)⁻¹ *
          ((rowsMat Dpos * (rowsMat Dpos)ᵀ) * (gramMat Dpos)⁻¹) * rowsMat Dpos := by
            simp only [Matrix.mul_assoc]
    _ = (rowsMat Dpos)ᵀ * (gramMat Dpos)⁻¹ * (1 : Matrix (Fin m) (Fin m) ℝ) * rowsMat Dpos := by
          rw [show rowsMat Dpos * (rowsMat Dpos)ᵀ = gramMat Dpos from rfl,
            Matrix.mul_nonsing_inv _ hdet]
    _ = (rowsMat Dpos)ᵀ * (gramMat Dpos)⁻¹ * rowsMat Dpos := by rw [Matrix.mul_one]

lemma topProjMat_mulVec_row {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hdet : IsUnit (gramMat Dpos).det) (a : Fin m) :
    (topProjMat Dpos).mulVec (Dpos a) = Dpos a := by
  have hprod : topProjMat Dpos * (rowsMat Dpos)ᵀ = (rowsMat Dpos)ᵀ := by
    unfold topProjMat
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      show rowsMat Dpos * (rowsMat Dpos)ᵀ = gramMat Dpos from rfl,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  ext r
  have h := congr_fun (congr_fun hprod r) a
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, rowsMat,
    Matrix.of_apply] using h

lemma perpProjMat_transpose {p m : ℕ} (Dpos : Fin m → Fin p → ℝ) :
    (perpProjMat Dpos)ᵀ = perpProjMat Dpos := by
  unfold perpProjMat
  rw [Matrix.transpose_sub, Matrix.transpose_one, topProjMat_transpose]

lemma perpProjMat_mul_self {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hdet : IsUnit (gramMat Dpos).det) :
    perpProjMat Dpos * perpProjMat Dpos = perpProjMat Dpos := by
  unfold perpProjMat
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, topProjMat_mul_self hdet]
  abel

lemma perpProjMat_mulVec_row {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hdet : IsUnit (gramMat Dpos).det) (a : Fin m) :
    (perpProjMat Dpos).mulVec (Dpos a) = 0 := by
  unfold perpProjMat
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, topProjMat_mulVec_row hdet a, sub_self]

/-- Equation (4.3): for any weights `0 ≤ w a ≤ 1` and `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`,
    `∑_a w_a (b_a · v)² ≤ (4/3) ‖P_top v‖₂²`. -/
lemma dualBasis_weighted_sq_le {p m : ℕ} {Dpos : Fin m → Fin p → ℝ}
    (hgram : opNorm (gramMat Dpos - 1) ≤ 1 / 4) (w : Fin m → ℝ)
    (hw1 : ∀ a, w a ≤ 1) (v : Fin p → ℝ) :
    ∑ a : Fin m, w a * (dualBasisRows Dpos a ⬝ᵥ v) ^ 2 ≤
      (4 / 3 : ℝ) * euclidNormSq ((topProjMat Dpos).mulVec v) := by
  let u : Fin m → ℝ := (gramMat Dpos)⁻¹.mulVec ((rowsMat Dpos).mulVec v)
  have hdu : ∀ a : Fin m, dualBasisRows Dpos a ⬝ᵥ v = u a := by
    intro a
    change (((gramMat Dpos)⁻¹ * rowsMat Dpos).mulVec v) a = u a
    rw [← Matrix.mulVec_mulVec]
  have hsum_le : ∑ a : Fin m, w a * (dualBasisRows Dpos a ⬝ᵥ v) ^ 2 ≤ euclidNormSq u := by
    unfold euclidNormSq
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hdu a]
    nlinarith [hw1 a, sq_nonneg (u a)]
  have hPtop_u : (topProjMat Dpos).mulVec v = (rowsMat Dpos)ᵀ.mulVec u := by
    unfold topProjMat
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hnorm_Ptop : euclidNormSq ((topProjMat Dpos).mulVec v) = u ⬝ᵥ (gramMat Dpos).mulVec u := by
    rw [hPtop_u, euclidNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    exact dotProduct_comm _ _
  have hge := gramMat_quadForm_ge hgram u
  linarith

/-! ## 2. Deterministic measurable Gram–Schmidt (`orthComplementCols`) -/

/-- One step of deterministic Gram–Schmidt on column `r` of `P`, parameterized by the current
    count `cnt : Fin (p + 1)` and basis table `cols : Fin p → Fin p → ℝ`. -/
noncomputable def gsStepAt {p : ℕ} (k : Fin (p + 1)) (r : Fin p)
    (P : Matrix (Fin p) (Fin p) ℝ) (cols : Fin p → Fin p → ℝ) :
    Fin (p + 1) × (Fin p → Fin p → ℝ) :=
  let v : Fin p → ℝ := P.mulVec (Pi.single r 1)
  let w : Fin p → ℝ :=
    v - ∑ a : Fin p, if (a : ℕ) < (k : ℕ) then (cols a ⬝ᵥ v) • cols a else 0
  if euclidNorm w = 0 then (k, cols)
  else if hk : (k : ℕ) < p then
    (⟨(k : ℕ) + 1, by omega⟩, Function.update cols ⟨(k : ℕ), hk⟩ ((euclidNorm w)⁻¹ • w))
  else (k, cols)

/-- Uncurried Gram–Schmidt step taking state `(k, cols)`. -/
noncomputable def gsStep {p : ℕ} (r : Fin p) (P : Matrix (Fin p) (Fin p) ℝ)
    (st : Fin (p + 1) × (Fin p → Fin p → ℝ)) : Fin (p + 1) × (Fin p → Fin p → ℝ) :=
  gsStepAt st.1 r P st.2

/-- Run deterministic Gram–Schmidt over the first `t` columns of `P`. -/
noncomputable def gsRun (p : ℕ) (P : Matrix (Fin p) (Fin p) ℝ) :
    ℕ → Fin (p + 1) × (Fin p → Fin p → ℝ)
  | 0 => (⟨0, Nat.zero_lt_succ p⟩, 0)
  | t + 1 => if ht : t < p then gsStep ⟨t, ht⟩ P (gsRun p P t) else gsRun p P t

/-- Measurable `p × q` matrix of the first `q` Gram–Schmidt vectors from the columns
    of `P`, padded with zero columns if necessary. -/
noncomputable def orthComplementCols (p q : ℕ) (P : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun a b => if hb : (b : ℕ) < p then (gsRun p P p).2 ⟨(b : ℕ), hb⟩ a else 0

private lemma gsStepAt_measurable {p : ℕ} (k : Fin (p + 1)) (r : Fin p) :
    Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) =>
      gsStepAt k r x.1 x.2) := by
  have hent : ∀ i j : Fin p,
      Continuous (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) => x.1 i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hv : Continuous (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) =>
      x.1.mulVec (Pi.single r 1)) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => (hent i j).mul continuous_const
  have hw : Continuous (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) =>
      x.1.mulVec (Pi.single r 1) -
        ∑ a : Fin p, if (a : ℕ) < (k : ℕ) then
          (x.2 a ⬝ᵥ x.1.mulVec (Pi.single r 1)) • x.2 a else 0) := by
    refine hv.sub (continuous_finsetSum _ fun a _ => ?_)
    split_ifs
    · have hcol : Continuous (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) => x.2 a) :=
        (continuous_apply a).comp continuous_snd
      have hdot : Continuous (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) =>
          x.2 a ⬝ᵥ x.1.mulVec (Pi.single r 1)) :=
        Continuous.dotProduct hcol hv
      exact hdot.smul hcol
    · exact continuous_const
  have hnorm : Continuous (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) =>
      euclidNorm (x.1.mulVec (Pi.single r 1) -
        ∑ a : Fin p, if (a : ℕ) < (k : ℕ) then
          (x.2 a ⬝ᵥ x.1.mulVec (Pi.single r 1)) • x.2 a else 0)) := by
    unfold euclidNorm euclidNormSq
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    exact ((continuous_apply i).comp hw).pow 2
  have hcond : MeasurableSet {x : Matrix (Fin p) (Fin p) ℝ × (Fin p → Fin p → ℝ) |
      euclidNorm (x.1.mulVec (Pi.single r 1) -
        ∑ a : Fin p, if (a : ℕ) < (k : ℕ) then
          (x.2 a ⬝ᵥ x.1.mulVec (Pi.single r 1)) • x.2 a else 0) = 0} :=
    hnorm.measurable (measurableSet_singleton 0)
  unfold gsStepAt
  refine Measurable.ite hcond (measurable_const.prodMk measurable_snd) ?_
  split_ifs with hk
  · refine measurable_const.prodMk ?_
    refine measurable_pi_iff.mpr fun a => ?_
    by_cases ha : a = ⟨(k : ℕ), hk⟩
    · subst ha
      simp only [Function.update_self]
      exact (hnorm.measurable.inv).smul hw.measurable
    · simp only [Function.update_of_ne ha]
      exact (measurable_pi_apply a).comp measurable_snd
  · exact measurable_const.prodMk measurable_snd

private lemma gsStep_measurable {p : ℕ} (r : Fin p) :
    Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin (p + 1) × (Fin p → Fin p → ℝ)) =>
      gsStep r x.1 x.2) := by
  intro s hs
  have hpre : (fun x : Matrix (Fin p) (Fin p) ℝ × (Fin (p + 1) × (Fin p → Fin p → ℝ)) =>
        gsStep r x.1 x.2) ⁻¹' s =
      ⋃ k : Fin (p + 1),
        ({x | x.2.1 = k} ∩ (fun x => (x.1, x.2.2)) ⁻¹' ((fun y => gsStepAt k r y.1 y.2) ⁻¹' s)) := by
    ext ⟨P, ⟨k₀, cols⟩⟩
    simp [gsStep]
  rw [hpre]
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton k)
  · exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (gsStepAt_measurable k r hs)

private lemma gsRun_measurable (p t : ℕ) :
    Measurable (fun P : Matrix (Fin p) (Fin p) ℝ => gsRun p P t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    by_cases ht : t < p
    · have hrew : (fun P : Matrix (Fin p) (Fin p) ℝ => gsRun p P (t + 1)) =
          (fun x => gsStep ⟨t, ht⟩ x.1 x.2) ∘ (fun P => (P, gsRun p P t)) := by
        funext P; simp [gsRun, ht]
      rw [hrew]
      exact (gsStep_measurable ⟨t, ht⟩).comp (measurable_id.prodMk ih)
    · have hrew : (fun P : Matrix (Fin p) (Fin p) ℝ => gsRun p P (t + 1)) =
          fun P => gsRun p P t := by
        funext P; simp [gsRun, ht]
      rw [hrew]
      exact ih

theorem orthComplementCols_measurable (p q : ℕ) :
    Measurable (orthComplementCols p q) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  unfold orthComplementCols
  simp only [Matrix.of_apply]
  split_ifs with hb
  · have h2 : Measurable (fun P : Matrix (Fin p) (Fin p) ℝ => (gsRun p P p).2) :=
      measurable_snd.comp (gsRun_measurable p p)
    have hrow : Measurable (fun P : Matrix (Fin p) (Fin p) ℝ =>
        (gsRun p P p).2 (⟨(b : ℕ), hb⟩ : Fin p)) :=
      (measurable_pi_apply (⟨(b : ℕ), hb⟩ : Fin p)).comp h2
    exact (measurable_pi_apply a).comp hrow
  · exact measurable_const

/-! ### Invariants of `gsRun` on a symmetric idempotent projection `P` -/

private structure GSInv {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (t : ℕ)
    (st : Fin (p + 1) × (Fin p → Fin p → ℝ)) : Prop where
  orth : ∀ a b : Fin p, (a : ℕ) < (st.1 : ℕ) → (b : ℕ) < (st.1 : ℕ) →
    st.2 a ⬝ᵥ st.2 b = if a = b then 1 else 0
  inRange : ∀ a : Fin p, (a : ℕ) < (st.1 : ℕ) → P.mulVec (st.2 a) = st.2 a
  covers : ∀ r : Fin p, (r : ℕ) < t →
    P.mulVec (Pi.single r 1) ∈
      Submodule.span ℝ {u : Fin p → ℝ | ∃ a : Fin p, (a : ℕ) < (st.1 : ℕ) ∧ u = st.2 a}

private lemma orthonormal_fin_lt_of_perp {p : ℕ} {cols : Fin p → Fin p → ℝ}
    (horth : ∀ a b : Fin p, cols a ⬝ᵥ cols b = if a = b then 1 else 0)
    {w : Fin p → ℝ} (hw : w ≠ 0) (hperp : ∀ a : Fin p, cols a ⬝ᵥ w = 0) : False := by
  let vecs : Fin (p + 1) → Fin p → ℝ := Fin.cons (α := fun _ => Fin p → ℝ) w cols
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : (∑ j : Fin (p + 1), c j • vecs j) ⬝ᵥ vecs i = 0 := by
      rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ] at hdot
      simp only [vecs, Fin.cons_zero, Fin.cons_succ, smul_dotProduct, smul_eq_mul] at hdot
      have hrest : ∑ j : Fin p, c j.succ * (cols j ⬝ᵥ w) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hperp j, mul_zero]
      rw [hrest, add_zero, ← euclidNormSq_eq_dotProduct, mul_eq_zero] at hdot
      exact hdot.resolve_right (mt euclidNormSq_eq_zero.mp hw)
    | succ a =>
      rw [Fin.sum_univ_succ] at hdot
      simp only [vecs, Fin.cons_zero, Fin.cons_succ, smul_dotProduct, smul_eq_mul] at hdot
      rw [dotProduct_comm w (cols a), hperp a, mul_zero, zero_add] at hdot
      have hsum : ∑ j : Fin p, c j.succ * (cols j ⬝ᵥ cols a) = c a.succ := by
        rw [Finset.sum_eq_single a]
        · rw [horth a a, ite_eq_left rfl, mul_one]
        · intro j _ hja; rw [horth j a, ite_eq_right hja, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      linarith
  have hcard := hli.fintype_card_le_finrank
  simp at hcard

private lemma gsRun_inv {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (_hPsym : Pᵀ = P) (hPidem : P * P = P) :
    ∀ t : ℕ, t ≤ p → GSInv P t (gsRun p P t) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun a _ ha => by simp [gsRun] at ha, fun a ha => by simp [gsRun] at ha,
      fun r hr => by omega⟩
  | succ t ih =>
    intro htp
    have hlt : t < p := by omega
    have hprev := ih (by omega)
    set st := gsRun p P t
    have hrun : gsRun p P (t + 1) = gsStepAt st.1 ⟨t, hlt⟩ P st.2 := by
      simp [gsRun, gsStep, hlt, st]
    rw [hrun]
    let v : Fin p → ℝ := P.mulVec (Pi.single ⟨t, hlt⟩ 1)
    let proj : Fin p → ℝ :=
      ∑ a : Fin p, if (a : ℕ) < (st.1 : ℕ) then (st.2 a ⬝ᵥ v) • st.2 a else 0
    let w : Fin p → ℝ := v - proj
    have hw_perp : ∀ a : Fin p, (a : ℕ) < (st.1 : ℕ) → st.2 a ⬝ᵥ w = 0 := by
      intro a ha
      dsimp only [w, proj]
      rw [dotProduct_sub, dotProduct_sum]
      have hsum : (∑ b : Fin p, st.2 a ⬝ᵥ
          (if (b : ℕ) < (st.1 : ℕ) then (st.2 b ⬝ᵥ v) • st.2 b else 0)) = st.2 a ⬝ᵥ v := by
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left ha, dotProduct_smul, smul_eq_mul, hprev.orth a a ha ha,
            ite_eq_left rfl, mul_one]
        · intro b _ hba
          split_ifs with hb
          · rw [dotProduct_smul, smul_eq_mul, hprev.orth a b ha hb, ite_eq_right hba.symm, mul_zero]
          · exact dotProduct_zero _
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      linarith
    have hPv : P.mulVec v = v := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hPidem]
    have hPw : P.mulVec w = w := by
      dsimp only [w, proj]
      rw [Matrix.mulVec_sub, hPv, Matrix.mulVec_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · rw [Matrix.mulVec_smul, hprev.inRange a ha]
      · exact Matrix.mulVec_zero P
    have hproj_mem : proj ∈
        Submodule.span ℝ {u : Fin p → ℝ | ∃ a : Fin p, (a : ℕ) < (st.1 : ℕ) ∧ u = st.2 a} := by
      refine Submodule.sum_mem _ fun a _ => ?_
      split_ifs with ha
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
      · exact Submodule.zero_mem _
    unfold gsStepAt
    change GSInv P (t + 1) (if euclidNorm w = 0 then (st.1, st.2) else
      if hk : (st.1 : ℕ) < p then
        (⟨(st.1 : ℕ) + 1, by omega⟩, Function.update st.2 ⟨(st.1 : ℕ), hk⟩ ((euclidNorm w)⁻¹ • w))
      else (st.1, st.2))
    by_cases hw0 : euclidNorm w = 0
    · rw [ite_eq_left hw0]
      have hwz : w = 0 := euclidNorm_eq_zero.mp hw0
      have hv_eq : v = proj := sub_eq_zero.mp hwz
      refine ⟨hprev.orth, hprev.inRange, fun r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | hreq
      · exact hprev.covers r hrlt
      · have hreq' : r = ⟨t, hlt⟩ := Fin.ext hreq
        rw [hreq']
        simpa [v, hv_eq] using hproj_mem
    · rw [ite_eq_right hw0]
      have hwne : w ≠ 0 := mt euclidNorm_eq_zero.mpr hw0
      have hk : (st.1 : ℕ) < p := by
        by_contra hge
        have hkeq : (st.1 : ℕ) = p := by omega
        exact orthonormal_fin_lt_of_perp
          (fun a b => hprev.orth a b (by omega) (by omega))
          hwne (fun a => hw_perp a (by omega))
      rw [dite_eq_left hk]
      set idx : Fin p := ⟨(st.1 : ℕ), hk⟩
      set u : Fin p → ℝ := (euclidNorm w)⁻¹ • w
      have hu_norm : u ⬝ᵥ u = 1 := by
        rw [← euclidNormSq_eq_dotProduct, euclidNormSq_smul, ← euclidNorm_sq]
        field_simp [hw0]
      have hu_perp : ∀ a : Fin p, (a : ℕ) < (st.1 : ℕ) → st.2 a ⬝ᵥ u = 0 := by
        intro a ha
        dsimp only [u]
        rw [dotProduct_smul, smul_eq_mul, hw_perp a ha, mul_zero]
      have hspan_mono :
          Submodule.span ℝ {x : Fin p → ℝ | ∃ a : Fin p, (a : ℕ) < (st.1 : ℕ) ∧ x = st.2 a} ≤
          Submodule.span ℝ {x : Fin p → ℝ | ∃ a : Fin p, (a : ℕ) < (st.1 : ℕ) + 1 ∧
            x = Function.update st.2 idx u a} := by
        refine Submodule.span_mono ?_
        rintro x ⟨a, ha, rfl⟩
        refine ⟨a, by omega, ?_⟩
        have hne : a ≠ idx := fun h => by
          have := congrArg (Fin.val : Fin p → ℕ) h
          dsimp only [idx] at this; omega
        rw [Function.update_of_ne hne]
      refine ⟨?_, ?_, ?_⟩
      · intro a b ha hb
        change (a : ℕ) < (st.1 : ℕ) + 1 at ha
        change (b : ℕ) < (st.1 : ℕ) + 1 at hb
        dsimp only
        by_cases hai : a = idx <;> by_cases hbi : b = idx
        · subst hai; subst hbi
          rw [Function.update_self, ite_eq_left rfl]
          exact hu_norm
        · subst hai
          have hblt : (b : ℕ) < (st.1 : ℕ) := by
            have : (b : ℕ) ≠ (st.1 : ℕ) := fun h => hbi (Fin.ext h)
            omega
          rw [Function.update_self, Function.update_of_ne hbi, ite_eq_right (Ne.symm hbi),
            dotProduct_comm, hu_perp b hblt]
        · subst hbi
          have halt : (a : ℕ) < (st.1 : ℕ) := by
            have : (a : ℕ) ≠ (st.1 : ℕ) := fun h => hai (Fin.ext h)
            omega
          rw [Function.update_of_ne hai, Function.update_self, ite_eq_right hai, hu_perp a halt]
        · have halt : (a : ℕ) < (st.1 : ℕ) := by
            have : (a : ℕ) ≠ (st.1 : ℕ) := fun h => hai (Fin.ext h)
            omega
          have hblt : (b : ℕ) < (st.1 : ℕ) := by
            have : (b : ℕ) ≠ (st.1 : ℕ) := fun h => hbi (Fin.ext h)
            omega
          rw [Function.update_of_ne hai, Function.update_of_ne hbi]
          exact hprev.orth a b halt hblt
      · intro a ha
        change (a : ℕ) < (st.1 : ℕ) + 1 at ha
        dsimp only
        by_cases hai : a = idx
        · subst hai
          rw [Function.update_self]
          dsimp only [u]
          rw [Matrix.mulVec_smul, hPw]
        · have halt : (a : ℕ) < (st.1 : ℕ) := by
            have : (a : ℕ) ≠ (st.1 : ℕ) := fun h => hai (Fin.ext h)
            omega
          rw [Function.update_of_ne hai]
          exact hprev.inRange a halt
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | hreq
        · exact hspan_mono (hprev.covers r hrlt)
        · have hreq' : r = ⟨t, hlt⟩ := Fin.ext hreq
          rw [hreq']
          have hv_eq : v = proj + euclidNorm w • u := by
            dsimp only [u, w]
            rw [smul_smul, mul_inv_cancel₀ hw0, one_smul]
            abel
          change v ∈ _
          rw [hv_eq]
          refine Submodule.add_mem _ (hspan_mono hproj_mem) ?_
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨idx, by simp [idx], by dsimp only; rw [Function.update_self]⟩

/-- Complete geometric specification of `Q = orthComplementCols p q (perpProjMat Dpos)` when
    `m + q = p` and `gramMat Dpos` is invertible (in particular whenever `‖D_+ D_+ᵀ - I_m‖_op ≤ 1/4`). -/
theorem orthComplementCols_props {p m q : ℕ} (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det) :
    let Q := orthComplementCols p q (perpProjMat Dpos)
    Qᵀ * Q = 1 ∧
    Q * Qᵀ = perpProjMat Dpos ∧
    (∀ a : Fin m, Qᵀ.mulVec (Dpos a) = 0) ∧
    (∀ v : Fin p → ℝ, Qᵀ.mulVec v = 0 → ∃ α : Fin m → ℝ, v = ∑ a : Fin m, α a • Dpos a) := by
  intro Q
  set P := perpProjMat Dpos
  set st := gsRun p P p
  have hinv : GSInv P p st :=
    gsRun_inv (perpProjMat_transpose Dpos) (perpProjMat_mul_self hdet) p le_rfl
  let S : Submodule ℝ (Fin p → ℝ) :=
    Submodule.span ℝ {u : Fin p → ℝ | ∃ a : Fin p, (a : ℕ) < (st.1 : ℕ) ∧ u = st.2 a}
  have hS_eq_range : S = LinearMap.range P.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro u ⟨a, ha, rfl⟩
      exact ⟨st.2 a, hinv.inRange a ha⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x = ∑ r : Fin p, x r • Pi.single r 1 := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      change P.mulVec x ∈ S
      rw [hx, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (hinv.covers r r.isLt)
  have hli_st : LinearIndependent ℝ (fun a : Fin (st.1 : ℕ) => st.2 ⟨a.1, by omega⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : (∑ j : Fin (st.1 : ℕ), c j • st.2 ⟨j.1, by omega⟩) ⬝ᵥ
        st.2 ⟨i.1, by omega⟩ = 0 := by
      rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    have hsum : ∑ j : Fin (st.1 : ℕ), c j * (st.2 ⟨j.1, by omega⟩ ⬝ᵥ st.2 ⟨i.1, by omega⟩) =
        c i := by
      rw [Finset.sum_eq_single i]
      · rw [hinv.orth _ _ i.isLt i.isLt, ite_eq_left rfl, mul_one]
      · intro j _ hji
        have hne : (⟨j.1, by omega⟩ : Fin p) ≠ ⟨i.1, by omega⟩ := fun h =>
          hji (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
        rw [hinv.orth _ _ j.isLt i.isLt, ite_eq_right hne, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [smul_dotProduct, smul_eq_mul] at hdot
    linarith
  have hspan_st : Submodule.span ℝ (Set.range fun a : Fin (st.1 : ℕ) => st.2 ⟨a.1, by omega⟩) = S := by
    congr 1
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, a.isLt, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.1, ha⟩, rfl⟩
  have hfinrank_S : Module.finrank ℝ S = (st.1 : ℕ) := by
    rw [← hspan_st, finrank_span_eq_card hli_st, Fintype.card_fin]
  have hker_P : LinearMap.ker P.mulVecLin = Submodule.span ℝ (Set.range Dpos) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have hv_eq : v = (topProjMat Dpos).mulVec v := by
        have h1 : (1 - topProjMat Dpos).mulVec v = 0 := hv
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
        exact sub_eq_zero.mp h1
      let α : Fin m → ℝ := (gramMat Dpos)⁻¹.mulVec ((rowsMat Dpos).mulVec v)
      have hv_sum : v = ∑ a : Fin m, α a • Dpos a := by
        rw [hv_eq]
        ext r
        have h1 : (topProjMat Dpos).mulVec v = (rowsMat Dpos)ᵀ.mulVec α := by
          unfold topProjMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [h1]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rowsMat, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hv_sum]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · intro hv
      refine Submodule.span_induction (p := fun w _ => P.mulVec w = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩; exact perpProjMat_mulVec_row hdet a
      · exact Matrix.mulVec_zero P
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add, hx, hy, add_zero]
      · intro c x _ hx; rw [Matrix.mulVec_smul, hx, smul_zero]
  have hli_Dpos : LinearIndependent ℝ Dpos := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (gramMat Dpos).mulVec c = 0 := by
      ext a
      have h0 : Dpos a ⬝ᵥ ∑ b : Fin m, c b • Dpos b = 0 := by rw [hc, dotProduct_zero]
      rw [dotProduct_sum] at h0
      have hlhs : ((gramMat Dpos).mulVec c) a = ∑ b : Fin m, c b * (Dpos a ⬝ᵥ Dpos b) := by
        simp only [gramMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          rowsMat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hlhs, Pi.zero_apply]
      simpa only [dotProduct_smul, smul_eq_mul] using h0
    have hc0 : c = 0 := by
      calc c = ((gramMat Dpos)⁻¹ * gramMat Dpos).mulVec c := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (gramMat Dpos)⁻¹.mulVec ((gramMat Dpos).mulVec c) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact fun i => congr_fun hc0 i
  have hfinrank_ker : Module.finrank ℝ (LinearMap.ker P.mulVecLin) = m := by
    rw [hker_P, finrank_span_eq_card hli_Dpos, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [← hS_eq_range, hfinrank_S, hfinrank_ker, Module.finrank_pi, Fintype.card_fin] at hrn
  have hcnt : (st.1 : ℕ) = q := by omega
  have hQ_col : ∀ b : Fin q, (fun a : Fin p => Q a b) = st.2 ⟨b.1, by omega⟩ := by
    intro b
    ext a
    simp only [Q, orthComplementCols, Matrix.of_apply, show (b : ℕ) < p by omega, ↓reduceDIte]
    rfl
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hdot : (∑ a : Fin p, Q a i * Q a j) =
        (fun a => Q a i) ⬝ᵥ (fun a => Q a j) := rfl
    have hi_lt : (⟨i.1, by omega⟩ : Fin p).1 < (st.1 : ℕ) := by dsimp; omega
    have hj_lt : (⟨j.1, by omega⟩ : Fin p).1 < (st.1 : ℕ) := by dsimp; omega
    rw [hdot, hQ_col i, hQ_col j, hinv.orth _ _ hi_lt hj_lt]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, by omega⟩ : Fin p) ≠ ⟨j.1, by omega⟩ := fun h =>
        hij (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
      simp [hij, hne]
  have hQQT : Q * Qᵀ = P := by
    have hmv : ∀ v : Fin p → ℝ, (Q * Qᵀ).mulVec v = P.mulVec v := by
      intro v
      have hPv_mem : P.mulVec v ∈ S := by rw [hS_eq_range]; exact ⟨v, rfl⟩
      rw [← hspan_st] at hPv_mem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hPv_mem
      have hc_eq : ∀ b : Fin q, c ⟨b.1, by omega⟩ = (Qᵀ.mulVec v) b := by
        intro b
        have hb_lt : (⟨b.1, by omega⟩ : Fin p).1 < (st.1 : ℕ) := by dsimp; omega
        have hdot : st.2 ⟨b.1, by omega⟩ ⬝ᵥ P.mulVec v = c ⟨b.1, by omega⟩ := by
          rw [← hc, dotProduct_sum]
          rw [Finset.sum_eq_single (⟨b.1, by omega⟩ : Fin (st.1 : ℕ))]
          · rw [dotProduct_smul, smul_eq_mul, hinv.orth _ _ hb_lt hb_lt, ite_eq_left rfl, mul_one]
          · intro j _ hjb
            have hne : (⟨b.1, by omega⟩ : Fin p) ≠ ⟨j.1, by omega⟩ := fun h => by
              have hv : b.1 = j.1 := congrArg (Fin.val : Fin p → ℕ) h
              exact hjb (Fin.ext hv.symm)
            rw [dotProduct_smul, smul_eq_mul, hinv.orth _ _ hb_lt j.isLt, ite_eq_right hne,
              mul_zero]
          · intro hb; exact absurd (Finset.mem_univ _) hb
        have hP_drop : st.2 ⟨b.1, by omega⟩ ⬝ᵥ P.mulVec v = st.2 ⟨b.1, by omega⟩ ⬝ᵥ v := by
          calc st.2 ⟨b.1, by omega⟩ ⬝ᵥ P.mulVec v
              = (st.2 ⟨b.1, by omega⟩ ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
            _ = Pᵀ.mulVec (st.2 ⟨b.1, by omega⟩) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
            _ = P.mulVec (st.2 ⟨b.1, by omega⟩) ⬝ᵥ v := by rw [perpProjMat_transpose]
            _ = st.2 ⟨b.1, by omega⟩ ⬝ᵥ v := by rw [hinv.inRange _ hb_lt]
        rw [← hdot, hP_drop, ← hQ_col b]
        rfl
      ext r
      rw [← hc, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hre : (∑ j : Fin (st.1 : ℕ), c j * st.2 ⟨j.1, by omega⟩ r) =
          ∑ b : Fin q, c ⟨b.1, by omega⟩ * st.2 ⟨b.1, by omega⟩ r := by
        refine Finset.sum_equiv (finCongr hcnt) (by simp) fun j _ => ?_
        simp
      rw [hre]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hc_eq b]
      have hcol_r : Q r b = st.2 ⟨b.1, by omega⟩ r := congr_fun (hQ_col b) r
      rw [hcol_r, mul_comm]
      rfl
    ext r c
    have h := congr_fun (hmv (Pi.single c 1)) r
    simpa [Matrix.mulVec_single] using h
  refine ⟨hQTQ, hQQT, ?_, ?_⟩
  · intro a
    have h1 : Q.mulVec (Qᵀ.mulVec (Dpos a)) = 0 := by
      rw [Matrix.mulVec_mulVec, hQQT]
      exact perpProjMat_mulVec_row hdet a
    calc Qᵀ.mulVec (Dpos a)
        = (Qᵀ * Q).mulVec (Qᵀ.mulVec (Dpos a)) := by rw [hQTQ, Matrix.one_mulVec]
      _ = Qᵀ.mulVec (Q.mulVec (Qᵀ.mulVec (Dpos a))) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  · intro v hv
    have hPv : P.mulVec v = 0 := by
      rw [← hQQT, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hv_mem : v ∈ Submodule.span ℝ (Set.range Dpos) := by
      rw [← hker_P]; exact hPv
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv_mem
    exact ⟨α, hα.symm⟩

/-- Companion orthonormal basis `Q_top = orthComplementCols p m (topProjMat Dpos)` for `V_top`,
    satisfying `Q_topᵀ Q_top = I_m`, `Q_top Q_topᵀ = P_top`, and `‖Q_topᵀ v‖₂² = ‖P_top v‖₂²`. -/
theorem topProjCols_props {p m : ℕ} (hmp : m ≤ p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det) :
    let Qtop := orthComplementCols p m (topProjMat Dpos)
    Qtopᵀ * Qtop = 1 ∧
    Qtop * Qtopᵀ = topProjMat Dpos ∧
    (∀ v : Fin p → ℝ, euclidNormSq (Qtopᵀ.mulVec v) = euclidNormSq ((topProjMat Dpos).mulVec v)) := by
  intro Qtop
  set P := topProjMat Dpos
  set st := gsRun p P p
  have hinv : GSInv P p st :=
    gsRun_inv (topProjMat_transpose Dpos) (topProjMat_mul_self hdet) p le_rfl
  let S : Submodule ℝ (Fin p → ℝ) :=
    Submodule.span ℝ {u : Fin p → ℝ | ∃ a : Fin p, (a : ℕ) < (st.1 : ℕ) ∧ u = st.2 a}
  have hS_eq_range : S = LinearMap.range P.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro u ⟨a, ha, rfl⟩
      exact ⟨st.2 a, hinv.inRange a ha⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x = ∑ r : Fin p, x r • Pi.single r 1 := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      change P.mulVec x ∈ S
      rw [hx, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (hinv.covers r r.isLt)
  have hli_st : LinearIndependent ℝ (fun a : Fin (st.1 : ℕ) => st.2 ⟨a.1, by omega⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : (∑ j : Fin (st.1 : ℕ), c j • st.2 ⟨j.1, by omega⟩) ⬝ᵥ
        st.2 ⟨i.1, by omega⟩ = 0 := by
      rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    have hsum : ∑ j : Fin (st.1 : ℕ), c j * (st.2 ⟨j.1, by omega⟩ ⬝ᵥ st.2 ⟨i.1, by omega⟩) =
        c i := by
      rw [Finset.sum_eq_single i]
      · rw [hinv.orth _ _ i.isLt i.isLt, ite_eq_left rfl, mul_one]
      · intro j _ hji
        have hne : (⟨j.1, by omega⟩ : Fin p) ≠ ⟨i.1, by omega⟩ := fun h =>
          hji (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
        rw [hinv.orth _ _ j.isLt i.isLt, ite_eq_right hne, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [smul_dotProduct, smul_eq_mul] at hdot
    linarith
  have hspan_st : Submodule.span ℝ (Set.range fun a : Fin (st.1 : ℕ) => st.2 ⟨a.1, by omega⟩) = S := by
    congr 1
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, a.isLt, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.1, ha⟩, rfl⟩
  have hfinrank_S : Module.finrank ℝ S = (st.1 : ℕ) := by
    rw [← hspan_st, finrank_span_eq_card hli_st, Fintype.card_fin]
  have hrange_P : LinearMap.range P.mulVecLin = Submodule.span ℝ (Set.range Dpos) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      let α : Fin m → ℝ := (gramMat Dpos)⁻¹.mulVec ((rowsMat Dpos).mulVec x)
      have hv_sum : P.mulVec x = ∑ a : Fin m, α a • Dpos a := by
        ext r
        have h1 : P.mulVec x = (rowsMat Dpos)ᵀ.mulVec α := by
          dsimp only [P, topProjMat]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [h1]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rowsMat, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hv_sum]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · intro hv
      refine ⟨v, ?_⟩
      refine Submodule.span_induction (p := fun w _ => P.mulVec w = w) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩; exact topProjMat_mulVec_row hdet a
      · exact Matrix.mulVec_zero P
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add, hx, hy]
      · intro c x _ hx; rw [Matrix.mulVec_smul, hx]
  have hli_Dpos : LinearIndependent ℝ Dpos := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (gramMat Dpos).mulVec c = 0 := by
      ext a
      have h0 : Dpos a ⬝ᵥ ∑ b : Fin m, c b • Dpos b = 0 := by rw [hc, dotProduct_zero]
      rw [dotProduct_sum] at h0
      have hlhs : ((gramMat Dpos).mulVec c) a = ∑ b : Fin m, c b * (Dpos a ⬝ᵥ Dpos b) := by
        simp only [gramMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          rowsMat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hlhs, Pi.zero_apply]
      simpa only [dotProduct_smul, smul_eq_mul] using h0
    have hc0 : c = 0 := by
      calc c = ((gramMat Dpos)⁻¹ * gramMat Dpos).mulVec c := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (gramMat Dpos)⁻¹.mulVec ((gramMat Dpos).mulVec c) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact fun i => congr_fun hc0 i
  have hcnt : (st.1 : ℕ) = m := by
    rw [← hfinrank_S, hS_eq_range, hrange_P, finrank_span_eq_card hli_Dpos, Fintype.card_fin]
  have hQ_col : ∀ b : Fin m, (fun a : Fin p => Qtop a b) = st.2 ⟨b.1, by omega⟩ := by
    intro b
    ext a
    simp only [Qtop, orthComplementCols, Matrix.of_apply, show (b : ℕ) < p by omega, ↓reduceDIte]
    rfl
  have hQTQ : Qtopᵀ * Qtop = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hdot : (∑ a : Fin p, Qtop a i * Qtop a j) =
        (fun a => Qtop a i) ⬝ᵥ (fun a => Qtop a j) := rfl
    have hi_lt : (⟨i.1, by omega⟩ : Fin p).1 < (st.1 : ℕ) := by dsimp; omega
    have hj_lt : (⟨j.1, by omega⟩ : Fin p).1 < (st.1 : ℕ) := by dsimp; omega
    rw [hdot, hQ_col i, hQ_col j, hinv.orth _ _ hi_lt hj_lt]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, by omega⟩ : Fin p) ≠ ⟨j.1, by omega⟩ := fun h =>
        hij (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
      simp [hij, hne]
  have hQQT : Qtop * Qtopᵀ = P := by
    have hmv : ∀ v : Fin p → ℝ, (Qtop * Qtopᵀ).mulVec v = P.mulVec v := by
      intro v
      have hPv_mem : P.mulVec v ∈ S := by rw [hS_eq_range]; exact ⟨v, rfl⟩
      rw [← hspan_st] at hPv_mem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hPv_mem
      have hc_eq : ∀ b : Fin m, c ⟨b.1, by omega⟩ = (Qtopᵀ.mulVec v) b := by
        intro b
        have hb_lt : (⟨b.1, by omega⟩ : Fin p).1 < (st.1 : ℕ) := by dsimp; omega
        have hdot : st.2 ⟨b.1, by omega⟩ ⬝ᵥ P.mulVec v = c ⟨b.1, by omega⟩ := by
          rw [← hc, dotProduct_sum]
          rw [Finset.sum_eq_single (⟨b.1, by omega⟩ : Fin (st.1 : ℕ))]
          · rw [dotProduct_smul, smul_eq_mul, hinv.orth _ _ hb_lt hb_lt, ite_eq_left rfl, mul_one]
          · intro j _ hjb
            have hne : (⟨b.1, by omega⟩ : Fin p) ≠ ⟨j.1, by omega⟩ := fun h => by
              have hv : b.1 = j.1 := congrArg (Fin.val : Fin p → ℕ) h
              exact hjb (Fin.ext hv.symm)
            rw [dotProduct_smul, smul_eq_mul, hinv.orth _ _ hb_lt j.isLt, ite_eq_right hne,
              mul_zero]
          · intro hb; exact absurd (Finset.mem_univ _) hb
        have hP_drop : st.2 ⟨b.1, by omega⟩ ⬝ᵥ P.mulVec v = st.2 ⟨b.1, by omega⟩ ⬝ᵥ v := by
          calc st.2 ⟨b.1, by omega⟩ ⬝ᵥ P.mulVec v
              = (st.2 ⟨b.1, by omega⟩ ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
            _ = Pᵀ.mulVec (st.2 ⟨b.1, by omega⟩) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
            _ = P.mulVec (st.2 ⟨b.1, by omega⟩) ⬝ᵥ v := by rw [topProjMat_transpose]
            _ = st.2 ⟨b.1, by omega⟩ ⬝ᵥ v := by rw [hinv.inRange _ hb_lt]
        rw [← hdot, hP_drop, ← hQ_col b]
        rfl
      ext r
      rw [← hc, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hre : (∑ j : Fin (st.1 : ℕ), c j * st.2 ⟨j.1, by omega⟩ r) =
          ∑ b : Fin m, c ⟨b.1, by omega⟩ * st.2 ⟨b.1, by omega⟩ r := by
        refine Finset.sum_equiv (finCongr hcnt) (by simp) fun j _ => ?_
        simp
      rw [hre]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hc_eq b]
      have hcol_r : Qtop r b = st.2 ⟨b.1, by omega⟩ r := congr_fun (hQ_col b) r
      rw [hcol_r, mul_comm]
      rfl
    ext r c
    have h := congr_fun (hmv (Pi.single c 1)) r
    simpa [Matrix.mulVec_single] using h
  refine ⟨hQTQ, hQQT, fun v => ?_⟩
  rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hQQT,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, topProjMat_transpose,
    Matrix.mulVec_mulVec, topProjMat_mul_self hdet]

/-- Pythagorean norm split `‖Q_⊥ᵀ v‖₂² = ‖v‖₂² - ‖P_top v‖₂²`. -/
lemma euclidNormSq_perp_eq_sub_top {p m q : ℕ} (hmq : m + q = p)
    {Dpos : Fin m → Fin p → ℝ} (hdet : IsUnit (gramMat Dpos).det) (v : Fin p → ℝ) :
    euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec v) =
      euclidNormSq v - euclidNormSq ((topProjMat Dpos).mulVec v) := by
  obtain ⟨_, hQQT, _, _⟩ := orthComplementCols_props hmq hdet
  have h1 : euclidNormSq ((orthComplementCols p q (perpProjMat Dpos))ᵀ.mulVec v) =
      v ⬝ᵥ (perpProjMat Dpos).mulVec v := by
    rw [euclidNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQQT]
    exact dotProduct_comm _ _
  have h2 : euclidNormSq ((topProjMat Dpos).mulVec v) = v ⬝ᵥ (topProjMat Dpos).mulVec v := by
    rw [euclidNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      topProjMat_transpose, Matrix.mulVec_mulVec, topProjMat_mul_self hdet]
    exact dotProduct_comm _ _
  rw [h1, h2, perpProjMat, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    euclidNormSq_eq_dotProduct]

/-! ## 3. Exact subset-split conditioning bridge for `atomsMeasure` -/

/-- Order-preserving bijection splitting `Fin k` into `S` (`Fin S.card`) and `Sᶜ` (`Fin Sᶜ.card`),
    lifted to a measurable equivalence on atom tuples `Fin k → Fin p → ℝ`. -/
noncomputable def splitCoordsEquiv {p k : ℕ} (S : Finset (Fin k)) :
    (Fin k → Fin p → ℝ) ≃ᵐ (Fin S.card → Fin p → ℝ) × (Fin Sᶜ.card → Fin p → ℝ) where
  toFun D := (fun a => D (S.orderEmbOfFin rfl a), fun b => D (Sᶜ.orderEmbOfFin rfl b))
  invFun P i :=
    if hi : i ∈ S then P.1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else P.2 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩)
  left_inv D := by
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      have h : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      rw [h]
    · simp only [hi, ↓reduceDIte]
      have h : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩) = i :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
      rw [h]
  right_inv P := by
    ext a r
    · have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
      simp only [hmem, ↓reduceDIte]
      have h : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
        apply (S.orderIsoOfFin rfl).injective
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]
        exact Subtype.ext rfl
      rw [h]
    · have hmem : Sᶜ.orderEmbOfFin rfl a ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ rfl a
      have hnot : Sᶜ.orderEmbOfFin rfl a ∉ S := Finset.mem_compl.mp hmem
      simp only [hnot, ↓reduceDIte]
      have h : (Sᶜ.orderIsoOfFin rfl).symm ⟨Sᶜ.orderEmbOfFin rfl a, hmem⟩ = a := by
        apply (Sᶜ.orderIsoOfFin rfl).injective
        rw [(Sᶜ.orderIsoOfFin rfl).apply_symm_apply]
        exact Subtype.ext rfl
      rw [h]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun a => measurable_pi_apply (S.orderEmbOfFin rfl a)).prodMk
      (measurable_pi_iff.mpr fun b => measurable_pi_apply (Sᶜ.orderEmbOfFin rfl b))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun P : (Fin S.card → Fin p → ℝ) × (Fin Sᶜ.card → Fin p → ℝ) =>
      if hi : i ∈ S then P.1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      else P.2 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩))
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).comp measurable_fst
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩)).comp
        measurable_snd

lemma splitCoordsEquiv_fst {p k : ℕ} (S : Finset (Fin k)) (D : Fin k → Fin p → ℝ)
    (a : Fin S.card) :
    (splitCoordsEquiv S D).1 a = D (S.orderEmbOfFin rfl a) :=
  rfl

lemma splitCoordsEquiv_snd {p k : ℕ} (S : Finset (Fin k)) (D : Fin k → Fin p → ℝ)
    (b : Fin Sᶜ.card) :
    (splitCoordsEquiv S D).2 b = D (Sᶜ.orderEmbOfFin rfl b) :=
  rfl

lemma splitCoordsEquiv_measurePreserving {p k : ℕ} (S : Finset (Fin k)) :
    MeasurePreserving (splitCoordsEquiv (p := p) S) (atomsMeasure p k)
      ((atomsMeasure p S.card).prod (atomsMeasure p Sᶜ.card)) := by
  refine MeasurePreserving.symm (splitCoordsEquiv (p := p) S).symm ?_
  refine ⟨(splitCoordsEquiv S).symm.measurable, ?_⟩
  unfold atomsMeasure
  refine (Measure.pi_eq (μ := fun _ : Fin k => sphereMeasure p) fun s hs => ?_).symm
  rw [Measure.map_apply (splitCoordsEquiv S).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitCoordsEquiv (p := p) S).symm ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun a : Fin S.card => s (S.orderEmbOfFin rfl a)) ×ˢ
      (Set.univ.pi fun b : Fin Sᶜ.card => s (Sᶜ.orderEmbOfFin rfl b)) := by
    ext ⟨Dp, Dn⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
        have ha := h (S.orderEmbOfFin rfl a)
        have hidx : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
          apply (S.orderIsoOfFin rfl).injective
          rw [(S.orderIsoOfFin rfl).apply_symm_apply]
          exact Subtype.ext rfl
        simpa [splitCoordsEquiv, hmem, hidx] using ha
      · have hmem : Sᶜ.orderEmbOfFin rfl b ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ rfl b
        have hnot : Sᶜ.orderEmbOfFin rfl b ∉ S := Finset.mem_compl.mp hmem
        have hb := h (Sᶜ.orderEmbOfFin rfl b)
        have hidx : (Sᶜ.orderIsoOfFin rfl).symm ⟨Sᶜ.orderEmbOfFin rfl b, hmem⟩ = b := by
          apply (Sᶜ.orderIsoOfFin rfl).injective
          rw [(Sᶜ.orderIsoOfFin rfl).apply_symm_apply]
          exact Subtype.ext rfl
        simpa [splitCoordsEquiv, hnot, hidx] using hb
    · rintro ⟨hp, hn⟩ i
      by_cases hi : i ∈ S
      · have ha := hp ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
        have hval : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        rw [hval] at ha
        simpa [splitCoordsEquiv, hi] using ha
      · have hb := hn ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩)
        have hval : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩) = i :=
          congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
        rw [hval] at hb
        simpa [splitCoordsEquiv, hi] using hb
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprod1 : (∏ a : Fin S.card, sphereMeasure p (s (S.orderEmbOfFin rfl a))) =
      ∏ i ∈ S, sphereMeasure p (s i) := by
    have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl a
      · intro hi
        refine ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    conv_rhs => rw [← hmap, Finset.prod_map]
    rfl
  have hprod2 : (∏ b : Fin Sᶜ.card, sphereMeasure p (s (Sᶜ.orderEmbOfFin rfl b))) =
      ∏ i ∈ Sᶜ, sphereMeasure p (s i) := by
    have hmap : Finset.univ.map (Sᶜ.orderEmbOfFin rfl).toEmbedding = Sᶜ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨b, rfl⟩; exact Finset.orderEmbOfFin_mem Sᶜ rfl b
      · intro hi
        refine ⟨(Sᶜ.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
        exact congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    conv_rhs => rw [← hmap, Finset.prod_map]
    rfl
  rw [hprod1, hprod2, Finset.prod_mul_prod_compl]

/-- Scaling a finite product measure by a constant scalar on every factor. -/
lemma measure_pi_smul_const {α : Type*} [MeasurableSpace α] {n : ℕ} (c : ENNReal)
    (μ : Measure α) [SigmaFinite μ] [SigmaFinite (c • μ)] :
    Measure.pi (fun _ : Fin n => c • μ) = c ^ n • Measure.pi (fun _ : Fin n => μ) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => c • μ) fun s _hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Restricted product measure equals `(μ F)^n` times the `n`-fold conditioned product measure. -/
lemma atomsMeasure_restrict_univ_pi {p n : ℕ} {F : Set (Fin p → ℝ)}
    (hF0 : sphereMeasure p F ≠ 0) :
    (atomsMeasure p n).restrict (Set.univ.pi fun _ : Fin n => F) =
      (sphereMeasure p F) ^ n •
        Measure.pi (fun _ : Fin n => ProbabilityTheory.cond (sphereMeasure p) F) := by
  have hFtop : sphereMeasure p F ≠ ⊤ := measure_ne_top _ _
  have : IsFiniteMeasure (sphereMeasure p F • ProbabilityTheory.cond (sphereMeasure p) F) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hFtop.lt_top (measure_lt_top _ Set.univ)⟩
  have hcond_eq : (fun _ : Fin n => (sphereMeasure p).restrict F) =
      fun _ : Fin n => sphereMeasure p F • ProbabilityTheory.cond (sphereMeasure p) F := by
    funext _
    unfold ProbabilityTheory.cond
    rw [smul_smul, ENNReal.mul_inv_cancel hF0 hFtop, one_smul]
  unfold atomsMeasure
  rw [Measure.restrict_pi_pi, hcond_eq]
  exact measure_pi_smul_const (sphereMeasure p F) (ProbabilityTheory.cond (sphereMeasure p) F)

/-- Exact fixed-subset conditioning bound: if `S` is a fixed subset of `Fin k`, `F` is a
    measurable event with `sphereMeasure p F ≠ 0`, `GtopS` is measurable in `D_+`, and
    `BadS` is measurable in `(D_+, D_-)`, and for every `D_+ ∈ GtopS` the conditional slice
    probability under `Measure.pi (fun _ => cond (sphereMeasure p) F)` is at most `δ`, then
    the joint measure of `BadS ∩ (GtopS × F^n)` is at most `δ` times the measure of
    `GtopS × F^n`. -/
theorem atomsMeasure_split_subset_le {p k : ℕ} (S : Finset (Fin k))
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F) (hF0 : sphereMeasure p F ≠ 0)
    {GtopS : Set (Fin S.card → Fin p → ℝ)} (hGtop : MeasurableSet GtopS)
    {BadS : Set ((Fin S.card → Fin p → ℝ) × (Fin Sᶜ.card → Fin p → ℝ))}
    (hBad : MeasurableSet BadS)
    {δ : ENNReal}
    (hslice : ∀ Dpos ∈ GtopS,
      Measure.pi (fun _ : Fin Sᶜ.card => ProbabilityTheory.cond (sphereMeasure p) F)
        {Dneg | (Dpos, Dneg) ∈ BadS} ≤ δ) :
    atomsMeasure p k
        ((splitCoordsEquiv S) ⁻¹' (BadS ∩ (GtopS ×ˢ Set.univ.pi fun _ : Fin Sᶜ.card => F))) ≤
      δ * atomsMeasure p k
        ((splitCoordsEquiv S) ⁻¹' (GtopS ×ˢ Set.univ.pi fun _ : Fin Sᶜ.card => F)) := by
  set e := splitCoordsEquiv (p := p) S
  set μpos := atomsMeasure p S.card
  set μneg := atomsMeasure p Sᶜ.card
  set Fn : Set (Fin Sᶜ.card → Fin p → ℝ) := Set.univ.pi fun _ : Fin Sᶜ.card => F
  have hFn : MeasurableSet Fn := MeasurableSet.univ_pi fun _ => hF
  have hmp := splitCoordsEquiv_measurePreserving (p := p) S
  have hLHS : atomsMeasure p k (e ⁻¹' (BadS ∩ (GtopS ×ˢ Fn))) =
      (μpos.prod μneg) (BadS ∩ (GtopS ×ˢ Fn)) := by
    rw [← Measure.map_apply e.measurable (hBad.inter (hGtop.prod hFn)), hmp.map_eq]
  have hRHS : atomsMeasure p k (e ⁻¹' (GtopS ×ˢ Fn)) = (μpos.prod μneg) (GtopS ×ˢ Fn) := by
    rw [← Measure.map_apply e.measurable (hGtop.prod hFn), hmp.map_eq]
  rw [hLHS, hRHS, Measure.prod_prod, Measure.prod_apply (hBad.inter (hGtop.prod hFn))]
  have hslice_eq : ∀ Dpos : Fin S.card → Fin p → ℝ,
      μneg (Prod.mk Dpos ⁻¹' (BadS ∩ (GtopS ×ˢ Fn))) ≤
        GtopS.indicator (fun _ => δ * μneg Fn) Dpos := by
    intro Dpos
    by_cases hD : Dpos ∈ GtopS
    · rw [Set.indicator_of_mem hD]
      have hpre : Prod.mk Dpos ⁻¹' (BadS ∩ (GtopS ×ˢ Fn)) =
          {Dneg | (Dpos, Dneg) ∈ BadS} ∩ Fn := by
        ext Dneg; simp [hD]
      rw [hpre, ← Measure.restrict_apply' hFn]
      have hres := atomsMeasure_restrict_univ_pi (p := p) (n := Sᶜ.card) hF0
      change (μneg.restrict Fn) {Dneg | (Dpos, Dneg) ∈ BadS} ≤ δ * μneg Fn
      rw [hres, Measure.smul_apply, smul_eq_mul]
      have hμFn : μneg Fn = (sphereMeasure p F) ^ Sᶜ.card := by
        dsimp only [μneg, Fn]
        unfold atomsMeasure
        rw [Measure.pi_pi]
        simp
      rw [hμFn, mul_comm δ]
      exact mul_le_mul_right (hslice Dpos hD) _
    · rw [Set.indicator_of_notMem hD]
      have hemp : Prod.mk Dpos ⁻¹' (BadS ∩ (GtopS ×ˢ Fn)) = ∅ := by
        ext Dneg; simp [hD]
      rw [hemp, measure_empty]
  calc ∫⁻ Dpos, μneg (Prod.mk Dpos ⁻¹' (BadS ∩ (GtopS ×ˢ Fn))) ∂μpos
      ≤ ∫⁻ Dpos, GtopS.indicator (fun _ => δ * μneg Fn) Dpos ∂μpos :=
        lintegral_mono hslice_eq
    _ = δ * μneg Fn * μpos GtopS := by
        rw [lintegral_indicator hGtop, lintegral_const, Measure.restrict_apply_univ]
    _ = δ * (μpos GtopS * μneg Fn) := by ring

end OverICARecoveryThreshold
