/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OverICARecoveryThreshold.Defs

/-!
# Linear Algebra, Spectral Properties, Gaussian/Spherical Invariance, and Moments

Establishes the foundational deterministic and probabilistic machinery for
`OverICARecoveryThreshold`:

1. Euclidean vector norms, Cauchy–Schwarz, triangle inequality, Frobenius inner
   product, objective normalization `G ↦ Ĝ`, and Program (13) invariance.
2. Spectral decomposition of real symmetric matrices, exact variational
   characterization of `lambdaMin` and `opNorm`, `PosSemidef ↔ 0 ≤ lambdaMin`,
   and Weyl's perturbation inequalities.
3. Explicit Gaussian density for `stdGauss p`, `O(p)` orthogonal invariance of
   `stdGauss p` and `sphereMeasure p`, and probability measure instances.
4. For bounded measurable `f` on `ℝ^p` and natural `m`, the radial-angular identity is
   `𝔼[‖g‖₂^{2m} f(unitNormalize g)] = (∏_{r < m} (p + 2r)) · 𝔼[f(d)]`
   for `g ~ stdGauss p` and `d ~ sphereMeasure p`. The module also gives Gaussian,
   chi-squared and spherical moments, including `𝔼[(X + 1)^m] ≤ 2^m m!`
   for `p ≥ 1`, unit `v`, `X = p (v · d)²` and `m ≥ 2`.
5. Gaussian linear and quadratic MGFs, 1D Gaussian tail bounds, and
   **Lemma 4.1(1)** (`Pr(‖g‖₂² ≤ p / 2) ≤ e^{-0.09 p}`).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Euclidean Geometry, Frobenius Inner Product, and Normalization -/

lemma euclidNormSq_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclidNormSq v :=
  Finset.sum_nonneg fun r _ => sq_nonneg (v r)

lemma euclidNormSq_eq_dotProduct {p : ℕ} (v : Fin p → ℝ) : euclidNormSq v = v ⬝ᵥ v := by
  simp [euclidNormSq, dotProduct, sq]

lemma euclidNormSq_eq_zero {p : ℕ} {v : Fin p → ℝ} : euclidNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext r
    have hle := Finset.single_le_sum (f := fun i : Fin p => (v i) ^ 2)
      (fun i _ => sq_nonneg (v i)) (Finset.mem_univ r)
    have hsq : (v r) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · intro h; subst h; simp [euclidNormSq]

lemma euclidNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {p : ℕ} (v : Fin p → ℝ) : (euclidNorm v) ^ 2 = euclidNormSq v :=
  Real.sq_sqrt (euclidNormSq_nonneg v)

lemma euclidNorm_eq_zero {p : ℕ} {v : Fin p → ℝ} : euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (euclidNormSq_nonneg v), euclidNormSq_eq_zero]

lemma euclidNorm_pos_of_ne_zero {p : ℕ} {v : Fin p → ℝ} (hv : v ≠ 0) : 0 < euclidNorm v :=
  lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm (mt euclidNorm_eq_zero.mp hv))

lemma euclidNormSq_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    euclidNormSq (c • v) = c ^ 2 * euclidNormSq v := by
  simp [euclidNormSq, mul_pow, Finset.mul_sum]

lemma euclidNorm_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm, euclidNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm]

lemma euclidNorm_eq_lpNorm {p : ℕ} (v : Fin p → ℝ) :
    euclidNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm, euclidNormSq, Real.norm_eq_abs, sq_abs]

lemma abs_dotProduct_le_euclidNorm_mul {p : ℕ} (u v : Fin p → ℝ) :
    |u ⬝ᵥ v| ≤ euclidNorm u * euclidNorm v := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin p))
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [euclidNorm_eq_lpNorm, dotProduct_comm] using h

lemma euclidNorm_add_le {p : ℕ} (u v : Fin p → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  simpa [euclidNorm_eq_lpNorm] using
    norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin p))
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))

lemma euclidNorm_sub_le {p : ℕ} (u v : Fin p → ℝ) :
    euclidNorm (u - v) ≤ euclidNorm u + euclidNorm v := by
  simpa [euclidNorm_eq_lpNorm] using
    norm_sub_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin p))
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))

lemma euclidNorm_neg {p : ℕ} (v : Fin p → ℝ) : euclidNorm (-v) = euclidNorm v := by
  simp [euclidNorm, euclidNormSq]

lemma euclidNormSq_mulVec_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (v : Fin p → ℝ) : euclidNormSq (O.mulVec v) = euclidNormSq v := by
  rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct]
  calc O.mulVec v ⬝ᵥ O.mulVec v
      = (v ᵥ* Oᵀ) ⬝ᵥ O.mulVec v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ Oᵀ.mulVec (O.mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ (Oᵀ * O).mulVec v := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ v := by rw [hO, Matrix.one_mulVec]

lemma euclidNorm_mulVec_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (v : Fin p → ℝ) : euclidNorm (O.mulVec v) = euclidNorm v := by
  simp [euclidNorm, euclidNormSq_mulVec_orth hO]

lemma mem_unitSphere_iff {p : ℕ} {v : Fin p → ℝ} : v ∈ unitSphere p ↔ euclidNormSq v = 1 := by
  simp only [unitSphere, Set.mem_ofPred_eq, euclidNorm]
  constructor
  · intro h; have := congrArg (fun x => x ^ 2) h; simpa [Real.sq_sqrt (euclidNormSq_nonneg v)] using this
  · intro h; rw [h, Real.sqrt_one]

lemma euclidNormSq_piSingle_one {p : ℕ} (i : Fin p) :
    euclidNormSq (Pi.single i (1 : ℝ)) = 1 := by
  simp [euclidNormSq, Pi.single_apply]

lemma piSingle_one_mem_unitSphere {p : ℕ} (i : Fin p) :
    Pi.single i (1 : ℝ) ∈ unitSphere p :=
  mem_unitSphere_iff.mpr (euclidNormSq_piSingle_one i)

lemma unitNormalize_mem_unitSphere {p : ℕ} (hp : 0 < p) (g : Fin p → ℝ) :
    unitNormalize g ∈ unitSphere p := by
  unfold unitNormalize
  split_ifs with h0
  · exact piSingle_one_mem_unitSphere ⟨0, hp⟩
  · rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_smul, abs_inv,
      abs_of_nonneg (euclidNorm_nonneg g), inv_mul_cancel₀ h0]

lemma unitNormalize_of_ne_zero {p : ℕ} {g : Fin p → ℝ} (hg : g ≠ 0) :
    unitNormalize g = (euclidNorm g)⁻¹ • g := by
  unfold unitNormalize
  have h0 : euclidNorm g ≠ 0 := mt euclidNorm_eq_zero.mp hg
  exact ite_eq_right_iff.mpr fun h => absurd h h0

lemma unitNormalize_smul_pos {p : ℕ} {c : ℝ} (hc : 0 < c) (g : Fin p → ℝ) :
    unitNormalize (c • g) = unitNormalize g := by
  by_cases hg : g = 0
  · subst hg; simp [unitNormalize]
  · have hcg : c • g ≠ 0 := smul_ne_zero (ne_of_gt hc) hg
    rw [unitNormalize_of_ne_zero hcg, unitNormalize_of_ne_zero hg,
      euclidNorm_smul, abs_of_pos hc, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hc), mul_one]

lemma unitNormalize_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    {g : Fin p → ℝ} (hg : g ≠ 0) :
    unitNormalize (O.mulVec g) = O.mulVec (unitNormalize g) := by
  have hOg : O.mulVec g ≠ 0 := by
    intro h0
    have h1 := euclidNorm_mulVec_orth hO g
    rw [h0, euclidNorm_eq_zero.mpr rfl] at h1
    exact hg (euclidNorm_eq_zero.mp h1.symm)
  rw [unitNormalize_of_ne_zero hOg, unitNormalize_of_ne_zero hg,
    euclidNorm_mulVec_orth hO, Matrix.mulVec_smul]

lemma euclidNormSq_continuous (p : ℕ) : Continuous (euclidNormSq (p := p)) := by
  unfold euclidNormSq
  fun_prop

lemma euclidNorm_continuous (p : ℕ) : Continuous (euclidNorm (p := p)) := by
  unfold euclidNorm
  exact Real.continuous_sqrt.comp (euclidNormSq_continuous p)

lemma unitNormalize_measurable (p : ℕ) : Measurable (unitNormalize (p := p)) := by
  unfold unitNormalize
  have hnorm : Measurable (euclidNorm (p := p)) := (euclidNorm_continuous p).measurable
  have hset : MeasurableSet {g : Fin p → ℝ | euclidNorm g = 0} :=
    hnorm (measurableSet_singleton 0)
  refine Measurable.ite hset measurable_const ?_
  exact measurable_pi_iff.mpr fun r =>
    (hnorm.inv).mul (measurable_pi_apply r)

lemma rankOneMat_isHermitian {p : ℕ} (d : Fin p → ℝ) : (rankOneMat d).IsHermitian := by
  ext a b
  simp [rankOneMat, Matrix.conjTranspose_apply, mul_comm]

lemma rankOneMat_posSemidef {p : ℕ} (d : Fin p → ℝ) : (rankOneMat d).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rankOneMat_isHermitian d, fun x => ?_⟩
  have h : star x ⬝ᵥ (rankOneMat d).mulVec x = (∑ a : Fin p, x a * d a) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h]; exact sq_nonneg _

lemma rankOneMat_trace {p : ℕ} (d : Fin p → ℝ) : (rankOneMat d).trace = euclidNormSq d := by
  simp [Matrix.trace, Matrix.diag, rankOneMat, euclidNormSq, sq]

lemma frobInner_eq_sum {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    frobInner A B = ∑ a : Fin p, ∑ b : Fin p, A a b * B a b := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobInner_comm {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

lemma frobInner_add_left {p : ℕ} (A B C : Matrix (Fin p) (Fin p) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner_eq_sum, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right {p : ℕ} (A B C : Matrix (Fin p) (Fin p) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner_eq_sum, mul_add, Finset.sum_add_distrib]

lemma frobInner_sub_left {p : ℕ} (A B C : Matrix (Fin p) (Fin p) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner_eq_sum, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_sub_right {p : ℕ} (A B C : Matrix (Fin p) (Fin p) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner_eq_sum, mul_sub, Finset.sum_sub_distrib]

lemma frobInner_smul_left {p : ℕ} (c : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_eq_sum, mul_assoc, Finset.mul_sum]

lemma frobInner_smul_right {p : ℕ} (c : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

lemma frobInner_sum_right {p : ℕ} {ι : Type*} (s : Finset ι) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : ι → Matrix (Fin p) (Fin p) ℝ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_right, ih, Finset.sum_insert ha]

lemma frobInner_one_left {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    frobInner 1 B = B.trace := by
  simp [frobInner]

lemma frobInner_transpose_left {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (hB : B.IsHermitian) : frobInner Aᵀ B = frobInner A B := by
  have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB
  simp only [frobInner_eq_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hab : B b a = B a b := congrFun (congrFun hBt a) b
  rw [hab]

lemma frobInner_symPart_left {p : ℕ} (G B : Matrix (Fin p) (Fin p) ℝ)
    (hB : B.IsHermitian) : frobInner (symPart G) B = frobInner G B := by
  rw [symPart, frobInner_smul_left, frobInner_add_left, frobInner_transpose_left G B hB]
  ring

lemma frobInner_rankOneMat {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ) :
    frobInner G (rankOneMat d) = d ⬝ᵥ G.mulVec d := by
  simp only [frobInner_eq_sum, rankOneMat, Matrix.of_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma frobNormSq_eq_sum {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq A = ∑ a : Fin p, ∑ b : Fin p, (A a b) ^ 2 := by
  simp [frobNormSq, frobInner_eq_sum, sq]

lemma frobNormSq_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

lemma frobNormSq_eq_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext a b
    rw [frobNormSq_eq_sum] at h
    have h1 : (∑ b' : Fin p, (A a b') ^ 2) = 0 :=
      le_antisymm (h ▸ Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        (Finset.mem_univ a)) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have h2 : (A a b) ^ 2 = 0 :=
      le_antisymm (h1 ▸ Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ b))
        (sq_nonneg _)
    exact sq_eq_zero_iff.mp h2
  · intro h; subst h; simp [frobNormSq, frobInner]

lemma frobNormSq_smul {p : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  rw [frobNormSq, frobNormSq, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, sq]

lemma frobNormSq_conj_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq (O * A * Oᵀ) = frobNormSq A := by
  unfold frobNormSq frobInner
  calc ((O * A * Oᵀ)ᵀ * (O * A * Oᵀ)).trace
      = (O * Aᵀ * (Oᵀ * O) * A * Oᵀ).trace := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((O * (Aᵀ * A)) * Oᵀ).trace := by rw [hO, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = (Oᵀ * (O * (Aᵀ * A))).trace := Matrix.trace_mul_comm _ _
    _ = ((Oᵀ * O) * (Aᵀ * A)).trace := by rw [Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hO, Matrix.one_mul]

lemma symPart_isHermitian {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : (symPart G).IsHermitian := by
  ext a b
  simp [symPart, Matrix.conjTranspose_apply]
  ring

lemma symPart_trace {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : (symPart G).trace = G.trace := by
  simp [symPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose]
  ring

lemma traceFreePart_isHermitian {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (traceFreePart G).IsHermitian := by
  ext a b
  have hsym := congrFun (congrFun (symPart_isHermitian G) a) b
  simp only [traceFreePart, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, star_trivial] at hsym ⊢
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hsym, hab, hba]

lemma traceFreePart_trace {p : ℕ} (hp : 0 < p) (G : Matrix (Fin p) (Fin p) ℝ) :
    (traceFreePart G).trace = 0 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  simp [traceFreePart, Matrix.trace_sub, symPart_trace, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, div_mul_cancel₀ _ hpR]

lemma traceFreePart_ne_zero_of_nonScalarSym {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : NonScalarSym G) : traceFreePart G ≠ 0 := by
  intro h0
  apply hG
  refine ⟨G.trace / (p : ℝ), sub_eq_zero.mp h0⟩

lemma frobNormSq_traceFreePart_eq {p : ℕ} (hp : 0 < p) (G : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq (traceFreePart G) = frobNormSq (symPart G) - G.trace ^ 2 / (p : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have h1 : frobInner (symPart G) (1 : Matrix (Fin p) (Fin p) ℝ) = G.trace := by
    rw [frobInner_comm, frobInner_one_left, symPart_trace]
  have h2 : frobInner (1 : Matrix (Fin p) (Fin p) ℝ) 1 = (p : ℝ) := by
    rw [frobInner_one_left, Matrix.trace_one, Fintype.card_fin]
  unfold frobNormSq traceFreePart
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
    frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
    h1, frobInner_comm (1 : Matrix _ _ ℝ), h1, h2]
  field_simp [hpR]
  ring

lemma sigmaG_pos {p : ℕ} (hp : 0 < p) {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : NonScalarSym G) : 0 < sigmaG G := by
  unfold sigmaG
  apply Real.sqrt_pos.mpr
  have hfn : 0 < frobNormSq (traceFreePart G) :=
    lt_of_le_of_ne (frobNormSq_nonneg _)
      (Ne.symm (mt frobNormSq_eq_zero.mp (traceFreePart_ne_zero_of_nonScalarSym hG)))
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  positivity

lemma normG_isHermitian {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : (normG G).IsHermitian := by
  ext a b
  have h := congrFun (congrFun (traceFreePart_isHermitian G) a) b
  simpa [normG, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial] using
    congrArg ((sigmaG G)⁻¹ * ·) h

lemma normG_trace {p : ℕ} (hp : 0 < p) (G : Matrix (Fin p) (Fin p) ℝ) :
    (normG G).trace = 0 := by
  simp [normG, Matrix.trace_smul, traceFreePart_trace hp]

lemma normG_frobNormSq {p : ℕ} (hp : 0 < p) {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : NonScalarSym G) :
    frobNormSq (normG G) = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
  have hσ : 0 < sigmaG G := sigmaG_pos hp hG
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsq : (sigmaG G) ^ 2 =
      2 / ((p : ℝ) * ((p : ℝ) + 2)) * frobNormSq (traceFreePart G) := by
    unfold sigmaG
    rw [Real.sq_sqrt (by have := frobNormSq_nonneg (traceFreePart G); positivity)]
  rw [normG, frobNormSq_smul, inv_pow, hsq]
  have hfn : frobNormSq (traceFreePart G) ≠ 0 :=
    mt frobNormSq_eq_zero.mp (traceFreePart_ne_zero_of_nonScalarSym hG)
  field_simp [hfn, ne_of_gt hpR]

lemma frobInner_eq_sigmaG_normG {p : ℕ} (hp : 0 < p) {G B : Matrix (Fin p) (Fin p) ℝ}
    (hG : NonScalarSym G) (hB : B.IsHermitian) (hBtr : B.trace = 1) :
    frobInner G B = sigmaG G * frobInner (normG G) B + G.trace / (p : ℝ) := by
  have hσ : sigmaG G ≠ 0 := ne_of_gt (sigmaG_pos hp hG)
  have h1 : frobInner (normG G) B = (sigmaG G)⁻¹ * (frobInner G B - G.trace / (p : ℝ)) := by
    rw [normG, frobInner_smul_left, traceFreePart, frobInner_sub_left,
      frobInner_symPart_left G B hB, frobInner_smul_left, frobInner_one_left, hBtr, mul_one]
  rw [h1]
  field_simp [hσ]
  ring

lemma rankOneMat_mem_spectrahedron {p k : ℕ} {D : Fin k → Fin p → ℝ}
    (hD : ∀ i, D i ∈ unitSphere p) (i : Fin k) :
    rankOneMat (D i) ∈ spectrahedron D := by
  refine ⟨Submodule.subset_span ⟨i, rfl⟩, ?_, rankOneMat_posSemidef (D i)⟩
  rw [rankOneMat_trace, mem_unitSphere_iff.mp (hD i)]

lemma recoversAtom_iff_normG {p k : ℕ} (hp : 0 < p) {D : Fin k → Fin p → ℝ}
    (hD : ∀ i, D i ∈ unitSphere p) {G : Matrix (Fin p) (Fin p) ℝ} (hG : NonScalarSym G) :
    RecoversAnAtom D G ↔ RecoversAnAtom D (normG G) := by
  have hσ : 0 < sigmaG G := sigmaG_pos hp hG
  constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, fun B hB => ?_⟩
  · have hle := hj B hB
    have hBj := rankOneMat_mem_spectrahedron hD j
    rw [frobInner_eq_sigmaG_normG hp hG hB.2.2.isHermitian hB.2.1,
      frobInner_eq_sigmaG_normG hp hG hBj.2.2.isHermitian hBj.2.1] at hle
    nlinarith
  · have hle := hj B hB
    have hBj := rankOneMat_mem_spectrahedron hD j
    rw [frobInner_eq_sigmaG_normG hp hG hB.2.2.isHermitian hB.2.1,
      frobInner_eq_sigmaG_normG hp hG hBj.2.2.isHermitian hBj.2.1]
    nlinarith

lemma recoversAtom_iff_symPart {p k : ℕ} {D : Fin k → Fin p → ℝ}
    (hD : ∀ i, D i ∈ unitSphere p) (G : Matrix (Fin p) (Fin p) ℝ) :
    RecoversAnAtom D G ↔ RecoversAnAtom D (symPart G) := by
  constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, fun B hB => ?_⟩
  · have hBj := rankOneMat_mem_spectrahedron hD j
    rw [frobInner_symPart_left G B hB.2.2.isHermitian,
      frobInner_symPart_left G _ hBj.2.2.isHermitian]
    exact hj B hB
  · have hBj := rankOneMat_mem_spectrahedron hD j
    have hle := hj B hB
    rwa [frobInner_symPart_left G B hB.2.2.isHermitian,
      frobInner_symPart_left G _ hBj.2.2.isHermitian] at hle

lemma recoversAtom_smul_pos {p k : ℕ} {D : Fin k → Fin p → ℝ}
    {c : ℝ} (hc : 0 < c) (G : Matrix (Fin p) (Fin p) ℝ) :
    RecoversAnAtom D (c • G) ↔ RecoversAnAtom D G := by
  constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, fun B hB => ?_⟩
  · have hle := hj B hB
    rw [frobInner_smul_left, frobInner_smul_left] at hle
    exact le_of_mul_le_mul_left hle hc
  · rw [frobInner_smul_left, frobInner_smul_left]
    exact mul_le_mul_of_nonneg_left (hj B hB) (le_of_lt hc)

lemma not_recoversAtom_iff_exists_strict {p k : ℕ} (hk : 1 ≤ k) {D : Fin k → Fin p → ℝ}
    (G : Matrix (Fin p) (Fin p) ℝ) :
    ¬ RecoversAnAtom D G ↔
      ∃ B ∈ spectrahedron D, ∀ i : Fin k, frobInner G (rankOneMat (D i)) < frobInner G B := by
  constructor
  · intro hnot
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin k => frobInner G (rankOneMat (D i))) hne
    have hjnot : ¬ ∀ B ∈ spectrahedron D, frobInner G B ≤ frobInner G (rankOneMat (D j)) :=
      fun h => hnot ⟨j, h⟩
    push Not at hjnot
    obtain ⟨B, hB, hlt⟩ := hjnot
    exact ⟨B, hB, fun i => lt_of_le_of_lt (hjmax i (Finset.mem_univ i)) hlt⟩
  · rintro ⟨B, hB, hstrict⟩ ⟨j, hj⟩
    exact not_lt_of_ge (hj B hB) (hstrict j)

/-! ## 2. Spectral Decomposition, `lambdaMin`, `opNorm`, and Weyl Inequalities -/

/-- Orthogonal spectral decomposition `A = U * diag(μ) * Uᵀ` for any real symmetric matrix `A`. -/
lemma isHermitian_spectral_decomp {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * Matrix.diagonal μ * Uᵀ := by
  let U : Matrix (Fin p) (Fin p) ℝ := (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hU_mem := hA.eigenvectorUnitary.property
  have hU1 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hU2 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hU_mem)
  refine ⟨U, hA.eigenvalues, hU1, hU2, ?_⟩
  have hspec := hA.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

lemma bddAbove_opNorm_set {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    BddAbove {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm (A.mulVec v)} := by
  refine ⟨Real.sqrt (frobNormSq A), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hvsq : euclidNormSq v = 1 := mem_unitSphere_iff.mp hv
  rw [euclidNorm]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq, frobNormSq_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcs := abs_dotProduct_le_euclidNorm_mul (fun b => A a b) v
  have h1 : (A.mulVec v a) ^ 2 ≤ euclidNormSq (fun b => A a b) * euclidNormSq v := by
    have h2 : |A.mulVec v a| ^ 2 ≤ (euclidNorm (fun b => A a b) * euclidNorm v) ^ 2 := by
      have habs : |A.mulVec v a| ≤ euclidNorm (fun b => A a b) * euclidNorm v := by
        simpa [Matrix.mulVec, dotProduct] using hcs
      nlinarith [abs_nonneg (A.mulVec v a), euclidNorm_nonneg (fun b => A a b),
        euclidNorm_nonneg v]
    rw [sq_abs, mul_pow, euclidNorm_sq, euclidNorm_sq] at h2
    exact h2
  rw [hvsq, mul_one] at h1
  exact h1

lemma opNorm_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ opNorm A := by
  unfold opNorm
  by_cases hp : 0 < p
  · have hmem : euclidNorm (A.mulVec (Pi.single ⟨0, hp⟩ 1)) ∈
        {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm (A.mulVec v)} :=
      ⟨Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, rfl⟩
    exact le_trans (euclidNorm_nonneg _) (le_csSup (bddAbove_opNorm_set A) hmem)
  · have hemp : {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm (A.mulVec v)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v hv
      have h0 : p = 0 := by omega
      subst h0
      have hv1 := mem_unitSphere_iff.mp hv
      simp [euclidNormSq] at hv1
    rw [hemp, Real.sSup_empty]

lemma euclidNorm_mulVec_le_opNorm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    euclidNorm (A.mulVec v) ≤ opNorm A * euclidNorm v := by
  by_cases hv : v = 0
  · subst hv; simp [euclidNorm_eq_zero.mpr rfl]
  · have hpos : 0 < euclidNorm v := euclidNorm_pos_of_ne_zero hv
    let u := (euclidNorm v)⁻¹ • v
    have hu : u ∈ unitSphere p := by
      rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_smul, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hle : euclidNorm (A.mulVec u) ≤ opNorm A :=
      le_csSup (bddAbove_opNorm_set A) ⟨u, hu, rfl⟩
    have hscale : euclidNorm (A.mulVec u) = (euclidNorm v)⁻¹ * euclidNorm (A.mulVec v) := by
      simp only [u, Matrix.mulVec_smul, euclidNorm_smul, abs_inv, abs_of_pos hpos]
    rw [hscale] at hle
    calc euclidNorm (A.mulVec v)
        = (euclidNorm v) * ((euclidNorm v)⁻¹ * euclidNorm (A.mulVec v)) := by
            field_simp [ne_of_gt hpos]
      _ ≤ euclidNorm v * opNorm A := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
      _ = opNorm A * euclidNorm v := mul_comm _ _

lemma opNorm_le_sqrt_frobNormSq {p : ℕ} (hp : 0 < p) (A : Matrix (Fin p) (Fin p) ℝ) :
    opNorm A ≤ Real.sqrt (frobNormSq A) := by
  unfold opNorm
  refine csSup_le ⟨euclidNorm (A.mulVec (Pi.single ⟨0, hp⟩ 1)),
    ⟨Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, rfl⟩⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  have hvsq : euclidNormSq v = 1 := mem_unitSphere_iff.mp hv
  rw [euclidNorm]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq, frobNormSq_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcs := abs_dotProduct_le_euclidNorm_mul (fun b => A a b) v
  have h2 : |A.mulVec v a| ^ 2 ≤ (euclidNorm (fun b => A a b) * euclidNorm v) ^ 2 := by
    have habs : |A.mulVec v a| ≤ euclidNorm (fun b => A a b) * euclidNorm v := by
      simpa [Matrix.mulVec, dotProduct] using hcs
    nlinarith [abs_nonneg (A.mulVec v a), euclidNorm_nonneg (fun b => A a b),
      euclidNorm_nonneg v]
  rw [sq_abs, mul_pow, euclidNorm_sq, euclidNorm_sq, hvsq, mul_one] at h2
  exact h2

lemma abs_quadForm_le_opNorm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    |v ⬝ᵥ A.mulVec v| ≤ opNorm A * euclidNormSq v := by
  calc |v ⬝ᵥ A.mulVec v|
      ≤ euclidNorm v * euclidNorm (A.mulVec v) := abs_dotProduct_le_euclidNorm_mul v (A.mulVec v)
    _ ≤ euclidNorm v * (opNorm A * euclidNorm v) :=
        mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le_opNorm A v) (euclidNorm_nonneg v)
    _ = opNorm A * (euclidNorm v) ^ 2 := by ring
    _ = opNorm A * euclidNormSq v := by rw [euclidNorm_sq]

lemma opNorm_add_le {p : ℕ} (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  refine csSup_le ⟨euclidNorm ((A + B).mulVec (Pi.single ⟨0, hp⟩ 1)),
    ⟨Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, rfl⟩⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  rw [Matrix.add_mulVec]
  calc euclidNorm (A.mulVec v + B.mulVec v)
      ≤ euclidNorm (A.mulVec v) + euclidNorm (B.mulVec v) := euclidNorm_add_le _ _
    _ ≤ opNorm A * euclidNorm v + opNorm B * euclidNorm v :=
        add_le_add (euclidNorm_mulVec_le_opNorm A v) (euclidNorm_mulVec_le_opNorm B v)
    _ = opNorm A + opNorm B := by rw [hv]; ring

lemma opNorm_smul {p : ℕ} (hp : 0 < p) (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    opNorm (c • A) = |c| * opNorm A := by
  apply le_antisymm
  · change sSup {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm ((c • A).mulVec v)} ≤ |c| * opNorm A
    refine csSup_le ⟨euclidNorm ((c • A).mulVec (Pi.single ⟨0, hp⟩ 1)),
      ⟨Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, rfl⟩⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    rw [Matrix.smul_mulVec, euclidNorm_smul]
    have hle := euclidNorm_mulVec_le_opNorm A v
    rw [hv, mul_one] at hle
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [opNorm_nonneg]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      unfold opNorm
      refine csSup_le ⟨euclidNorm (A.mulVec (Pi.single ⟨0, hp⟩ 1)),
        ⟨Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, rfl⟩⟩ ?_
      rintro r ⟨v, hv, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hmem : |c| * euclidNorm (A.mulVec v) ∈
          {r : ℝ | ∃ w ∈ unitSphere p, r = euclidNorm ((c • A).mulVec w)} :=
        ⟨v, hv, by rw [Matrix.smul_mulVec, euclidNorm_smul]⟩
      exact le_csSup (bddAbove_opNorm_set (c • A)) hmem

lemma opNorm_neg {p : ℕ} (hp : 0 < p) (A : Matrix (Fin p) (Fin p) ℝ) :
    opNorm (-A) = opNorm A := by
  simpa using opNorm_smul hp (-1) A

lemma opNorm_sub_le {p : ℕ} (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg]
  exact le_trans (opNorm_add_le hp A (-B)) (by rw [opNorm_neg hp])

lemma opNorm_one {p : ℕ} (hp : 0 < p) : opNorm (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  have he : euclidNorm ((1 : Matrix (Fin p) (Fin p) ℝ).mulVec (Pi.single ⟨0, hp⟩ 1)) = 1 := by
    rw [Matrix.one_mulVec]
    exact piSingle_one_mem_unitSphere ⟨0, hp⟩
  apply le_antisymm
  · refine csSup_le ⟨1, Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, he.symm⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    rw [Matrix.one_mulVec, hv]
  · exact le_csSup (bddAbove_opNorm_set 1)
      ⟨Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, he.symm⟩

lemma opNorm_sub_ge_abs_sub {p : ℕ} (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    |opNorm A - opNorm B| ≤ opNorm (A - B) := by
  rw [abs_le]
  constructor
  · have h := opNorm_add_le hp (B - A) A
    rw [sub_add_cancel, show B - A = -(A - B) by abel, opNorm_neg hp] at h
    linarith
  · have h := opNorm_add_le hp (A - B) B
    rw [sub_add_cancel] at h
    linarith

lemma bddBelow_lambdaMin_set {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    BddBelow {r : ℝ | ∃ v ∈ unitSphere p, r = v ⬝ᵥ B.mulVec v} := by
  refine ⟨-opNorm B, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h := abs_quadForm_le_opNorm B v
  rw [mem_unitSphere_iff.mp hv, mul_one, abs_le] at h
  exact h.1

lemma lambdaMin_le_quadForm {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) {v : Fin p → ℝ}
    (hv : v ∈ unitSphere p) : lambdaMin B ≤ v ⬝ᵥ B.mulVec v :=
  csInf_le (bddBelow_lambdaMin_set B) ⟨v, hv, rfl⟩

lemma lambdaMin_mul_le_quadForm {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    lambdaMin B * euclidNormSq v ≤ v ⬝ᵥ B.mulVec v := by
  by_cases hv : v = 0
  · subst hv; simp [euclidNormSq]
  · have hpos : 0 < euclidNorm v := euclidNorm_pos_of_ne_zero hv
    let u := (euclidNorm v)⁻¹ • v
    have hu : u ∈ unitSphere p := by
      rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_smul, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hle := lambdaMin_le_quadForm B hu
    have hq : u ⬝ᵥ B.mulVec u = (euclidNormSq v)⁻¹ * (v ⬝ᵥ B.mulVec v) := by
      simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← sq, inv_pow, euclidNorm_sq]
    rw [hq] at hle
    have hsqpos : 0 < euclidNormSq v := by
      rw [← euclidNorm_sq]; exact sq_pos_of_pos hpos
    calc lambdaMin B * euclidNormSq v
        ≤ ((euclidNormSq v)⁻¹ * (v ⬝ᵥ B.mulVec v)) * euclidNormSq v :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hsqpos)
      _ = v ⬝ᵥ B.mulVec v := by field_simp [ne_of_gt hsqpos]

lemma le_lambdaMin_iff {p : ℕ} (hp : 0 < p) (B : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) :
    c ≤ lambdaMin B ↔ ∀ v ∈ unitSphere p, c ≤ v ⬝ᵥ B.mulVec v := by
  constructor
  · intro hc v hv; exact le_trans hc (lambdaMin_le_quadForm B hv)
  · intro h
    refine le_csInf ⟨Pi.single ⟨0, hp⟩ 1 ⬝ᵥ B.mulVec (Pi.single ⟨0, hp⟩ 1),
      Pi.single ⟨0, hp⟩ 1, piSingle_one_mem_unitSphere ⟨0, hp⟩, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    exact h v hv

lemma posSemidef_iff_lambdaMin_nonneg {p : ℕ} (hp : 0 < p) {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) : B.PosSemidef ↔ 0 ≤ lambdaMin B := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, le_lambdaMin_iff hp]
  constructor
  · intro ⟨_, hpsd⟩ v _
    simpa using hpsd v
  · intro h
    refine ⟨hB, fun v => ?_⟩
    have hle := lambdaMin_mul_le_quadForm B v
    have h0 : 0 ≤ lambdaMin B := (le_lambdaMin_iff hp B 0).mpr h
    have hmul : 0 ≤ lambdaMin B * euclidNormSq v := mul_nonneg h0 (euclidNormSq_nonneg v)
    simpa using le_trans hmul hle

lemma lambdaMin_add_ge {p : ℕ} (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    lambdaMin A + lambdaMin B ≤ lambdaMin (A + B) := by
  rw [le_lambdaMin_iff hp]
  intro v hv
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_le_add (lambdaMin_le_quadForm A hv) (lambdaMin_le_quadForm B hv)

lemma lambdaMin_smul_nonneg {p : ℕ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (B : Matrix (Fin p) (Fin p) ℝ) :
    c * lambdaMin B ≤ lambdaMin (c • B) := by
  rw [le_lambdaMin_iff hp]
  intro v hv
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (lambdaMin_le_quadForm B hv) hc

lemma lambdaMin_ge_neg_opNorm {p : ℕ} (hp : 0 < p) (B : Matrix (Fin p) (Fin p) ℝ) :
    -opNorm B ≤ lambdaMin B := by
  rw [le_lambdaMin_iff hp]
  intro v hv
  have h := abs_quadForm_le_opNorm B v
  rw [mem_unitSphere_iff.mp hv, mul_one, abs_le] at h
  exact h.1

lemma lambdaMin_add_ge_sub_opNorm {p : ℕ} (hp : 0 < p) (A E : Matrix (Fin p) (Fin p) ℝ) :
    lambdaMin A - opNorm E ≤ lambdaMin (A + E) := by
  have h1 := lambdaMin_add_ge hp A E
  have h2 := lambdaMin_ge_neg_opNorm hp E
  linarith

lemma lambdaMin_sub_opNorm_ge {p : ℕ} (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    lambdaMin B - opNorm (A - B) ≤ lambdaMin A := by
  have h := lambdaMin_add_ge_sub_opNorm hp B (A - B)
  rwa [add_sub_cancel] at h

lemma lambdaMin_one {p : ℕ} (hp : 0 < p) : lambdaMin (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  apply le_antisymm
  · have h := lambdaMin_le_quadForm (1 : Matrix (Fin p) (Fin p) ℝ)
      (piSingle_one_mem_unitSphere ⟨0, hp⟩)
    simpa [Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct, euclidNormSq_piSingle_one] using h
  · rw [le_lambdaMin_iff hp]
    intro v hv
    rw [Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv]

lemma lambdaMin_sub_scalar {p : ℕ} (hp : 0 < p) (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) :
    lambdaMin (A - c • 1) = lambdaMin A - c := by
  apply le_antisymm
  · have h : lambdaMin (A - c • 1) + c ≤ lambdaMin A := by
      rw [le_lambdaMin_iff hp]
      intro v hv
      have h1 := lambdaMin_le_quadForm (A - c • 1) hv
      have hq : v ⬝ᵥ (A - c • 1).mulVec v = v ⬝ᵥ A.mulVec v - c := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv,
          mul_one]
      linarith
    linarith
  · rw [le_lambdaMin_iff hp]
    intro v hv
    have h := lambdaMin_le_quadForm A hv
    have hq : v ⬝ᵥ (A - c • 1).mulVec v = v ⬝ᵥ A.mulVec v - c := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, ← euclidNormSq_eq_dotProduct, mem_unitSphere_iff.mp hv,
        mul_one]
    linarith

lemma lambdaMin_conj_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    lambdaMin (O * A * Oᵀ) = lambdaMin A := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  unfold lambdaMin
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Oᵀ.mulVec v, ?_, ?_⟩
    · rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_mulVec_orth (by simpa using hO'), hv]
    · calc v ⬝ᵥ (O * A * Oᵀ).mulVec v
          = v ⬝ᵥ O.mulVec (A.mulVec (Oᵀ.mulVec v)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (v ᵥ* O) ⬝ᵥ A.mulVec (Oᵀ.mulVec v) := Matrix.dotProduct_mulVec _ _ _
        _ = Oᵀ.mulVec v ⬝ᵥ A.mulVec (Oᵀ.mulVec v) := by rw [Matrix.mulVec_transpose]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨O.mulVec w, ?_, ?_⟩
    · rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_mulVec_orth hO, hw]
    · symm
      calc O.mulVec w ⬝ᵥ (O * A * Oᵀ).mulVec (O.mulVec w)
          = O.mulVec w ⬝ᵥ (O * A * Oᵀ * O).mulVec w := by rw [Matrix.mulVec_mulVec]
        _ = O.mulVec w ⬝ᵥ (O * A * (Oᵀ * O)).mulVec w := by rw [Matrix.mul_assoc]
        _ = O.mulVec w ⬝ᵥ O.mulVec (A.mulVec w) := by
            rw [hO, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = (w ᵥ* Oᵀ) ⬝ᵥ O.mulVec (A.mulVec w) := by rw [Matrix.vecMul_transpose]
        _ = w ⬝ᵥ (Oᵀ * O).mulVec (A.mulVec w) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ A.mulVec w := by rw [hO, Matrix.one_mulVec]

lemma opNorm_conj_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    opNorm (O * A * Oᵀ) = opNorm A := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  unfold opNorm
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Oᵀ.mulVec v, ?_, ?_⟩
    · rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_mulVec_orth (by simpa using hO'), hv]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, euclidNorm_mulVec_orth hO]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨O.mulVec w, ?_, ?_⟩
    · rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_mulVec_orth hO, hw]
    · symm
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hO, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        euclidNorm_mulVec_orth hO]

lemma lambdaMin_diagonal_ge {p : ℕ} (hp : 0 < p) (μ : Fin p → ℝ) (c : ℝ)
    (h : ∀ r : Fin p, c ≤ μ r) : c ≤ lambdaMin (Matrix.diagonal μ) := by
  rw [le_lambdaMin_iff hp]
  intro v hv
  have hvsq : ∑ r : Fin p, (v r) ^ 2 = 1 := mem_unitSphere_iff.mp hv
  have hq : v ⬝ᵥ (Matrix.diagonal μ).mulVec v = ∑ r : Fin p, μ r * (v r) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hq]
  calc c = ∑ r : Fin p, c * (v r) ^ 2 := by rw [← Finset.mul_sum, hvsq, mul_one]
    _ ≤ ∑ r : Fin p, μ r * (v r) ^ 2 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (h r) (sq_nonneg _)

lemma lambdaMin_diagonal_le {p : ℕ} (μ : Fin p → ℝ) (r : Fin p) :
    lambdaMin (Matrix.diagonal μ) ≤ μ r := by
  have h := lambdaMin_le_quadForm (Matrix.diagonal μ) (piSingle_one_mem_unitSphere r)
  simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using h

lemma opNorm_diagonal_eq_sup {p : ℕ} (_hp : 0 < p) (μ : Fin p → ℝ) :
    ∀ r : Fin p, |μ r| ≤ opNorm (Matrix.diagonal μ) := by
  intro r
  have h := euclidNorm_mulVec_le_opNorm (Matrix.diagonal μ) (Pi.single r 1)
  have h1 : euclidNorm (Pi.single r (1 : ℝ)) = 1 := piSingle_one_mem_unitSphere r
  have h2 : euclidNorm ((Matrix.diagonal μ).mulVec (Pi.single r 1)) = |μ r| := by
    rw [euclidNorm, euclidNormSq]
    have hsum : (∑ i : Fin p, ((Matrix.diagonal μ).mulVec (Pi.single r 1) i) ^ 2) = (μ r) ^ 2 := by
      simp [Matrix.mulVec_diagonal, Pi.single_apply]
    rw [hsum, Real.sqrt_sq_eq_abs]
  rw [h1, h2, mul_one] at h
  exact h

lemma opNorm_isHermitian_attained {p : ℕ} (hp : 0 < p) {E : Matrix (Fin p) (Fin p) ℝ}
    (hE : E.IsHermitian) :
    ∃ x ∈ unitSphere p, |x ⬝ᵥ E.mulVec x| = opNorm E := by
  obtain ⟨U, μ, hU1, _hU2, rfl⟩ := isHermitian_spectral_decomp hE
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ (fun r : Fin p => |μ r|) hne
  have hop_diag : opNorm (Matrix.diagonal μ) = |μ r₀| := by
    apply le_antisymm
    · refine csSup_le ⟨|μ r₀|, Pi.single r₀ 1, piSingle_one_mem_unitSphere r₀, by
        rw [euclidNorm, euclidNormSq]
        have : (∑ i : Fin p, ((Matrix.diagonal μ).mulVec (Pi.single r₀ 1) i) ^ 2) = (μ r₀) ^ 2 := by
          simp [Matrix.mulVec_diagonal, Pi.single_apply]
        rw [this, Real.sqrt_sq_eq_abs]⟩ ?_
      rintro r ⟨v, hv, rfl⟩
      rw [euclidNorm]
      have hvsq : ∑ i : Fin p, (v i) ^ 2 = 1 := mem_unitSphere_iff.mp hv
      have hsq : euclidNormSq ((Matrix.diagonal μ).mulVec v) ≤ |μ r₀| ^ 2 := by
        rw [euclidNormSq]
        calc ∑ i : Fin p, ((Matrix.diagonal μ).mulVec v i) ^ 2
            = ∑ i : Fin p, (μ i) ^ 2 * (v i) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec_diagonal]; ring
          _ ≤ ∑ i : Fin p, |μ r₀| ^ 2 * (v i) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi := hr₀ i (Finset.mem_univ i)
                have hsqi : (μ i) ^ 2 ≤ |μ r₀| ^ 2 := by
                  rw [← sq_abs (μ i)]
                  nlinarith [abs_nonneg (μ i), abs_nonneg (μ r₀)]
                exact mul_le_mul_of_nonneg_right hsqi (sq_nonneg _)
          _ = |μ r₀| ^ 2 := by rw [← Finset.mul_sum, hvsq, mul_one]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (abs_nonneg _))
    · exact opNorm_diagonal_eq_sup hp μ r₀
  let x := U.mulVec (Pi.single r₀ 1)
  refine ⟨x, ?_, ?_⟩
  · rw [unitSphere, Set.mem_ofPred_eq, euclidNorm_mulVec_orth hU1]
    exact piSingle_one_mem_unitSphere r₀
  · rw [opNorm_conj_orth hU1, hop_diag]
    have hq : x ⬝ᵥ (U * Matrix.diagonal μ * Uᵀ).mulVec x = μ r₀ := by
      dsimp only [x]
      calc U.mulVec (Pi.single r₀ 1) ⬝ᵥ (U * Matrix.diagonal μ * Uᵀ).mulVec (U.mulVec (Pi.single r₀ 1))
          = U.mulVec (Pi.single r₀ 1) ⬝ᵥ (U * Matrix.diagonal μ * Uᵀ * U).mulVec (Pi.single r₀ 1) := by
              rw [Matrix.mulVec_mulVec]
        _ = U.mulVec (Pi.single r₀ 1) ⬝ᵥ (U * Matrix.diagonal μ * (Uᵀ * U)).mulVec (Pi.single r₀ 1) := by
              rw [Matrix.mul_assoc]
        _ = U.mulVec (Pi.single r₀ 1) ⬝ᵥ U.mulVec ((Matrix.diagonal μ).mulVec (Pi.single r₀ 1)) := by
              rw [hU1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = (Pi.single r₀ 1 ᵥ* Uᵀ) ⬝ᵥ U.mulVec ((Matrix.diagonal μ).mulVec (Pi.single r₀ 1)) := by
              rw [Matrix.vecMul_transpose]
        _ = Pi.single r₀ 1 ⬝ᵥ (Uᵀ * U).mulVec ((Matrix.diagonal μ).mulVec (Pi.single r₀ 1)) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = Pi.single r₀ 1 ⬝ᵥ (Matrix.diagonal μ).mulVec (Pi.single r₀ 1) := by
              rw [hU1, Matrix.one_mulVec]
        _ = μ r₀ := by simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [hq]

lemma muNeg_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ muNeg A :=
  le_max_left _ _

lemma neg_muNeg_le_lambdaMin {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    -muNeg A ≤ lambdaMin A := by
  have h : -lambdaMin A ≤ muNeg A := le_max_right _ _
  linarith

lemma muNeg_le_opNorm {p : ℕ} (hp : 0 < p) (A : Matrix (Fin p) (Fin p) ℝ) :
    muNeg A ≤ opNorm A := by
  unfold muNeg
  exact max_le (opNorm_nonneg A) (by have := lambdaMin_ge_neg_opNorm hp A; linarith)

/-! ## 3. Standard Gaussian Measure `stdGauss`, Orthogonal Invariance, and `sphereMeasure` -/

/-- Explicit 1D standard Gaussian density `(2π)^{-1/2} exp(-x² / 2)`. -/
noncomputable def stdGaussPDF1 (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma stdGaussPDF1_pos (x : ℝ) : 0 < stdGaussPDF1 x := by
  unfold stdGaussPDF1
  have := Real.pi_pos
  positivity

lemma stdGaussPDF1_eq_gaussianPDFReal (x : ℝ) :
    stdGaussPDF1 x = gaussianPDFReal 0 1 x := by
  unfold stdGaussPDF1
  rw [gaussianPDFReal_def]
  simp [neg_div]

lemma gaussianReal_zero_one_eq_withDensity :
    gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (stdGaussPDF1 x)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1; funext x; rw [gaussianPDF_def, stdGaussPDF1_eq_gaussianPDFReal]

/-- Explicit `m`-dimensional standard Gaussian density `∏_r stdGaussPDF1 (g r)`. -/
noncomputable def stdGaussPDF (m : ℕ) (g : Fin m → ℝ) : ℝ :=
  ∏ r : Fin m, stdGaussPDF1 (g r)

lemma stdGaussPDF_nonneg (m : ℕ) (g : Fin m → ℝ) : 0 ≤ stdGaussPDF m g :=
  Finset.prod_nonneg fun r _ => (stdGaussPDF1_pos (g r)).le

lemma stdGaussPDF_eq_exp (m : ℕ) (g : Fin m → ℝ) :
    stdGaussPDF m g =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ m * Real.exp (-euclidNormSq g / 2) := by
  unfold stdGaussPDF stdGaussPDF1 euclidNormSq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma stdGaussPDF_continuous (m : ℕ) : Continuous (stdGaussPDF m) := by
  unfold stdGaussPDF stdGaussPDF1
  fun_prop

instance stdGauss_isProbabilityMeasure (m : ℕ) : IsProbabilityMeasure (stdGauss m) := by
  unfold stdGauss; infer_instance

instance sphereMeasure_isProbabilityMeasure (p : ℕ) : IsProbabilityMeasure (sphereMeasure p) := by
  unfold sphereMeasure
  exact ⟨by rw [Measure.map_apply (unitNormalize_measurable p) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

instance atomsMeasure_isProbabilityMeasure (p k : ℕ) : IsProbabilityMeasure (atomsMeasure p k) := by
  unfold atomsMeasure; infer_instance

instance gaussMatMeasure_isProbabilityMeasure (p : ℕ) :
    IsProbabilityMeasure (gaussMatMeasure p) := by
  unfold gaussMatMeasure; infer_instance

instance jointGaussMeasure_isProbabilityMeasure (p k : ℕ) :
    IsProbabilityMeasure (jointGaussMeasure p k) := by
  unfold jointGaussMeasure; infer_instance

instance jointRankOneMeasure_isProbabilityMeasure (p k : ℕ) :
    IsProbabilityMeasure (jointRankOneMeasure p k) := by
  unfold jointRankOneMeasure; infer_instance


lemma lintegral_fin_prod_eq_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → α → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmp : MeasurePreserving e.symm ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ))
        (Measure.pi μ) := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
    have hstep : ∫⁻ x : Fin (n + 1) → α, ∏ i, f i (x i) ∂Measure.pi μ =
        ∫⁻ p : α × (Fin n → α), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
          ∂(μ 0).prod (Measure.pi fun i : Fin n => μ i.succ) := by
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      refine lintegral_congr fun p => ?_
      simp [e, Fin.prod_univ_succ]
    have hprod_meas : Measurable (fun x : Fin n → α => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [hstep, MeasureTheory.lintegral_prod_mul (f := f 0)
      (g := fun x : Fin n → α => ∏ i : Fin n, f i.succ (x i))
      (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

lemma stdGauss_eq_withDensity (m : ℕ) :
    stdGauss m = (volume : Measure (Fin m → ℝ)).withDensity
      (fun g => ENNReal.ofReal (stdGaussPDF m g)) := by
  unfold stdGauss
  apply Measure.pi_eq
  intro s hs
  have hmeas_set : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hmeas_set, ← lintegral_indicator hmeas_set]
  have hprod_ind : ∀ g : Fin m → ℝ,
      (Set.univ.pi s).indicator (fun g => ENNReal.ofReal (stdGaussPDF m g)) g =
      ∏ r : Fin m, (s r).indicator (fun x => ENNReal.ofReal (stdGaussPDF1 x)) (g r) := by
    intro g
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg, stdGaussPDF,
        ENNReal.ofReal_prod_of_nonneg (fun r _ => (stdGaussPDF1_pos (g r)).le)]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Set.indicator_of_mem (hg r (Set.mem_univ r))]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_univ_pi, not_forall] at hg
      obtain ⟨r₀, hr₀⟩ := hg
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)
  simp_rw [hprod_ind]
  rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) from rfl]
  have hpi := lintegral_fin_prod_eq_prod (n := m) (μ := fun _ : Fin m => (volume : Measure ℝ))
    (fun r x => (s r).indicator (fun y => ENNReal.ofReal (stdGaussPDF1 y)) x)
    (fun r => ((Continuous.measurable (by unfold stdGaussPDF1; fun_prop)).ennreal_ofReal).indicator (hs r))
  rw [hpi]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [lintegral_indicator (hs r), gaussianReal_zero_one_eq_withDensity, withDensity_apply _ (hs r)]

lemma integral_stdGauss_eq_volume {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    ∫ g : Fin m → ℝ, f g ∂(stdGauss m) =
      ∫ g : Fin m → ℝ, stdGaussPDF m g * f g ∂(volume : Measure (Fin m → ℝ)) := by
  rw [stdGauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (stdGaussPDF_nonneg m g), smul_eq_mul]
  · exact (stdGaussPDF_continuous m).measurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma stdGauss_measurePreserving_orth {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : Oᵀ * O = 1) :
    MeasurePreserving (fun g : Fin m → ℝ => O.mulVec g) (stdGauss m) (stdGauss m) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let eO : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])
  have hdet_sq : O.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith
  have hdet_abs : |O.det| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have heO_meas : Measurable (eO : (Fin m → ℝ) → (Fin m → ℝ)) :=
    eO.toContinuousLinearEquiv.continuous.measurable
  have hvol_mp : MeasurePreserving eO (volume : Measure (Fin m → ℝ))
      (volume : Measure (Fin m → ℝ)) := by
    refine ⟨heO_meas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply heO_meas hs]
    have hpre := MeasureTheory.Measure.addHaar_preimage_linearEquiv
      (volume : Measure (Fin m → ℝ)) eO s
    have hdet_symm : |(LinearMap.det (eO.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))| = 1 := by
      have h1 : LinearMap.det (eO.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = Oᵀ.det := by
        simp [eO]
      rw [h1, Matrix.det_transpose, hdet_abs]
    rw [hpre, hdet_symm, ENNReal.ofReal_one, one_mul]
  have hpdf_inv : ∀ g : Fin m → ℝ, stdGaussPDF m (eO g) = stdGaussPDF m g := by
    intro g
    rw [stdGaussPDF_eq_exp, stdGaussPDF_eq_exp]
    congr 2
    simpa [eO, Matrix.toLin'_apply] using euclidNormSq_mulVec_orth hO g
  have hmeas : Measurable (fun g : Fin m → ℝ => O.mulVec g) := heO_meas
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs, stdGauss_eq_withDensity,
    withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hsymm_eq : (fun g => ENNReal.ofReal (stdGaussPDF m g)) =
      (fun g => ENNReal.ofReal (stdGaussPDF m (eO g))) := by
    funext g; rw [hpdf_inv g]
  conv_lhs => rw [hsymm_eq]
  exact hvol_mp.setLIntegral_comp_preimage_emb
    eO.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => ENNReal.ofReal (stdGaussPDF m y)) s

lemma stdGauss_integral_comp_orth {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1)
    (f : (Fin m → ℝ) → ℝ) :
    ∫ g : Fin m → ℝ, f (O.mulVec g) ∂(stdGauss m) = ∫ g : Fin m → ℝ, f g ∂(stdGauss m) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let eO : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])
  exact (stdGauss_measurePreserving_orth hO).integral_comp
    eO.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

lemma stdGauss_singleton_zero {p : ℕ} (hp : 0 < p) :
    stdGauss p ({0} : Set (Fin p → ℝ)) = 0 := by
  rw [stdGauss_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 : (volume : Measure (Fin p → ℝ)) {0} = 0 := by
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    exact measure_singleton 0
  simp [hvol0]

lemma stdGauss_ae_ne_zero {p : ℕ} (hp : 0 < p) :
    ∀ᵐ g : Fin p → ℝ ∂(stdGauss p), g ≠ 0 := by
  rw [ae_iff]
  simpa using stdGauss_singleton_zero hp

lemma sphereMeasure_support {p : ℕ} (hp : 0 < p) :
    sphereMeasure p (unitSphere p) = 1 := by
  unfold sphereMeasure
  have hmeas : MeasurableSet (unitSphere p) :=
    (euclidNorm_continuous p).measurable (measurableSet_singleton 1)
  rw [Measure.map_apply (unitNormalize_measurable p) hmeas]
  have hpre : unitNormalize ⁻¹' unitSphere p = Set.univ := by
    ext g; simp [unitNormalize_mem_unitSphere hp g]
  rw [hpre, measure_univ]

lemma sphereMeasure_ae_mem_unitSphere {p : ℕ} (hp : 0 < p) :
    ∀ᵐ d : Fin p → ℝ ∂(sphereMeasure p), d ∈ unitSphere p := by
  have hmeas : MeasurableSet (unitSphere p) :=
    (euclidNorm_continuous p).measurable (measurableSet_singleton 1)
  rw [ae_iff]
  change sphereMeasure p (unitSphere p)ᶜ = 0
  rw [measure_compl hmeas (measure_ne_top _ _), sphereMeasure_support hp,
    measure_univ, tsub_self]

lemma atomsMeasure_ae_mem_unitSphere {p k : ℕ} (hp : 0 < p) :
    ∀ᵐ D : Fin k → Fin p → ℝ ∂(atomsMeasure p k), ∀ i : Fin k, D i ∈ unitSphere p := by
  have hmeas : MeasurableSet (unitSphere p) :=
    (euclidNorm_continuous p).measurable (measurableSet_singleton 1)
  have hpi : atomsMeasure p k (Set.univ.pi fun _ : Fin k => unitSphere p) = 1 := by
    unfold atomsMeasure
    rw [Measure.pi_pi]
    simp [sphereMeasure_support hp]
  have hset : MeasurableSet (Set.univ.pi fun _ : Fin k => unitSphere p) :=
    MeasurableSet.univ_pi fun _ => hmeas
  have hcompl : atomsMeasure p k ((Set.univ.pi fun _ : Fin k => unitSphere p)ᶜ) = 0 := by
    rw [measure_compl hset (measure_ne_top _ _), hpi, measure_univ, tsub_self]
  rw [ae_iff]
  convert hcompl using 2
  ext D
  simp

lemma sphereMeasure_measurePreserving_orth {p : ℕ} (hp : 0 < p)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    MeasurePreserving (fun d : Fin p → ℝ => O.mulVec d) (sphereMeasure p) (sphereMeasure p) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let eO : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])
  have hmeas : Measurable (fun d : Fin p → ℝ => O.mulVec d) :=
    eO.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold sphereMeasure
  rw [Measure.map_map hmeas (unitNormalize_measurable p)]
  have hae : (fun g : Fin p → ℝ => O.mulVec (unitNormalize g)) =ᵐ[stdGauss p]
      (fun g : Fin p → ℝ => unitNormalize (O.mulVec g)) := by
    filter_upwards [stdGauss_ae_ne_zero hp] with g hg
    exact (unitNormalize_orth hO hg).symm
  change Measure.map (fun g : Fin p → ℝ => O.mulVec (unitNormalize g)) (stdGauss p) =
    Measure.map unitNormalize (stdGauss p)
  rw [Measure.map_congr hae]
  change Measure.map (unitNormalize ∘ fun g : Fin p → ℝ => O.mulVec g) (stdGauss p) = _
  rw [← Measure.map_map (unitNormalize_measurable p) hmeas,
    (stdGauss_measurePreserving_orth hO).map_eq]

lemma sphereMeasure_integral_comp_orth {p : ℕ} (hp : 0 < p)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (f : (Fin p → ℝ) → ℝ) :
    ∫ d : Fin p → ℝ, f (O.mulVec d) ∂(sphereMeasure p) =
      ∫ d : Fin p → ℝ, f d ∂(sphereMeasure p) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let eO : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' O) (Matrix.toLin' Oᵀ)
      (by rw [← Matrix.toLin'_mul, hO', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hO, Matrix.toLin'_one])
  exact (sphereMeasure_measurePreserving_orth hp hO).integral_comp
    eO.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

lemma sphereMeasure_integral_eq_stdGauss {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (sphereMeasure p)) :
    ∫ d : Fin p → ℝ, f d ∂(sphereMeasure p) =
      ∫ g : Fin p → ℝ, f (unitNormalize g) ∂(stdGauss p) := by
  unfold sphereMeasure
  exact integral_map (unitNormalize_measurable p).aemeasurable hf

/-- For any unit vector `v ∈ S^{p-1}` (`p ≥ 1`), there exists an orthogonal matrix `O` mapping
    `e_0` to `v` (equivalently `Oᵀ v = e_0`). -/
lemma exists_orth_mulVec_piSingle {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ} (hv : v ∈ unitSphere p) :
    ∃ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 ∧ O.mulVec (Pi.single ⟨0, hp⟩ 1) = v := by
  let vE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  have hv_norm : ‖vE‖ = 1 := by rw [← euclidNorm_eq_lpNorm]; exact hv
  have hv_orth : Orthonormal ℝ (fun _ : Fin 1 => vE) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [hv_norm]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ {vE}
  have hK_dim : Module.finrank ℝ K = 1 := by
    have h1 : K = Submodule.span ℝ (Set.range (fun _ : Fin 1 => vE)) := by
      simp [K, Set.range_const]
    rw [h1, finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hKperp_dim : Module.finrank ℝ (Kᗮ) = p - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, hK_dim] at hadd; omega
  let bperp := (stdOrthonormalBasis ℝ (Kᗮ)).reindex (finCongr hKperp_dim)
  let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun r c =>
    if hc : (c : ℕ) = 0 then v r
    else (bperp ⟨(c : ℕ) - 1, by omega⟩ : EuclideanSpace ℝ (Fin p)) r
  have hO_cols : Oᵀ * O = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i = j := Fin.ext (by omega)
      simp only [hij, ↓reduceIte]
      have hsq : ∑ r : Fin p, v r * v r = 1 := by
        simpa [euclidNormSq, sq] using mem_unitSphere_iff.mp hv
      exact hsq
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      have hmem : vE ∈ K := Submodule.subset_span (Set.mem_singleton vE)
      have hperpj : (bperp ⟨(j : ℕ) - 1, by omega⟩ : EuclideanSpace ℝ (Fin p)) ∈ Kᗮ :=
        (bperp ⟨(j : ℕ) - 1, by omega⟩).2
      have h0 := Submodule.inner_right_of_mem_orthogonal hmem hperpj
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [vE, dotProduct, mul_comm] using h0
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, ↓reduceIte]
      have hmem : vE ∈ K := Submodule.subset_span (Set.mem_singleton vE)
      have hperpi : (bperp ⟨(i : ℕ) - 1, by omega⟩ : EuclideanSpace ℝ (Fin p)) ∈ Kᗮ :=
        (bperp ⟨(i : ℕ) - 1, by omega⟩).2
      have h0 := Submodule.inner_left_of_mem_orthogonal hmem hperpi
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [vE, dotProduct, mul_comm] using h0
    · simp only [hi, hj, ↓reduceDIte]
      have horth := orthonormal_iff_ite.mp bperp.orthonormal
        ⟨(i : ℕ) - 1, by omega⟩ ⟨(j : ℕ) - 1, by omega⟩
      have hinner : @inner ℝ _ _
          (bperp ⟨(i : ℕ) - 1, by omega⟩ : EuclideanSpace ℝ (Fin p))
          (bperp ⟨(j : ℕ) - 1, by omega⟩ : EuclideanSpace ℝ (Fin p)) =
          if (⟨(i : ℕ) - 1, by omega⟩ : Fin (p - 1)) = ⟨(j : ℕ) - 1, by omega⟩ then 1 else 0 := by
        simpa using horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
      have hiff : (⟨(i : ℕ) - 1, by omega⟩ : Fin (p - 1)) = ⟨(j : ℕ) - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro heq; subst heq; rfl
      simpa [dotProduct, hiff] using hinner
  refine ⟨O, hO_cols, ?_⟩
  funext r
  simp [Matrix.mulVec, dotProduct, O, Pi.single_apply]

/-! ## 4. Scaling-Derivative Radial-Angular Factorization and Lemma 2.1 -/

lemma integrable_exp_neg_mul_euclidNormSq {p : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun g : Fin p → ℝ => Real.exp (-a * euclidNormSq g))
      (volume : Measure (Fin p → ℝ)) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq ha
  have hmeas : AEStronglyMeasurable
      (fun g : Fin p → ℝ => Real.exp (-a * euclidNormSq g))
      (volume : Measure (Fin p → ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul (euclidNormSq_continuous p))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
  have hprod : ∀ g : Fin p → ℝ,
      ENNReal.ofReal (Real.exp (-a * euclidNormSq g)) =
      ∏ r : Fin p, ENNReal.ofReal (Real.exp (-a * (g r) ^ 2)) := by
    intro g
    rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => Real.exp_nonneg _), ← Real.exp_sum,
      euclidNormSq, Finset.mul_sum]
  simp_rw [hprod]
  rw [show (volume : Measure (Fin p → ℝ)) = Measure.pi (fun _ : Fin p => (volume : Measure ℝ)) from rfl]
  rw [lintegral_fin_prod_eq_prod (f := fun _ x => ENNReal.ofReal (Real.exp (-a * x ^ 2)))
    (fun _ => (by fun_prop : Continuous (fun x : ℝ => Real.exp (-a * x ^ 2))).measurable.ennreal_ofReal)]
  refine ENNReal.prod_lt_top fun r _ => ?_
  have hfin := h1.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)] at hfin
  exact hfin

lemma integrable_euclidNormSq_pow_mul_exp {p : ℕ} (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun g : Fin p → ℝ => (euclidNormSq g) ^ m * Real.exp (-a * euclidNormSq g))
      (volume : Measure (Fin p → ℝ)) := by
  have hbound : Integrable (fun g : Fin p → ℝ =>
      ((2 / a) ^ m * (m.factorial : ℝ)) * Real.exp (-(a / 2) * euclidNormSq g))
      (volume : Measure (Fin p → ℝ)) :=
    (integrable_exp_neg_mul_euclidNormSq (half_pos ha)).const_mul _
  refine hbound.mono'
    (((euclidNormSq_continuous p).pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul (euclidNormSq_continuous p)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  have hx : 0 ≤ euclidNormSq g := euclidNormSq_nonneg g
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx m) (Real.exp_nonneg _))]
  have hexp : (a / 2 * euclidNormSq g) ^ m / (m.factorial : ℝ) ≤
      Real.exp (a / 2 * euclidNormSq g) :=
    Real.pow_div_factorial_le_exp (a / 2 * euclidNormSq g) (by positivity) m
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : (euclidNormSq g) ^ m ≤
      (2 / a) ^ m * (m.factorial : ℝ) * Real.exp (a / 2 * euclidNormSq g) := by
    have h1 : (a / 2) ^ m * (euclidNormSq g) ^ m ≤
        (m.factorial : ℝ) * Real.exp (a / 2 * euclidNormSq g) := by
      rw [← mul_pow]; exact (div_le_iff₀ hfac).mp hexp |>.trans_eq (mul_comm _ _)
    have h2 : (2 / a) ^ m * (a / 2) ^ m = 1 := by
      rw [← mul_pow]; field_simp [ne_of_gt ha]; simp
    calc (euclidNormSq g) ^ m
        = (2 / a) ^ m * ((a / 2) ^ m * (euclidNormSq g) ^ m) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ (2 / a) ^ m * ((m.factorial : ℝ) * Real.exp (a / 2 * euclidNormSq g)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / a) ^ m * (m.factorial : ℝ) * Real.exp (a / 2 * euclidNormSq g) := by ring
  calc (euclidNormSq g) ^ m * Real.exp (-a * euclidNormSq g)
      ≤ ((2 / a) ^ m * (m.factorial : ℝ) * Real.exp (a / 2 * euclidNormSq g)) *
          Real.exp (-a * euclidNormSq g) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = ((2 / a) ^ m * (m.factorial : ℝ)) * Real.exp (-(a / 2) * euclidNormSq g) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Change of variables under positive scalar multiplication `g ↦ c • g` on `(Fin p → ℝ)`. -/
lemma integral_comp_smul_volume {p : ℕ} {c : ℝ} (hc : 0 < c) (F : (Fin p → ℝ) → ℝ) :
    ∫ g : Fin p → ℝ, F g ∂(volume : Measure (Fin p → ℝ)) =
      c ^ p * ∫ y : Fin p → ℝ, F (c • y) ∂(volume : Measure (Fin p → ℝ)) := by
  let e : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ (Fin p → ℝ) c (ne_of_gt hc)
  have hmeas : Measurable (e : (Fin p → ℝ) → (Fin p → ℝ)) :=
    e.toContinuousLinearEquiv.continuous.measurable
  have hdet_symm : |(LinearMap.det (e.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)))| = (c ^ p)⁻¹ := by
    have hd : LinearMap.det (e.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) = c⁻¹ ^ p := by
      change LinearMap.det (c⁻¹ • (LinearMap.id : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))) = c⁻¹ ^ p
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
    rw [hd, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hc p))]
  have hmap : Measure.map e (volume : Measure (Fin p → ℝ)) =
      ENNReal.ofReal (c ^ p)⁻¹ • (volume : Measure (Fin p → ℝ)) := by
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin p → ℝ)) e s,
      hdet_symm]
  have hmp : MeasurePreserving e (ENNReal.ofReal (c ^ p) • (volume : Measure (Fin p → ℝ)))
      (volume : Measure (Fin p → ℝ)) := by
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin p → ℝ)) e s,
      hdet_symm, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hc) p),
      mul_inv_cancel₀ (ne_of_gt (pow_pos hc p)), ENNReal.ofReal_one, one_mul]
  rw [← hmp.integral_comp e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding F,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hc) p), smul_eq_mul]
  rfl

/-- Scaling formula on `ℝ^p`: `∫ ‖g‖₂^{2k} exp(-t ‖g‖₂² / 2) f(g / ‖g‖₂) dg = t^{-k - p/2} I(k, 1)`. -/
lemma integral_radial_angular_scale {p : ℕ} (k : ℕ) {t : ℝ} (ht : 0 < t)
    (f : (Fin p → ℝ) → ℝ) :
    ∫ g : Fin p → ℝ, (euclidNormSq g) ^ k * Real.exp (-t * euclidNormSq g / 2) *
        f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) =
      t ^ (-(k : ℝ) - (p : ℝ) / 2) *
        ∫ g : Fin p → ℝ, (euclidNormSq g) ^ k * Real.exp (-euclidNormSq g / 2) *
          f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
  let c : ℝ := (Real.sqrt t)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  rw [integral_comp_smul_volume hc]
  have hcsq : c ^ 2 = t⁻¹ := by
    simp [c, inv_pow, Real.sq_sqrt (le_of_lt ht)]
  have hintegrand : ∀ y : Fin p → ℝ,
      (euclidNormSq (c • y)) ^ k * Real.exp (-t * euclidNormSq (c • y) / 2) *
        f (unitNormalize (c • y)) =
      t⁻¹ ^ k * ((euclidNormSq y) ^ k * Real.exp (-euclidNormSq y / 2) *
        f (unitNormalize y)) := by
    intro y
    rw [euclidNormSq_smul, hcsq, mul_pow, unitNormalize_smul_pos hc]
    have harg : -t * (t⁻¹ * euclidNormSq y) / 2 = -euclidNormSq y / 2 := by
      field_simp [ne_of_gt ht]
    rw [harg]; ring
  simp_rw [hintegrand]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have hcp : c ^ p = t ^ (-(p : ℝ) / 2) := by
    rw [show c = t ^ (-(1 : ℝ) / 2) by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt ht),
        ← Real.sqrt_eq_rpow]]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    congr 1; ring
  have htk : t⁻¹ ^ k = t ^ (-(k : ℝ)) := by
    rw [inv_pow, Real.rpow_neg (le_of_lt ht), Real.rpow_natCast]
  rw [hcp, htk, ← Real.rpow_add ht]
  congr 1; ring

/-- One-step radial-angular moment recurrence:
    `I(k + 1) = (p + 2k) * I(k)` for bounded measurable `f`. -/
lemma integral_radial_angular_succ {p : ℕ} (k : ℕ) {f : (Fin p → ℝ) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ d, |f d| ≤ M) :
    (∫ g : Fin p → ℝ, (euclidNormSq g) ^ (k + 1) * Real.exp (-euclidNormSq g / 2) *
        f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ))) =
      ((p : ℝ) + 2 * (k : ℝ)) *
        ∫ g : Fin p → ℝ, (euclidNormSq g) ^ k * Real.exp (-euclidNormSq g / 2) *
          f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
  let F : ℝ → (Fin p → ℝ) → ℝ := fun t g =>
    (euclidNormSq g) ^ k * Real.exp (-t * euclidNormSq g / 2) * f (unitNormalize g)
  let F' : ℝ → (Fin p → ℝ) → ℝ := fun t g =>
    -(1 / 2 : ℝ) * ((euclidNormSq g) ^ (k + 1) * Real.exp (-t * euclidNormSq g / 2) *
      f (unitNormalize g))
  let bound : (Fin p → ℝ) → ℝ := fun g =>
    (M / 2) * ((euclidNormSq g) ^ (k + 1) * Real.exp (-(1 / 4 : ℝ) * euclidNormSq g))
  have hI0_eq : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      ∫ g, F t g ∂(volume : Measure (Fin p → ℝ)) =
        t ^ (-(k : ℝ) - (p : ℝ) / 2) *
          ∫ g, F 1 g ∂(volume : Measure (Fin p → ℝ)) := by
    intro t ht
    simpa [F] using integral_radial_angular_scale k (by linarith [ht.1]) f
  have hderiv_rhs : HasDerivAt
      (fun t : ℝ => t ^ (-(k : ℝ) - (p : ℝ) / 2) * ∫ g, F 1 g ∂(volume : Measure (Fin p → ℝ)))
      ((-(k : ℝ) - (p : ℝ) / 2) * ∫ g, F 1 g ∂(volume : Measure (Fin p → ℝ))) 1 := by
    have h1 := Real.hasDerivAt_rpow_const (p := -(k : ℝ) - (p : ℝ) / 2) (Or.inl (one_ne_zero))
    simpa using h1.mul_const (∫ g, F 1 g ∂(volume : Measure (Fin p → ℝ)))
  have hderiv_lhs : HasDerivAt
      (fun t : ℝ => ∫ g, F t g ∂(volume : Measure (Fin p → ℝ)))
      (∫ g, F' 1 g ∂(volume : Measure (Fin p → ℝ))) 1 := by
    have hmem : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ nhds (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) (s := Set.Ioo (1 / 2 : ℝ) (3 / 2)) hmem ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun t => ?_
      have hc1 : Continuous (fun g : Fin p → ℝ =>
          (euclidNormSq g) ^ k * Real.exp (-t * euclidNormSq g / 2)) := by
        have := euclidNormSq_continuous p; fun_prop
      exact (hc1.measurable.mul (hf_meas.comp (unitNormalize_measurable p))).aestronglyMeasurable
    · have hc1 : Continuous (fun g : Fin p → ℝ =>
          (euclidNormSq g) ^ k * Real.exp (-(1 : ℝ) * euclidNormSq g / 2)) := by
        have := euclidNormSq_continuous p; fun_prop
      refine ((integrable_euclidNormSq_pow_mul_exp k (a := 1 / 2) (by norm_num)).const_mul M).mono'
        (hc1.measurable.mul (hf_meas.comp (unitNormalize_measurable p))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => ?_)
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (euclidNormSq_nonneg g) k),
        abs_of_nonneg (Real.exp_nonneg _)]
      have harg : -1 * euclidNormSq g / 2 = -(1 / 2 : ℝ) * euclidNormSq g := by ring
      rw [harg]
      calc (euclidNormSq g) ^ k * Real.exp (-(1 / 2 : ℝ) * euclidNormSq g) * |f (unitNormalize g)|
          ≤ (euclidNormSq g) ^ k * Real.exp (-(1 / 2 : ℝ) * euclidNormSq g) * M :=
              mul_le_mul_of_nonneg_left (hf_bd _) (mul_nonneg (pow_nonneg (euclidNormSq_nonneg g) k)
                (Real.exp_nonneg _))
        _ = M * ((euclidNormSq g) ^ k * Real.exp (-(1 / 2 : ℝ) * euclidNormSq g)) := by ring
    · have hc2 : Continuous (fun g : Fin p → ℝ =>
          -(1 / 2 : ℝ) * ((euclidNormSq g) ^ (k + 1) * Real.exp (-(1 : ℝ) * euclidNormSq g / 2))) := by
        have := euclidNormSq_continuous p; fun_prop
      exact ((hc2.measurable.mul (hf_meas.comp (unitNormalize_measurable p))).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun g => by simp [F']; ring)
    · refine Filter.Eventually.of_forall fun g t ht => ?_
      simp only [F', Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (pow_nonneg (euclidNormSq_nonneg g) (k + 1)),
        abs_of_nonneg (Real.exp_nonneg _), bound]
      have hexp : Real.exp (-t * euclidNormSq g / 2) ≤
          Real.exp (-(1 / 4 : ℝ) * euclidNormSq g) := by
        apply Real.exp_le_exp.mpr
        nlinarith [ht.1, euclidNormSq_nonneg g]
      have h1 : (euclidNormSq g) ^ (k + 1) * Real.exp (-t * euclidNormSq g / 2) *
          |f (unitNormalize g)| ≤
          (euclidNormSq g) ^ (k + 1) * Real.exp (-(1 / 4 : ℝ) * euclidNormSq g) * M := by
        calc _ ≤ (euclidNormSq g) ^ (k + 1) * Real.exp (-(1 / 4 : ℝ) * euclidNormSq g) *
              |f (unitNormalize g)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (pow_nonneg (euclidNormSq_nonneg g) _))
                (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hf_bd _)
              (mul_nonneg (pow_nonneg (euclidNormSq_nonneg g) _) (Real.exp_nonneg _))
      linarith
    · exact (integrable_euclidNormSq_pow_mul_exp (k + 1) (a := 1 / 4) (by norm_num)).const_mul _
    · refine Filter.Eventually.of_forall fun g t _ => ?_
      have hlin : HasDerivAt (fun s : ℝ => -s * euclidNormSq g / 2) (-euclidNormSq g / 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * (-euclidNormSq g / 2)) (-euclidNormSq g / 2) t := by
          simpa using (hasDerivAt_id t).mul_const (-euclidNormSq g / 2)
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring)
      have hexp := hlin.exp
      have hmul := (hexp.const_mul ((euclidNormSq g) ^ k)).mul_const (f (unitNormalize g))
      convert hmul using 1
      simp only [F', pow_succ]
      ring
  have heq_nhds : (fun t : ℝ => ∫ g, F t g ∂(volume : Measure (Fin p → ℝ))) =ᶠ[nhds 1]
      (fun t : ℝ => t ^ (-(k : ℝ) - (p : ℝ) / 2) *
        ∫ g, F 1 g ∂(volume : Measure (Fin p → ℝ))) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (1 / 2 : ℝ) (3 / 2), Ioo_mem_nhds (by norm_num) (by norm_num), hI0_eq⟩
  have huniq := (hderiv_lhs.congr_of_eventuallyEq heq_nhds.symm).unique hderiv_rhs
  have hF' : ∫ g, F' 1 g ∂(volume : Measure (Fin p → ℝ)) =
      -(1 / 2 : ℝ) * ∫ g, (euclidNormSq g) ^ (k + 1) * Real.exp (-euclidNormSq g / 2) *
        f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
    simp only [F', neg_one_mul, integral_const_mul]
  have hF1 : ∫ g, F 1 g ∂(volume : Measure (Fin p → ℝ)) =
      ∫ g, (euclidNormSq g) ^ k * Real.exp (-euclidNormSq g / 2) *
        f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
    simp only [F, neg_one_mul]
  rw [hF', hF1] at huniq
  linarith

/-- **Radial-Angular Moment Factorization Theorem:**
    For every `m : ℕ` and bounded measurable `f : (Fin p → ℝ) → ℝ`,
    `𝔼_{g ~ 𝒩(0, I_p)}[‖g‖₂^{2m} f(g / ‖g‖₂)] = (∏_{r=0}^{m-1} (p + 2r)) · 𝔼_{d ~ Unif(S^{p-1})}[f(d)]`. -/
theorem stdGauss_radial_angular_mul_integral {p : ℕ} (m : ℕ) {f : (Fin p → ℝ) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ d, |f d| ≤ M) :
    (∫ g : Fin p → ℝ, (euclidNormSq g) ^ m * f (unitNormalize g) ∂(stdGauss p)) =
      (∏ r ∈ Finset.range m, ((p : ℝ) + 2 * (r : ℝ))) *
        ∫ d : Fin p → ℝ, f d ∂(sphereMeasure p) := by
  have hvol : ∀ k : ℕ,
      (∫ g : Fin p → ℝ, (euclidNormSq g) ^ k * Real.exp (-euclidNormSq g / 2) *
          f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ))) =
        (∏ r ∈ Finset.range k, ((p : ℝ) + 2 * (r : ℝ))) *
          ∫ g : Fin p → ℝ, Real.exp (-euclidNormSq g / 2) *
            f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [integral_radial_angular_succ k hf_meas hM hf_bd, ih, Finset.prod_range_succ]
      ring
  rw [integral_stdGauss_eq_volume, sphereMeasure_integral_eq_stdGauss hf_meas.aestronglyMeasurable,
    integral_stdGauss_eq_volume]
  have hlhs : (∫ g : Fin p → ℝ, stdGaussPDF p g * ((euclidNormSq g) ^ m * f (unitNormalize g))
      ∂(volume : Measure (Fin p → ℝ))) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ p *
        ∫ g : Fin p → ℝ, (euclidNormSq g) ^ m * Real.exp (-euclidNormSq g / 2) *
          f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only; rw [stdGaussPDF_eq_exp]; ring
  have hrhs : (∫ g : Fin p → ℝ, stdGaussPDF p g * f (unitNormalize g)
      ∂(volume : Measure (Fin p → ℝ))) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ p *
        ∫ g : Fin p → ℝ, Real.exp (-euclidNormSq g / 2) *
          f (unitNormalize g) ∂(volume : Measure (Fin p → ℝ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only; rw [stdGaussPDF_eq_exp]; ring
  rw [hlhs, hrhs, hvol m]
  ring

/-- Exact chi-squared moments: `𝔼_{g ~ 𝒩(0, I_p)}[‖g‖₂^{2m}] = ∏_{r=0}^{m-1} (p + 2r)`. -/
lemma stdGauss_euclidNormSq_pow_integral (p m : ℕ) :
    (∫ g : Fin p → ℝ, (euclidNormSq g) ^ m ∂(stdGauss p)) =
      ∏ r ∈ Finset.range m, ((p : ℝ) + 2 * (r : ℝ)) := by
  have h := stdGauss_radial_angular_mul_integral (p := p) m (f := fun _ => (1 : ℝ))
    measurable_const (by norm_num : (0 : ℝ) ≤ 1) (fun _ => by norm_num)
  simpa [measure_univ] using h

/-- Exact even moments of `𝒩(0, 1)`: `𝔼[Z^{2m}] = ∏_{r=0}^{m-1} (2r + 1) = (2m - 1)!!`. -/
lemma gaussianReal_even_moment (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) =
      ∏ r ∈ Finset.range m, (2 * (r : ℝ) + 1) := by
  have hmp' : MeasurePreserving (fun g : Fin 1 → ℝ => g 0) (stdGauss 1) (gaussianReal 0 1) := by
    refine ⟨measurable_pi_apply 0, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply 0) hs]
    have hpre : (fun g : Fin 1 → ℝ => g 0) ⁻¹' s = Set.univ.pi (fun _ : Fin 1 => s) := by
      ext g; simp [Fin.forall_fin_one]
    rw [hpre, stdGauss, Measure.pi_pi]
    simp
  have hint : ∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1) =
      ∫ g : Fin 1 → ℝ, (g 0) ^ (2 * m) ∂(stdGauss 1) :=
    (hmp'.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun x : ℝ => x ^ (2 * m))).symm
  rw [hint]
  have hsq : ∀ g : Fin 1 → ℝ, (g 0) ^ (2 * m) = (euclidNormSq g) ^ m := by
    intro g; simp [euclidNormSq, pow_mul]
  simp_rw [hsq]
  rw [stdGauss_euclidNormSq_pow_integral 1 m]
  refine Finset.prod_congr rfl fun r _ => by push_cast; ring

lemma integrable_gaussianReal_of_volume {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hvol : Integrable (fun x : ℝ => stdGaussPDF1 x * f x) (volume : Measure ℝ)) :
    Integrable f (gaussianReal 0 1) := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, gaussianReal_zero_one_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      (by unfold stdGaussPDF1; fun_prop : Continuous stdGaussPDF1).measurable.ennreal_ofReal
      hf_meas.enorm]
  have hfin := hvol.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr fun x => ?_
  dsimp only [Pi.mul_apply]
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_mul,
    abs_of_pos (stdGaussPDF1_pos x), ENNReal.ofReal_mul (stdGaussPDF1_pos x).le]

lemma integrable_gaussianReal_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have hvol : Integrable (fun x : ℝ => stdGaussPDF1 x * x ^ n) (volume : Measure ℝ) := by
    have hbd : ∀ x : ℝ, |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
      intro x
      by_cases hx : |x| ≤ 1
      · have h1 : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        linarith [pow_nonneg (sq_nonneg x) n]
      · push Not at hx
        have h1 : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
        have h2 : |x| ^ n ≤ (x ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg x) h1 n
        linarith
    have hint1 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hint2 : Integrable (fun x : ℝ => (x ^ 2) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
      have h := integrable_euclidNormSq_pow_mul_exp (p := 1) n (a := 1 / 2) (by norm_num)
      have hmp : MeasurePreserving (fun g : Fin 1 → ℝ => g 0)
          (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hcomp := (hmp.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
        (g := fun x : ℝ => (x ^ 2) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2))).mp
      refine hcomp (h.congr (Filter.Eventually.of_forall fun g => ?_))
      simp [euclidNormSq]
    refine ((hint1.add hint2).const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
      ((by unfold stdGaussPDF1; fun_prop : Continuous (fun x => stdGaussPDF1 x * x ^ n))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPDF1_pos x), abs_pow]
    unfold stdGaussPDF1
    have harg : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [harg]
    change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * |x| ^ n ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(1 / 2 : ℝ) * x ^ 2) + (x ^ 2) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
    have hconst : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hexp : 0 ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := Real.exp_nonneg _
    have hprod : Real.exp (-(1 / 2 : ℝ) * x ^ 2) * |x| ^ n ≤
        Real.exp (-(1 / 2 : ℝ) * x ^ 2) + (x ^ 2) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      nlinarith [hbd x]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod hconst
  exact integrable_gaussianReal_of_volume (continuous_pow n).measurable hvol

lemma gaussianReal_odd_moment (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m + 1) ∂(gaussianReal 0 1)) = 0 := by
  have hneg : ∫ x : ℝ, (-x) ^ (2 * m + 1) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, x ^ (2 * m + 1) ∂(gaussianReal 0 1) := by
    rw [gaussianReal_zero_one_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul
        (by unfold stdGaussPDF1; fun_prop : Continuous stdGaussPDF1).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul
        (by unfold stdGaussPDF1; fun_prop : Continuous stdGaussPDF1).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hmp : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
      Measure.measurePreserving_neg volume
    have hcomp := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => (ENNReal.ofReal (stdGaussPDF1 x)).toReal • x ^ (2 * m + 1))
    simpa [stdGaussPDF1] using hcomp
  have hpow : ∀ x : ℝ, (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := fun x =>
    Odd.neg_pow ⟨m, rfl⟩ x
  simp_rw [hpow, integral_neg] at hneg
  linarith

lemma stdGauss_coord_law {p : ℕ} (r : Fin p) :
    MeasurePreserving (fun g : Fin p → ℝ => g r) (stdGauss p) (gaussianReal 0 1) := by
  refine ⟨measurable_pi_apply r, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply r) hs]
  let t : Fin p → Set ℝ := fun i => if i = r then s else Set.univ
  have hpre : (fun g : Fin p → ℝ => g r) ⁻¹' s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro h i; split_ifs with hir
      · subst hir; exact h
      · trivial
    · intro h; simpa using h r
  rw [hpre, stdGauss, Measure.pi_pi]
  rw [Finset.prod_eq_single r]
  · simp [t]
  · intro i _ hir; simp [t, hir, measure_univ]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- **Lemma 2.1, Part 1 (Exact spherical moments):**
    For `p ≥ 1`, fixed `v ∈ S^{p-1}`, `d ~ Unif(S^{p-1})`, and `m ≥ 1`,
    `𝔼[(p ⟨v, d⟩²)^m] = p^m ∏_{r=0}^{m-1} (2r + 1) / (p + 2r)`. -/
theorem spherical_moment_eq {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ} (hv : v ∈ unitSphere p)
    (m : ℕ) :
    (∫ d : Fin p → ℝ, ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ m ∂(sphereMeasure p)) =
      (p : ℝ) ^ m * ∏ r ∈ Finset.range m, ((2 * (r : ℝ) + 1) / ((p : ℝ) + 2 * (r : ℝ))) := by
  obtain ⟨O, hO, hOe⟩ := exists_orth_mulVec_piSingle hp hv
  have hrot : (∫ d : Fin p → ℝ, ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ m ∂(sphereMeasure p)) =
      ∫ d : Fin p → ℝ, ((p : ℝ) * (d ⟨0, hp⟩) ^ 2) ^ m ∂(sphereMeasure p) := by
    rw [← sphereMeasure_integral_comp_orth hp hO]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
    have hdot : v ⬝ᵥ O.mulVec d = d ⟨0, hp⟩ := by
      calc v ⬝ᵥ O.mulVec d
          = O.mulVec (Pi.single ⟨0, hp⟩ 1) ⬝ᵥ O.mulVec d := by rw [hOe]
        _ = (Pi.single ⟨0, hp⟩ 1 ᵥ* Oᵀ) ⬝ᵥ O.mulVec d := by rw [Matrix.vecMul_transpose]
        _ = Pi.single ⟨0, hp⟩ 1 ⬝ᵥ (Oᵀ * O).mulVec d := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = Pi.single ⟨0, hp⟩ 1 ⬝ᵥ d := by rw [hO, Matrix.one_mulVec]
        _ = d ⟨0, hp⟩ := by simp [dotProduct, Pi.single_apply]
    dsimp only; rw [hdot]
  rw [hrot]
  have hpow : ∀ d : Fin p → ℝ, ((p : ℝ) * (d ⟨0, hp⟩) ^ 2) ^ m =
      (p : ℝ) ^ m * ((d ⟨0, hp⟩) ^ 2) ^ m := fun d => mul_pow _ _ m
  simp_rw [hpow, integral_const_mul]
  have hbd : ∀ d : Fin p → ℝ, |((min 1 (d ⟨0, hp⟩ ^ 2)) ^ m)| ≤ 1 := by
    intro d
    rw [abs_pow]
    have h1 : |min 1 (d ⟨0, hp⟩ ^ 2)| ≤ 1 := by
      rw [abs_le]
      have hmin : min 1 (d ⟨0, hp⟩ ^ 2) ≤ 1 := min_le_left _ _
      have h0 : 0 ≤ min 1 (d ⟨0, hp⟩ ^ 2) := le_min (by norm_num) (sq_nonneg _)
      constructor <;> linarith
    exact pow_le_one₀ (abs_nonneg _) h1
  let f : (Fin p → ℝ) → ℝ := fun d => (min 1 ((d ⟨0, hp⟩) ^ 2)) ^ m
  have hf_eq : ∀ d ∈ unitSphere p, f d = ((d ⟨0, hp⟩) ^ 2) ^ m := by
    intro d hd
    have hle : (d ⟨0, hp⟩) ^ 2 ≤ 1 := by
      have hsq : ∑ r : Fin p, (d r) ^ 2 = 1 := mem_unitSphere_iff.mp hd
      exact hsq ▸ Finset.single_le_sum (fun r _ => sq_nonneg (d r)) (Finset.mem_univ (⟨0, hp⟩ : Fin p))
    simp [f, min_eq_right hle]
  have hf_meas : Measurable f :=
    (measurable_const.min ((measurable_pi_apply (⟨0, hp⟩ : Fin p)).pow_const 2)).pow_const m
  have hint_eq : (∫ d : Fin p → ℝ, ((d ⟨0, hp⟩) ^ 2) ^ m ∂(sphereMeasure p)) =
      ∫ d : Fin p → ℝ, f d ∂(sphereMeasure p) := by
    refine integral_congr_ae ?_
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with d hd
    exact (hf_eq d hd).symm
  have hfac := stdGauss_radial_angular_mul_integral (p := p) m hf_meas
    (by norm_num : (0 : ℝ) ≤ 1) hbd
  have hlhs_eq : (∫ g : Fin p → ℝ, (euclidNormSq g) ^ m * f (unitNormalize g) ∂(stdGauss p)) =
      ∫ g : Fin p → ℝ, (g ⟨0, hp⟩) ^ (2 * m) ∂(stdGauss p) := by
    refine integral_congr_ae ?_
    filter_upwards [stdGauss_ae_ne_zero hp] with g hg
    have hu := unitNormalize_mem_unitSphere hp g
    rw [hf_eq _ hu, unitNormalize_of_ne_zero hg]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, euclidNorm_sq]
    have hpos : euclidNormSq g ≠ 0 := mt euclidNormSq_eq_zero.mp hg
    rw [← mul_assoc, mul_comm ((euclidNormSq g) ^ m),
      inv_mul_cancel₀ (pow_ne_zero m hpos), one_mul, ← pow_mul, mul_comm 2 m]
  have hcoord : (∫ g : Fin p → ℝ, (g ⟨0, hp⟩) ^ (2 * m) ∂(stdGauss p)) =
      ∏ r ∈ Finset.range m, (2 * (r : ℝ) + 1) := by
    have hmp := stdGauss_coord_law (p := p) ⟨0, hp⟩
    rw [← gaussianReal_even_moment m, ← hmp.map_eq]
    symm
    exact integral_map (measurable_pi_apply (⟨0, hp⟩ : Fin p)).aemeasurable
      (continuous_pow (2 * m)).aestronglyMeasurable
  rw [hlhs_eq, hcoord] at hfac
  have hdenom_pos : 0 < ∏ r ∈ Finset.range m, ((p : ℝ) + 2 * (r : ℝ)) :=
    Finset.prod_pos fun r _ => by positivity
  rw [hint_eq]
  have hdiv : (∫ d : Fin p → ℝ, f d ∂(sphereMeasure p)) =
      (∏ r ∈ Finset.range m, (2 * (r : ℝ) + 1)) /
        (∏ r ∈ Finset.range m, ((p : ℝ) + 2 * (r : ℝ))) := by
    exact eq_div_of_mul_eq (ne_of_gt hdenom_pos) (by linarith)
  rw [hdiv, Finset.prod_div_distrib]

/-- **Lemma 2.1, Part 1 upper bound:**
    For `p ≥ 1`, `v ∈ S^{p-1}`, `m ≥ 1`, `𝔼[(p ⟨v, d⟩²)^m] ≤ 2^{m-1} m!`. -/
lemma spherical_moment_le {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ} (hv : v ∈ unitSphere p)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ d : Fin p → ℝ, ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ m ∂(sphereMeasure p)) ≤
      (2 : ℝ) ^ (m - 1) * (m.factorial : ℝ) := by
  rw [spherical_moment_eq hp hv m]
  have hstep1 : (p : ℝ) ^ m * ∏ r ∈ Finset.range m, ((2 * (r : ℝ) + 1) / ((p : ℝ) + 2 * (r : ℝ))) ≤
      ∏ r ∈ Finset.range m, (2 * (r : ℝ) + 1) := by
    clear hm
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have hterm : (p : ℝ) * ((2 * (n : ℝ) + 1) / ((p : ℝ) + 2 * (n : ℝ))) ≤ 2 * (n : ℝ) + 1 := by
        have hdenom : 0 < (p : ℝ) + 2 * (n : ℝ) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hdenom]
        nlinarith
      calc (p : ℝ) ^ n * (p : ℝ) *
              ((∏ r ∈ Finset.range n, ((2 * (r : ℝ) + 1) / ((p : ℝ) + 2 * (r : ℝ)))) *
                ((2 * (n : ℝ) + 1) / ((p : ℝ) + 2 * (n : ℝ))))
          = ((p : ℝ) ^ n * ∏ r ∈ Finset.range n, ((2 * (r : ℝ) + 1) / ((p : ℝ) + 2 * (r : ℝ)))) *
              ((p : ℝ) * ((2 * (n : ℝ) + 1) / ((p : ℝ) + 2 * (n : ℝ)))) := by ring
        _ ≤ (∏ r ∈ Finset.range n, (2 * (r : ℝ) + 1)) * (2 * (n : ℝ) + 1) :=
            mul_le_mul ih hterm (by positivity)
              (Finset.prod_nonneg fun r _ => by positivity)
  have hstep2 : ∀ n : ℕ, 1 ≤ n →
      (∏ r ∈ Finset.range n, (2 * (r : ℝ) + 1)) ≤ (2 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · simp
      · have ih' := ih hn'
        rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
        have hpow : (2 : ℝ) ^ (n + 1 - 1) = (2 : ℝ) ^ (n - 1) * 2 := by
          cases n with
          | zero => omega
          | succ n => simp [pow_succ]
        rw [hpow]
        have hle : 2 * (n : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc (∏ r ∈ Finset.range n, (2 * (r : ℝ) + 1)) * (2 * (n : ℝ) + 1)
            ≤ ((2 : ℝ) ^ (n - 1) * (n.factorial : ℝ)) * (2 * ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul ih' hle (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (n - 1) * 2 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by ring
  exact le_trans hstep1 (hstep2 m hm)

/-- **Lemma 2.1, Part 2:** For `p ≥ 1`, `v ∈ S^{p-1}`, and every `m ≥ 2`,
    `𝔼[(p ⟨v, d⟩² + 1)^m] ≤ 2^m m!`. -/
theorem spherical_moment_add_one_le {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ} (hv : v ∈ unitSphere p)
    {m : ℕ} (hm : 2 ≤ m) :
    (∫ d : Fin p → ℝ, ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m ∂(sphereMeasure p)) ≤
      (2 : ℝ) ^ m * (m.factorial : ℝ) := by
  have hint : ∀ r : ℕ,
      Integrable (fun d : Fin p → ℝ => ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ r) (sphereMeasure p) := by
    intro r
    refine (integrable_const ((p : ℝ) ^ r)).mono'
      ((continuous_const.mul ((Continuous.dotProduct continuous_const continuous_id).pow 2)).pow r).aestronglyMeasurable
      ?_
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with d hd
    rw [Real.norm_of_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _)) r)]
    refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _)) ?_ r
    have hcs := abs_dotProduct_le_euclidNorm_mul v d
    rw [hv, hd, mul_one] at hcs
    have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
    nlinarith
  have hbinom : ∀ d : Fin p → ℝ,
      ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ r) := by
    intro d
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
  simp_rw [hbinom]
  rw [integral_finsetSum _ fun r _ => (hint r).const_mul _]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, integral_const, smul_eq_mul]
  have hreal1 : (sphereMeasure p).real Set.univ = 1 := by
    simp [Measure.real, measure_univ]
  rw [hreal1]
  have hsum_le : (∑ r ∈ Finset.range m,
      ∫ d : Fin p → ℝ, ((m.choose (r + 1) : ℝ) * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ (r + 1))
        ∂(sphereMeasure p)) ≤
      ((2 : ℝ) ^ m * (m.factorial : ℝ)) / 2 *
        ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ)) := by
    have hterm : ∀ r ∈ Finset.range m,
        (∫ d : Fin p → ℝ, ((m.choose (r + 1) : ℝ) * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ (r + 1))
          ∂(sphereMeasure p)) ≤
        ((2 : ℝ) ^ m * (m.factorial : ℝ)) / 2 *
          ((1 / 2 : ℝ) ^ (m - (r + 1)) / ((m - (r + 1)).factorial : ℝ)) := by
      intro r hr
      have hrlt : r < m := Finset.mem_range.mp hr
      rw [integral_const_mul]
      have hmom := spherical_moment_le hp hv (m := r + 1) (Nat.succ_pos r)
      have hch : (m.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) =
          (m.factorial : ℝ) / ((m - (r + 1)).factorial : ℝ) := by
        have h1 : m.choose (r + 1) * (r + 1).factorial * (m - (r + 1)).factorial = m.factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        have hfac : ((m - (r + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [eq_div_iff hfac]
        exact_mod_cast h1
      calc (m.choose (r + 1) : ℝ) *
              ∫ d, ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ^ (r + 1) ∂(sphereMeasure p)
          ≤ (m.choose (r + 1) : ℝ) * ((2 : ℝ) ^ r * ((r + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hmom (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ r * ((m.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ)) := by ring
        _ = (2 : ℝ) ^ r * ((m.factorial : ℝ) / ((m - (r + 1)).factorial : ℝ)) := by rw [hch]
        _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) / 2 *
              ((1 / 2 : ℝ) ^ (m - (r + 1)) / ((m - (r + 1)).factorial : ℝ)) := by
            have hpow : (2 : ℝ) ^ m / 2 * (1 / 2 : ℝ) ^ (m - (r + 1)) = (2 : ℝ) ^ r := by
              have hexp : m = r + 1 + (m - (r + 1)) := by omega
              have h1 : (2 : ℝ) ^ m = (2 : ℝ) ^ r * 2 * (2 : ℝ) ^ (m - (r + 1)) := by
                conv_lhs => rw [hexp]
                rw [pow_add, pow_succ]
              rw [h1, one_div, inv_pow]
              field_simp
            calc (2 : ℝ) ^ r * ((m.factorial : ℝ) / ((m - (r + 1)).factorial : ℝ))
                = ((2 : ℝ) ^ m / 2 * (1 / 2 : ℝ) ^ (m - (r + 1))) *
                    ((m.factorial : ℝ) / ((m - (r + 1)).factorial : ℝ)) := by rw [hpow]
              _ = _ := by ring
    calc _ ≤ ∑ r ∈ Finset.range m, ((2 : ℝ) ^ m * (m.factorial : ℝ)) / 2 *
              ((1 / 2 : ℝ) ^ (m - (r + 1)) / ((m - (r + 1)).factorial : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) / 2 *
            ∑ r ∈ Finset.range m, ((1 / 2 : ℝ) ^ (m - (r + 1)) / ((m - (r + 1)).factorial : ℝ)) := by
            rw [Finset.mul_sum]
      _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) / 2 *
            ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ)) := by
            congr 1
            refine Finset.sum_bij (fun r _ => m - (r + 1)) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
            · intro r₁ hr₁ r₂ hr₂ h
              have h1 := Finset.mem_range.mp hr₁
              have h2 := Finset.mem_range.mp hr₂
              omega
            · intro j hj
              have hjlt := Finset.mem_range.mp hj
              exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro r _; rfl
  have hexp_sum : (∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ))) ≤
      Real.exp (1 / 2 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 1.65 := by
    have h1 : Real.exp (1 : ℝ) < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) := by
    have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hfac : (2 : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_le hm : 2 ≤ m.factorial)
    nlinarith
  nlinarith

/-! ## 5. Gaussian MGFs, Linear Tails, and Lemma 4.1(1) (Chi-Squared Lower Tail) -/

/-- Exact quadratic MGF of `𝒩(0, 1)`: `𝔼[exp(a Z²)] = (1 - 2a)^{-1/2}` for `a < 1/2`. -/
lemma gaussianReal_exp_sq_integral {a : ℝ} (ha : a < 1 / 2) :
    (∫ x : ℝ, Real.exp (a * x ^ 2) ∂(gaussianReal 0 1)) =
      (Real.sqrt (1 - 2 * a))⁻¹ := by
  have hb : 0 < (1 - 2 * a) / 2 := by linarith
  rw [gaussianReal_zero_one_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (by unfold stdGaussPDF1; fun_prop : Continuous stdGaussPDF1).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun x : ℝ => (ENNReal.ofReal (stdGaussPDF1 x)).toReal • Real.exp (a * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * a) / 2) * x ^ 2) := by
    funext x
    rw [ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le, smul_eq_mul, stdGaussPDF1, mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian ((1 - 2 * a) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h12a : 0 < 1 - 2 * a := by linarith
  rw [show Real.pi / ((1 - 2 * a) / 2) = (2 * Real.pi) / (1 - 2 * a) by
    field_simp [ne_of_gt h12a],
    Real.sqrt_div (by positivity)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)),
    ne_of_gt (Real.sqrt_pos.mpr h12a)]

/-- Exact linear MGF of `𝒩(0, 1)`: `𝔼[exp(t Z)] = exp(t² / 2)`. -/
lemma gaussianReal_exp_linear_integral (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1)) = Real.exp (t ^ 2 / 2) := by
  rw [gaussianReal_zero_one_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (by unfold stdGaussPDF1; fun_prop : Continuous stdGaussPDF1).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun x : ℝ => (ENNReal.ofReal (stdGaussPDF1 x)).toReal • Real.exp (t * x)) =
      fun x : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * (x - t) ^ 2) := by
    funext x
    rw [ENNReal.toReal_ofReal (stdGaussPDF1_pos x).le, smul_eq_mul, stdGaussPDF1,
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) t,
    integral_gaussian (1 / 2 : ℝ)]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))]

/-- Upper tail bound for `𝒩(0, 1)`: `Pr(Z ≥ t) ≤ exp(-t² / 2)` for all `t ≥ 0`. -/
lemma gaussianReal_tail_le {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {x : ℝ | t ≤ x} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) := by
    refine integrable_gaussianReal_of_volume
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (t * x))).measurable ?_
    have hshift : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (x - t) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right t
    refine (hshift.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; unfold stdGaussPDF1
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (f := fun x : ℝ => Real.exp (t * x))
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) hint (Real.exp (t ^ 2))
  have hsub : {x : ℝ | t ≤ x} ⊆ {x : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * x)} := by
    intro x hx
    have hx' : t ≤ x := hx
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hle : Real.exp (t ^ 2) * (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal ≤ Real.exp (t ^ 2 / 2) := by
    calc Real.exp (t ^ 2) * (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal
        ≤ Real.exp (t ^ 2) * (gaussianReal 0 1 {x : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * x)}).toReal :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (Real.exp_nonneg _)
      _ ≤ ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) := hmarkov
      _ = Real.exp (t ^ 2 / 2) := gaussianReal_exp_linear_integral t
  have htoReal : (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal ≤ Real.exp (-t ^ 2 / 2) := by
    have hpos := Real.exp_pos (t ^ 2)
    rw [← mul_le_mul_iff_right₀ hpos]
    calc Real.exp (t ^ 2) * (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal
        ≤ Real.exp (t ^ 2 / 2) := hle
      _ = Real.exp (t ^ 2) * Real.exp (-t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
  calc gaussianReal 0 1 {x : ℝ | t ≤ x}
      = ENNReal.ofReal (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := ENNReal.ofReal_le_ofReal htoReal

/-- Two-sided tail bound for `𝒩(0, 1)`: `Pr(|Z| ≥ t) ≤ 2 exp(-t² / 2)` for all `t ≥ 0`. -/
lemma gaussianReal_abs_tail_le {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {x : ℝ | t ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
  have hsub : {x : ℝ | t ≤ |x|} ⊆ {x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x} := by
    intro x hx
    have hx' : t ≤ |x| := hx
    rcases le_abs.mp hx' with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : gaussianReal 0 1 {x : ℝ | t ≤ -x} = gaussianReal 0 1 {x : ℝ | t ≤ x} := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
      refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
      rw [Measure.map_apply measurable_neg hs, gaussianReal_zero_one_eq_withDensity,
        withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
      have hvol : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_neg volume
      have hsym : (fun x => ENNReal.ofReal (stdGaussPDF1 x)) =
          fun x => ENNReal.ofReal (stdGaussPDF1 (-x)) := by
        funext x; simp [stdGaussPDF1]
      conv_lhs => rw [hsym]
      exact hvol.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y => ENNReal.ofReal (stdGaussPDF1 y)) s
    have hpre : (fun x : ℝ => -x) ⁻¹' {x : ℝ | t ≤ x} = {x : ℝ | t ≤ -x} := rfl
    rw [← hpre]
    exact hmp.measure_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding {x : ℝ | t ≤ x}
  calc gaussianReal 0 1 {x : ℝ | t ≤ |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | t ≤ x} + gaussianReal 0 1 {x : ℝ | t ≤ -x} :=
        measure_union_le _ _
    _ = gaussianReal 0 1 {x : ℝ | t ≤ x} + gaussianReal 0 1 {x : ℝ | t ≤ x} := by rw [hneg]
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
        add_le_add (gaussianReal_tail_le ht) (gaussianReal_tail_le ht)
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- Exact diagonal quadratic MGF under `stdGauss p`:
    `𝔼[exp(∑_r a_r g_r²)] = ∏_r (1 - 2 a_r)^{-1/2}` whenever `∀ r, a_r < 1/2`. -/
lemma stdGauss_exp_diag_sq_lintegral {p : ℕ} {a : Fin p → ℝ} (ha : ∀ r, a r < 1 / 2) :
    (∫⁻ g : Fin p → ℝ, ENNReal.ofReal (Real.exp (∑ r : Fin p, a r * (g r) ^ 2)) ∂(stdGauss p)) =
      ENNReal.ofReal (∏ r : Fin p, (Real.sqrt (1 - 2 * a r))⁻¹) := by
  have hprod : ∀ g : Fin p → ℝ,
      ENNReal.ofReal (Real.exp (∑ r : Fin p, a r * (g r) ^ 2)) =
      ∏ r : Fin p, ENNReal.ofReal (Real.exp (a r * (g r) ^ 2)) := by
    intro g
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun r _ => Real.exp_nonneg _)]
  simp_rw [hprod]
  unfold stdGauss
  rw [lintegral_fin_prod_eq_prod (f := fun r x => ENNReal.ofReal (Real.exp (a r * x ^ 2)))
    (fun r => (by fun_prop : Continuous (fun x : ℝ => Real.exp (a r * x ^ 2))).measurable.ennreal_ofReal)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun r _ => inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hint : Integrable (fun x : ℝ => Real.exp (a r * x ^ 2)) (gaussianReal 0 1) := by
    refine integrable_gaussianReal_of_volume
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (a r * x ^ 2))).measurable ?_
    have hb : 0 < (1 - 2 * a r) / 2 := by linarith [ha r]
    refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; unfold stdGaussPDF1
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
    gaussianReal_exp_sq_integral (ha r)]

/-- **Lemma 4.1, Part 1 (Chi-squared lower tail):**
    For every `p ≥ 1` and `g ~ 𝒩(0, I_p)`, `Pr(‖g‖₂² ≤ p / 2) ≤ e^{-0.09 p}`. -/
theorem chiSq_lower_tail (p : ℕ) :
    stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2} ≤
      ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ))) := by
  have hmgf := stdGauss_exp_diag_sq_lintegral (p := p) (a := fun _ => (-1 / 2 : ℝ))
    (fun _ => by norm_num)
  have h1 : ∀ g : Fin p → ℝ, (∑ r : Fin p, (-1 / 2 : ℝ) * (g r) ^ 2) = -(1 / 2 : ℝ) * euclidNormSq g := by
    intro g; rw [euclidNormSq, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [h1] at hmgf
  have h2 : (∏ _r : Fin p, (Real.sqrt (1 - 2 * (-1 / 2 : ℝ)))⁻¹) = ((Real.sqrt 2)⁻¹) ^ p := by
    norm_num
  rw [h2] at hmgf
  have hf_meas : Measurable (fun g : Fin p → ℝ =>
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * euclidNormSq g))) := by
    have hc : Continuous (fun g : Fin p → ℝ => Real.exp (-(1 / 2 : ℝ) * euclidNormSq g)) := by
      have := euclidNormSq_continuous p; fun_prop
    exact hc.measurable.ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss p) hf_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (-(p : ℝ) / 4)))
  have hsub : {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2} ⊆
      {g : Fin p → ℝ | ENNReal.ofReal (Real.exp (-(p : ℝ) / 4)) ≤
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * euclidNormSq g))} := by
    intro g hg
    have hg' : euclidNormSq g ≤ (p : ℝ) / 2 := hg
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have hmul : ENNReal.ofReal (Real.exp (-(p : ℝ) / 4)) *
      stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2} ≤
      ENNReal.ofReal (((Real.sqrt 2)⁻¹) ^ p) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (hmgf ▸ hmarkov)
  have hbase : Real.exp (1 / 4 : ℝ) * (Real.sqrt 2)⁻¹ ≤ Real.exp (-0.09 : ℝ) := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrew : Real.exp (1 / 4 : ℝ) * (Real.sqrt 2)⁻¹ ≤ Real.exp (-0.09 : ℝ) ↔
        Real.exp (0.34 : ℝ) ≤ Real.sqrt 2 := by
      rw [mul_inv_le_iff₀ hpos, ← div_le_iff₀' (Real.exp_pos (-0.09 : ℝ)),
        ← Real.exp_sub]
      norm_num
    rw [hrew]
    have h17 : Real.exp (17 : ℝ) ≤ (2 : ℝ) ^ 25 := by
      have he : Real.exp (1 : ℝ) < 2.718282 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (Real.exp 1) ^ 17 ≤ (2.718282 : ℝ) ^ 17 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt he) 17
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have h50 : (Real.exp (0.34 : ℝ)) ^ 50 ≤ (Real.sqrt 2) ^ 50 := by
      rw [← Real.exp_nat_mul, show (50 : ℕ) * (0.34 : ℝ) = 17 by norm_num]
      rw [show (50 : ℕ) = 2 * 25 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      exact h17
    exact le_of_pow_le_pow_left₀ (by norm_num : (50 : ℕ) ≠ 0) (le_of_lt hpos) h50
  have hpow_le : Real.exp ((p : ℝ) / 4) * ((Real.sqrt 2)⁻¹) ^ p ≤ Real.exp (-0.09 * (p : ℝ)) := by
    rw [show Real.exp ((p : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [show Real.exp (-0.09 * (p : ℝ)) = (Real.exp (-0.09 : ℝ)) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase p
  calc stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2}
      = ENNReal.ofReal (Real.exp ((p : ℝ) / 4)) *
          (ENNReal.ofReal (Real.exp (-(p : ℝ) / 4)) *
            stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            show (p : ℝ) / 4 + -(p : ℝ) / 4 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp ((p : ℝ) / 4)) * ENNReal.ofReal (((Real.sqrt 2)⁻¹) ^ p) :=
          mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp ((p : ℝ) / 4) * ((Real.sqrt 2)⁻¹) ^ p) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ))) := ENNReal.ofReal_le_ofReal hpow_le

end OverICARecoveryThreshold
