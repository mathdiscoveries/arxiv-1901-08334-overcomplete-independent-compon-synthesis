/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OverICARecoveryThreshold.SphereMoments
public import OverICARecoveryThreshold.SimplexAndBoundary

/-!
# Gaussian Objective Scale, Sharp Quadratic-Form Tail (4.1), and C11

Proves the self-contained probabilistic ingredients of Section 4 (Step 4.1) and the
score-gap ratio theorem of Lemma 4.1 (**C11**, `dual_gaussian_gap_ratio`):
1. Measure-preserving flattening `gaussMatMeasure p ≃ stdGauss (p * p)`, yielding exact
   1D/2D Gaussian laws for Frobenius-orthonormal linear functionals and an exact
   `χ²_{p(p+1)/2}` variance bound for `‖G_sym‖_F²` at any tolerance `δ > 0`.
2. Good-objective event `GoodGaussObj p G` (`ℰ_G`) and `σ_G² → 1`, `b_G → 0` in probability.
3. Sharp spherical quadratic-form tail (`spherical_quadForm_sharp_tail`, Equation 4.1):
   `Pr(|dᵀ Ĝ d| ≥ t | G) ≤ 2 (exp(-3t²/8) + exp(-p/2048))` for `p ≥ 32`,
   `G ∈ ℰ_G`, `0 < t ≤ 5 √(log p)`, and `3200 √(log p) ≤ √p`.
4. Mills' ratio lower bound, Gaussian pair correlation bound, and second-moment lower bound
   on `max_i d_iᵀ G d_i` (giving both `c_{i*} ∈ [0.9 √(log p), 4 √(log p)]` uniformly over
   `p < k ≤ c₁ p log p` and **C11** `dual_gaussian_gap_ratio`).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Flattening `gaussMatMeasure p` to `stdGauss (p * p)` and exact linear/symmetric laws -/

/-- Flattening `p × p` real arrays to `Fin (p * p) → ℝ` via `finProdFinEquiv`. -/
def matFlatEquiv (p : ℕ) : (Fin p → Fin p → ℝ) ≃ᵐ (Fin (p * p) → ℝ) where
  toFun G idx := G (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun g a b := g (finProdFinEquiv (a, b))
  left_inv G := by
    funext a b
    simp
  right_inv g := by
    funext idx
    dsimp only
    rw [finProdFinEquiv.apply_symm_apply]
  measurable_toFun :=
    measurable_pi_iff.mpr fun idx =>
      (measurable_pi_apply (finProdFinEquiv.symm idx).2).comp
        (measurable_pi_apply (finProdFinEquiv.symm idx).1)
  measurable_invFun :=
    measurable_pi_iff.mpr fun a =>
      measurable_pi_iff.mpr fun b => measurable_pi_apply (finProdFinEquiv (a, b))

lemma matFlatEquiv_measurePreserving (p : ℕ) :
    MeasurePreserving (matFlatEquiv p) (gaussMatMeasure p) (stdGauss (p * p)) := by
  refine ⟨(matFlatEquiv p).measurable, ?_⟩
  unfold stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (matFlatEquiv p).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (matFlatEquiv p) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun a : Fin p => Set.univ.pi fun b : Fin p => s (finProdFinEquiv (a, b)) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_univ_pi, matFlatEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    constructor
    · intro h a b
      simpa using h (finProdFinEquiv (a, b))
    · intro h idx
      have h1 := h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      rwa [finProdFinEquiv.apply_symm_apply] at h1
  rw [hpre, gaussMatMeasure, Measure.pi_pi]
  have hrow : ∀ a : Fin p,
      stdGauss p (Set.univ.pi fun b : Fin p => s (finProdFinEquiv (a, b))) =
        ∏ b : Fin p, gaussianReal 0 1 (s (finProdFinEquiv (a, b))) := fun a => by
    unfold stdGauss; rw [Measure.pi_pi]
  simp_rw [hrow]
  rw [← Fintype.prod_prod_type (f := fun ab : Fin p × Fin p => gaussianReal 0 1 (s (finProdFinEquiv ab)))]
  exact finProdFinEquiv.prod_comp (fun idx => gaussianReal 0 1 (s idx))

/-- Vectorization `Fin (p * p) → ℝ` of a `p × p` matrix. -/
def matVec {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Fin (p * p) → ℝ :=
  fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

lemma matVec_dotProduct {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    matVec A ⬝ᵥ matVec B = frobInner A B := by
  rw [dotProduct, frobInner_eq_sum]
  rw [← Fintype.sum_prod_type (f := fun ab : Fin p × Fin p => A ab.1 ab.2 * B ab.1 ab.2)]
  have h1 := finProdFinEquiv.sum_comp (fun idx => matVec A idx * matVec B idx)
  rw [← h1]
  refine Finset.sum_congr rfl fun ab _ => ?_
  dsimp only [matVec]
  rw [finProdFinEquiv.symm_apply_apply]

/-- For any unit-Frobenius matrix `A` (`‖A‖_F² = 1`), `⟨A, G⟩ ~ 𝒩(0, 1)` under `gaussMatMeasure p`. -/
lemma gaussMatMeasure_frobInner_law {p : ℕ} (hp : 1 ≤ p) {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : frobNormSq A = 1) :
    MeasurePreserving (fun G : Fin p → Fin p → ℝ => frobInner A (Matrix.of G))
      (gaussMatMeasure p) (gaussianReal 0 1) := by
  let Q : Matrix (Fin (p * p)) (Fin 1) ℝ := Matrix.of fun idx _ => matVec A idx
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Q, Matrix.of_apply]
    change matVec A ⬝ᵥ matVec A = 1
    rw [matVec_dotProduct]; exact hA
  have h1le : 1 ≤ p * p := by nlinarith
  have hproj := stdGauss_proj_law h1le hQ
  have hcoord := stdGauss_coord_law (p := 1) ⟨0, Nat.zero_lt_one⟩
  have hcomp := (hcoord.comp hproj).comp (matFlatEquiv_measurePreserving p)
  have hfun : (((fun y : Fin 1 → ℝ => y ⟨0, Nat.zero_lt_one⟩) ∘ (fun g => Qᵀ.mulVec g)) ∘
      matFlatEquiv p) = fun G : Fin p → Fin p → ℝ => frobInner A (Matrix.of G) := by
    funext G
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q,
      Matrix.of_apply]
    change matVec A ⬝ᵥ matVec (Matrix.of G) = frobInner A (Matrix.of G)
    exact matVec_dotProduct A (Matrix.of G)
  rwa [hfun] at hcomp

/-- For Frobenius-orthonormal `A₁, A₂` (`p ≥ 2`), `(⟨A₁, G⟩, ⟨A₂, G⟩) ~ 𝒩(0,1) × 𝒩(0,1)`. -/
lemma gaussMatMeasure_pair_frobInner_law {p : ℕ} (hp : 2 ≤ p)
    {A₁ A₂ : Matrix (Fin p) (Fin p) ℝ}
    (h1 : frobNormSq A₁ = 1) (h2 : frobNormSq A₂ = 1) (h12 : frobInner A₁ A₂ = 0) :
    MeasurePreserving
      (fun G : Fin p → Fin p → ℝ => (frobInner A₁ (Matrix.of G), frobInner A₂ (Matrix.of G)))
      (gaussMatMeasure p) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let Q : Matrix (Fin (p * p)) (Fin 2) ℝ :=
    Matrix.of fun idx c => if c = 0 then matVec A₁ idx else matVec A₂ idx
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact (matVec_dotProduct A₁ A₁).trans h1
    · exact (matVec_dotProduct A₁ A₂).trans h12
    · exact (matVec_dotProduct A₂ A₁).trans (by rw [frobInner_comm]; exact h12)
    · exact (matVec_dotProduct A₂ A₂).trans h2
  have h2le : 2 ≤ p * p := by nlinarith
  have hproj := stdGauss_proj_law h2le hQ
  let pairEq : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun ab i => if i = 0 then ab.1 else ab.2
      left_inv := fun y => by funext i; fin_cases i <;> simp
      right_inv := fun ⟨a, b⟩ => by simp
      measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      measurable_invFun := measurable_pi_iff.mpr fun i => by
        fin_cases i
        · simpa using measurable_fst
        · simpa using measurable_snd }
  have hpair_mp : MeasurePreserving pairEq (stdGauss 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨pairEq.measurable, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
    rw [Measure.map_apply pairEq.measurable (hs.prod ht)]
    have hpre : pairEq ⁻¹' (s ×ˢ t) = Set.univ.pi (fun i : Fin 2 => if i = 0 then s else t) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, pairEq, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      constructor
      · rintro ⟨h0, h1⟩ i; fin_cases i <;> simpa using ‹_›
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
    rw [hpre, stdGauss, Measure.pi_pi, Fin.prod_univ_two]
    simp
  have hcomp := (hpair_mp.comp hproj).comp (matFlatEquiv_measurePreserving p)
  have hfun : (((pairEq : (Fin 2 → ℝ) → ℝ × ℝ) ∘ (fun g => Qᵀ.mulVec g)) ∘ matFlatEquiv p) =
      fun G : Fin p → Fin p → ℝ => (frobInner A₁ (Matrix.of G), frobInner A₂ (Matrix.of G)) := by
    funext G
    apply Prod.ext
    · simp only [Function.comp_apply, pairEq, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, Matrix.of_apply, ↓reduceIte]
      exact matVec_dotProduct A₁ (Matrix.of G)
    · simp only [Function.comp_apply, pairEq, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, Matrix.of_apply, one_ne_zero,
        ↓reduceIte]
      exact matVec_dotProduct A₂ (Matrix.of G)
  rwa [hfun] at hcomp

/-- Variance of `‖g‖₂²` under `stdGauss m` is `2 m`. -/
lemma stdGauss_euclidNormSq_centered_sq_integral (m : ℕ) :
    (∫ g : Fin m → ℝ, (euclidNormSq g - (m : ℝ)) ^ 2 ∂(stdGauss m)) = 2 * (m : ℝ) := by
  let Z : Fin m → (Fin m → ℝ) → ℝ := fun r g => (g r) ^ 2 - 1
  have hsum : ∀ g : Fin m → ℝ, euclidNormSq g - (m : ℝ) = ∑ r : Fin m, Z r g := by
    intro g
    unfold euclidNormSq
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hsq : ∀ g : Fin m → ℝ,
      (euclidNormSq g - (m : ℝ)) ^ 2 = ∑ r : Fin m, ∑ s : Fin m, Z r g * Z s g := by
    intro g
    rw [hsum g, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  have hint_prod : ∀ r s : Fin m, Integrable (fun g : Fin m → ℝ => Z r g * Z s g) (stdGauss m) := by
    intro r s
    have h1 := stdGauss_integrable_chiSq_centered_quad (p := m) r s r s
    have hrew : ∀ g : Fin m → ℝ, |Z r g * Z s g| ≤ 1 + (Z r g * Z s g) ^ 2 := fun g => by
      nlinarith [sq_nonneg (|Z r g * Z s g| - 1), sq_abs (Z r g * Z s g)]
    refine ((integrable_const (1 : ℝ)).add h1).mono' ?_ (Filter.Eventually.of_forall fun g => ?_)
    · have hc : Continuous (fun g : Fin m → ℝ => Z r g * Z s g) := by
        dsimp only [Z]; fun_prop
      exact hc.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      change |Z r g * Z s g| ≤ 1 + ((g r) ^ 2 - 1) * ((g s) ^ 2 - 1) * ((g r) ^ 2 - 1) * ((g s) ^ 2 - 1)
      have hmul : (Z r g * Z s g) ^ 2 = ((g r) ^ 2 - 1) * ((g s) ^ 2 - 1) *
          ((g r) ^ 2 - 1) * ((g s) ^ 2 - 1) := by dsimp only [Z]; ring
      rw [← hmul]; exact hrew g
  simp_rw [hsq]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_prod r s]
  have hinner : ∀ r : Fin m,
      (∫ g : Fin m → ℝ, ∑ s : Fin m, Z r g * Z s g ∂(stdGauss m)) = 2 := by
    intro r
    rw [integral_finsetSum _ fun s _ => hint_prod r s]
    rw [Finset.sum_eq_single r]
    · have hlaw := stdGauss_coord_law (p := m) r
      have hmap := integral_map (μ := stdGauss m) (f := fun x : ℝ => (x ^ 2 - 1) ^ 2)
        hlaw.measurable.aemeasurable (by fun_prop : Continuous (fun x : ℝ => (x ^ 2 - 1) ^ 2)).aestronglyMeasurable
      rw [hlaw.map_eq, gaussianReal_chiSq_centered_moments.2.1] at hmap
      simpa [Z, sq] using hmap.symm
    · intro s _ hsr
      have hmul := stdGauss_mul_coord_integral (p := m) (Ne.symm hsr)
        (f := fun x : ℝ => x ^ 2 - 1) (h := fun x : ℝ => x ^ 2 - 1)
        (by simpa [pow_one] using integrable_gaussianReal_chiSq_centered_pow 1)
        (by simpa [pow_one] using integrable_gaussianReal_chiSq_centered_pow 1)
      have h0 : (∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1)) = 0 := gaussianReal_chiSq_centered_moments.1
      dsimp only [Z]
      rw [hmul, h0, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private abbrev SymIdx (p : ℕ) := {ab : Fin p × Fin p // ab.1 ≤ ab.2}

private lemma card_symIdx (p : ℕ) : 2 * Fintype.card (SymIdx p) = p * (p + 1) := by
  let Sle : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.1 ≤ ab.2
  let Slt : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.1 < ab.2
  let Sgt : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.2 < ab.1
  let Seq : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.1 = ab.2
  have h1 : Sle.card = Fintype.card (SymIdx p) := by
    rw [Fintype.card_subtype]
  have h2 : Sle.card + Sgt.card = p * p := by
    have hdisj : Disjoint Sle Sgt := by
      rw [Finset.disjoint_filter]
      intro ab _ hle hgt; exact not_lt_of_ge hle hgt
    have hunion : Sle ∪ Sgt = Finset.univ := by
      ext ab; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Sle, Sgt]
      exact le_or_gt ab.1 ab.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have h3 : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hab ⊢
      exact hab
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ab hab; refine ⟨(ab.2, ab.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hab ⊢; exact hab
  have h4 : Seq.card = p := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun ab _ => ab.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Seq] at ha hb
        exact Prod.ext h (ha.symm.trans (h.trans hb))
      · intro a _; exact ⟨(a, a), by simp [Seq], rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have h5 : Sle.card = Slt.card + Seq.card := by
    have hdisj : Disjoint Slt Seq := by
      rw [Finset.disjoint_filter]; intro ab _ hlt heq; exact ne_of_lt hlt heq
    have hunion : Slt ∪ Seq = Sle := by
      ext ab; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Seq,
        Sle]
      exact le_iff_lt_or_eq.symm
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hpp : p * (p + 1) = p * p + p := by ring
  omega

/-- Exact Chebyshev tail for `‖G_sym‖_F²` at ANY relative tolerance `δ > 0`:
    for `m = p(p+1)/2`, `Pr(|‖G_sym‖_F² - m| ≥ δ m) ≤ 4 / (δ² p (p + 1))`. -/
lemma gaussMatMeasure_symPart_frobNormSq_tail_eps {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let m : ℝ := (p : ℝ) * ((p : ℝ) + 1) / 2
    gaussMatMeasure p {G : Fin p → Fin p → ℝ |
      δ * m ≤ |frobNormSq (symPart (Matrix.of G)) - m|} ≤
      ENNReal.ofReal (4 / (δ ^ 2 * (p : ℝ) * ((p : ℝ) + 1))) := by
  intro m
  set M : ℕ := Fintype.card (SymIdx p)
  have h2M : 2 * M = p * (p + 1) := card_symIdx p
  have hM_eq : (M : ℝ) = m := by
    have hR : (2 : ℝ) * (M : ℝ) = (p : ℝ) * ((p : ℝ) + 1) := by exact_mod_cast h2M
    dsimp only [m]; linarith
  have hM_le : M ≤ p * p := by nlinarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hM_eq]; dsimp only [m]; positivity
  let eSym : SymIdx p ≃ Fin M := Fintype.equivFin (SymIdx p)
  let Q : Matrix (Fin (p * p)) (Fin M) ℝ := Matrix.of fun idx j =>
    let ab := finProdFinEquiv.symm idx
    let rc := (eSym.symm j).1
    if rc.1 = rc.2 then (if ab.1 = rc.1 ∧ ab.2 = rc.2 then 1 else 0)
    else (if (ab.1 = rc.1 ∧ ab.2 = rc.2) ∨ (ab.1 = rc.2 ∧ ab.2 = rc.1) then (Real.sqrt 2)⁻¹ else 0)
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hsum := finProdFinEquiv.sum_comp (fun idx => Q idx i * Q idx j)
    rw [← hsum]
    set u := eSym.symm i
    set v := eSym.symm j
    have hij_iff : i = j ↔ u.1 = v.1 := by
      constructor
      · intro h; subst h; rfl
      · intro h; exact eSym.symm.injective (Subtype.ext h)
    have hterm : ∀ ab : Fin p × Fin p,
        Q (finProdFinEquiv ab) i * Q (finProdFinEquiv ab) j =
          (if u.1.1 = u.1.2 then (if ab = u.1 then (1 : ℝ) else 0)
            else if ab = u.1 ∨ ab = (u.1.2, u.1.1) then (Real.sqrt 2)⁻¹ else 0) *
          (if v.1.1 = v.1.2 then (if ab = v.1 then (1 : ℝ) else 0)
            else if ab = v.1 ∨ ab = (v.1.2, v.1.1) then (Real.sqrt 2)⁻¹ else 0) := by
      intro ⟨a, b⟩
      dsimp only [Q, Matrix.of_apply, u, v]
      rw [finProdFinEquiv.symm_apply_apply]
      simp [Prod.ext_iff]
    simp_rw [hterm]
    by_cases hu : u.1.1 = u.1.2
    · simp only [hu, ↓reduceIte]
      rw [Finset.sum_eq_single u.1]
      · simp only [↓reduceIte, one_mul]
        by_cases hv : v.1.1 = v.1.2
        · simp only [hv, ↓reduceIte, hij_iff]
        · have hne1 : u.1 ≠ v.1 := fun h => hv (by rw [← h]; exact hu)
          have hne2 : u.1 ≠ (v.1.2, v.1.1) := fun h => by
            have h1 : u.1.1 = v.1.2 := congrArg Prod.fst h
            have h2 : u.1.2 = v.1.1 := congrArg Prod.snd h
            exact hv (by rw [← h2, ← h1, hu])
          have hij : i ≠ j := mt hij_iff.mp hne1
          simp [hv, hne1, hne2, hij]
      · intro ab _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hu, ↓reduceIte]
      have hu_lt : u.1.1 < u.1.2 := lt_of_le_of_ne u.2 hu
      have hswap_ne : u.1 ≠ (u.1.2, u.1.1) := fun h => hu (congrArg Prod.fst h)
      have hpair : ∀ f : Fin p × Fin p → ℝ,
          (∑ ab : Fin p × Fin p,
            (if ab = u.1 ∨ ab = (u.1.2, u.1.1) then (Real.sqrt 2)⁻¹ else 0) * f ab) =
            (Real.sqrt 2)⁻¹ * f u.1 + (Real.sqrt 2)⁻¹ * f (u.1.2, u.1.1) := by
        intro f
        rw [← Finset.sum_subset (s₁ := {u.1, (u.1.2, u.1.1)}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hswap_ne]; simp
        · intro ab _ hab
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hab
          simp [hab.1, hab.2]
      rw [hpair]
      by_cases hv : v.1.1 = v.1.2
      · have hne1 : u.1 ≠ v.1 := fun h => hu (by rw [h]; exact hv)
        have hne2 : (u.1.2, u.1.1) ≠ v.1 := fun h => by
          have h1 : u.1.2 = v.1.1 := congrArg Prod.fst h
          have h2 : u.1.1 = v.1.2 := congrArg Prod.snd h
          exact hu (by rw [h2, ← hv, h1])
        have hij : i ≠ j := mt hij_iff.mp hne1
        simp [hv, hne1, hne2, hij]
      · simp only [hv, ↓reduceIte]
        have hv_lt : v.1.1 < v.1.2 := lt_of_le_of_ne v.2 hv
        have hno_cross : u.1 ≠ (v.1.2, v.1.1) := fun h => by
          have h1 : u.1.1 = v.1.2 := congrArg Prod.fst h
          have h2 : u.1.2 = v.1.1 := congrArg Prod.snd h
          omega
        have hno_cross2 : (u.1.2, u.1.1) ≠ v.1 := fun h => by
          have h1 : u.1.2 = v.1.1 := congrArg Prod.fst h
          have h2 : u.1.1 = v.1.2 := congrArg Prod.snd h
          omega
        by_cases hij : i = j
        · have huv : u.1 = v.1 := hij_iff.mp hij
          simp only [hij, ↓reduceIte, huv, true_or, or_true]
          have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
          linarith
        · have huv : u.1 ≠ v.1 := mt hij_iff.mpr hij
          have hswap_ne2 : (u.1.2, u.1.1) ≠ (v.1.2, v.1.1) := fun h =>
            huv (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          simp [hij, huv, hno_cross, hno_cross2, hswap_ne2]
  have hproj_mp : MeasurePreserving (fun G : Fin p → Fin p → ℝ => Qᵀ.mulVec (matFlatEquiv p G))
      (gaussMatMeasure p) (stdGauss M) :=
    (stdGauss_proj_law hM_le hQ).comp (matFlatEquiv_measurePreserving p)
  have hnorm_eq : ∀ G : Fin p → Fin p → ℝ,
      euclidNormSq (Qᵀ.mulVec (matFlatEquiv p G)) = frobNormSq (symPart (Matrix.of G)) := by
    intro G
    have hcoord : ∀ j : Fin M,
        ((Qᵀ.mulVec (matFlatEquiv p G)) j) ^ 2 =
          let rc := (eSym.symm j).1
          if rc.1 = rc.2 then ((symPart (Matrix.of G)) rc.1 rc.2) ^ 2
          else ((symPart (Matrix.of G)) rc.1 rc.2) ^ 2 + ((symPart (Matrix.of G)) rc.2 rc.1) ^ 2 := by
      intro j
      set u := eSym.symm j
      have hval : (Qᵀ.mulVec (matFlatEquiv p G)) j =
          ∑ ab : Fin p × Fin p, Q (finProdFinEquiv ab) j * G ab.1 ab.2 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [← finProdFinEquiv.sum_comp fun idx => Q idx j * matFlatEquiv p G idx]
        refine Finset.sum_congr rfl fun ab _ => ?_
        dsimp only [matFlatEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        rw [finProdFinEquiv.symm_apply_apply]
      rw [hval]
      have hQab : ∀ ab : Fin p × Fin p,
          Q (finProdFinEquiv ab) j =
            if u.1.1 = u.1.2 then (if ab.1 = u.1.1 ∧ ab.2 = u.1.2 then 1 else 0)
            else if (ab.1 = u.1.1 ∧ ab.2 = u.1.2) ∨ (ab.1 = u.1.2 ∧ ab.2 = u.1.1) then
              (Real.sqrt 2)⁻¹ else 0 := fun ab => by
        dsimp only [Q, Matrix.of_apply]
        rw [finProdFinEquiv.symm_apply_apply]
      simp_rw [hQab]
      by_cases hu : u.1.1 = u.1.2
      · simp only [hu, ↓reduceIte]
        have hsum1 : (∑ ab : Fin p × Fin p,
            (if ab.1 = u.1.2 ∧ ab.2 = u.1.2 then (1 : ℝ) else 0) * G ab.1 ab.2) =
            G u.1.2 u.1.2 := by
          rw [Finset.sum_eq_single (u.1.2, u.1.2)]
          · simp
          · intro ab _ hab
            have hne : ¬ (ab.1 = u.1.2 ∧ ab.2 = u.1.2) := fun h => hab (Prod.ext h.1 h.2)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.of_apply]
        ring
      · simp only [hu, ↓reduceIte]
        have hswap_ne : u.1 ≠ (u.1.2, u.1.1) := fun h => hu (congrArg Prod.fst h)
        have hsum2 : (∑ ab : Fin p × Fin p,
            (if (ab.1 = u.1.1 ∧ ab.2 = u.1.2) ∨ (ab.1 = u.1.2 ∧ ab.2 = u.1.1) then
              (Real.sqrt 2)⁻¹ else 0) * G ab.1 ab.2) =
            (Real.sqrt 2)⁻¹ * (G u.1.1 u.1.2 + G u.1.2 u.1.1) := by
          rw [← Finset.sum_subset (s₁ := {u.1, (u.1.2, u.1.1)}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hswap_ne]
            simp only [and_self, true_or, or_true, ↓reduceIte]
            ring
          · intro ab _ hab
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hab
            have hne : ¬ ((ab.1 = u.1.1 ∧ ab.2 = u.1.2) ∨ (ab.1 = u.1.2 ∧ ab.2 = u.1.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hab.1 (Prod.ext h1 h2)
              · exact hab.2 (Prod.ext h1 h2)
            simp [hne]
        rw [hsum2, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
        simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.of_apply, smul_eq_mul]
        ring
    unfold euclidNormSq
    simp_rw [hcoord]
    rw [eSym.symm.sum_comp (fun u : SymIdx p =>
      if u.1.1 = u.1.2 then ((symPart (Matrix.of G)) u.1.1 u.1.2) ^ 2
      else ((symPart (Matrix.of G)) u.1.1 u.1.2) ^ 2 + ((symPart (Matrix.of G)) u.1.2 u.1.1) ^ 2)]
    rw [frobNormSq_eq_sum]
    rw [← Fintype.sum_prod_type (f := fun ab : Fin p × Fin p => ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2)]
    let Sle : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.1 ≤ ab.2
    let Slt : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.1 < ab.2
    let Sgt : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.2 < ab.1
    let Seq : Finset (Fin p × Fin p) := Finset.univ.filter fun ab => ab.1 = ab.2
    have hattach : (∑ u : SymIdx p,
        if u.1.1 = u.1.2 then ((symPart (Matrix.of G)) u.1.1 u.1.2) ^ 2
        else ((symPart (Matrix.of G)) u.1.1 u.1.2) ^ 2 + ((symPart (Matrix.of G)) u.1.2 u.1.1) ^ 2) =
      ∑ ab ∈ Sle,
        if ab.1 = ab.2 then ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2
        else ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2 + ((symPart (Matrix.of G)) ab.2 ab.1) ^ 2 := by
      rw [← Finset.sum_coe_sort Sle]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun ab => by simp [Sle]) _ _ fun _ => rfl
    rw [hattach]
    have hdisj1 : Disjoint Slt Seq := by
      rw [Finset.disjoint_filter]; intro ab _ hlt heq; exact ne_of_lt hlt heq
    have hunion1 : Slt ∪ Seq = Sle := by
      ext ab; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Seq,
        Sle]; exact le_iff_lt_or_eq.symm
    have hdisj2 : Disjoint Sle Sgt := by
      rw [Finset.disjoint_filter]; intro ab _ hle hgt; exact not_lt_of_ge hle hgt
    have hunion2 : Sle ∪ Sgt = Finset.univ := by
      ext ab; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sle, Sgt]
      exact iff_true_intro (le_or_gt ab.1 ab.2)
    rw [← hunion1, Finset.sum_union hdisj1]
    have hlt_sum : (∑ ab ∈ Slt, if ab.1 = ab.2 then ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2
        else ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2 + ((symPart (Matrix.of G)) ab.2 ab.1) ^ 2) =
      (∑ ab ∈ Slt, ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2) +
        (∑ ab ∈ Sgt, ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2) := by
      have h1 : ∀ ab ∈ Slt, (if ab.1 = ab.2 then ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2
          else ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2 + ((symPart (Matrix.of G)) ab.2 ab.1) ^ 2) =
          ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2 + ((symPart (Matrix.of G)) ab.2 ab.1) ^ 2 := by
        intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt] at hab
        rw [ite_eq_right (ne_of_lt hab)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ab hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hab ⊢
        exact hab
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ab hab; refine ⟨(ab.2, ab.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hab ⊢; exact hab
    have heq_sum : (∑ ab ∈ Seq, if ab.1 = ab.2 then ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2
        else ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2 + ((symPart (Matrix.of G)) ab.2 ab.1) ^ 2) =
      ∑ ab ∈ Seq, ((symPart (Matrix.of G)) ab.1 ab.2) ^ 2 := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Seq] at hab
      rw [ite_eq_left hab]
    rw [hlt_sum, heq_sum]
    conv_rhs => rw [← hunion2, Finset.sum_union hdisj2, ← hunion1, Finset.sum_union hdisj1]
    ring
  -- Transport via `hproj_mp` and apply Chebyshev on `stdGauss M`
  let S_M : Set (Fin M → ℝ) := {g : Fin M → ℝ | δ * (M : ℝ) ≤ |euclidNormSq g - (M : ℝ)|}
  have hS_meas : MeasurableSet S_M :=
    (((euclidNormSq_continuous M).sub continuous_const).abs.measurable) measurableSet_Ici
  have hpre : (fun G : Fin p → Fin p → ℝ => Qᵀ.mulVec (matFlatEquiv p G)) ⁻¹' S_M =
      {G : Fin p → Fin p → ℝ | δ * m ≤ |frobNormSq (symPart (Matrix.of G)) - m|} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_M, hnorm_eq, hM_eq]
  rw [← hpre, ← Measure.map_apply hproj_mp.measurable hS_meas, hproj_mp.map_eq]
  have hint_sq : Integrable (fun g : Fin M → ℝ => (euclidNormSq g - (M : ℝ)) ^ 2) (stdGauss M) := by
    have h2 := stdGauss_integrable_euclidNormSq_pow (p := M) 2
    refine ((h2.const_mul (2 : ℝ)).add (integrable_const (2 * (M : ℝ) ^ 2))).mono'
      (((euclidNormSq_continuous M).sub continuous_const).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (euclidNormSq g - (M : ℝ)) ^ 2 ≤ 2 * euclidNormSq g ^ 2 + 2 * (M : ℝ) ^ 2
    nlinarith [sq_nonneg (euclidNormSq g + (M : ℝ))]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss M)
    (f := fun g => (euclidNormSq g - (M : ℝ)) ^ 2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint_sq ((δ * (M : ℝ)) ^ 2)
  have hsub : S_M ⊆ {g : Fin M → ℝ | (δ * (M : ℝ)) ^ 2 ≤ (euclidNormSq g - (M : ℝ)) ^ 2} := by
    intro g hg
    rw [Set.mem_ofPred_eq, ← sq_abs (euclidNormSq g - (M : ℝ))]
    exact pow_le_pow_left₀ (by positivity) hg 2
  have hle : (δ * (M : ℝ)) ^ 2 * (stdGauss M S_M).toReal ≤ 2 * (M : ℝ) := by
    calc (δ * (M : ℝ)) ^ 2 * (stdGauss M S_M).toReal
        ≤ (δ * (M : ℝ)) ^ 2 *
            (stdGauss M {g | (δ * (M : ℝ)) ^ 2 ≤ (euclidNormSq g - (M : ℝ)) ^ 2}).toReal :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
            (by positivity)
      _ ≤ ∫ g, (euclidNormSq g - (M : ℝ)) ^ 2 ∂(stdGauss M) := hmarkov
      _ = 2 * (M : ℝ) := stdGauss_euclidNormSq_centered_sq_integral M
  have htoReal : (stdGauss M S_M).toReal ≤ 4 / (δ ^ 2 * (p : ℝ) * ((p : ℝ) + 1)) := by
    have hden : 0 < (δ * (M : ℝ)) ^ 2 := by positivity
    have h1 := (le_div_iff₀' hden).mpr hle
    have h2 : 2 * (M : ℝ) / (δ * (M : ℝ)) ^ 2 = 4 / (δ ^ 2 * (p : ℝ) * ((p : ℝ) + 1)) := by
      rw [hM_eq]; dsimp only [m]
      have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      field_simp [ne_of_gt hδ, ne_of_gt hpR]; ring
    rwa [h2] at h1
  calc stdGauss M S_M
      = ENNReal.ofReal (stdGauss M S_M).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (4 / (δ ^ 2 * (p : ℝ) * ((p : ℝ) + 1))) := ENNReal.ofReal_le_ofReal htoReal

/-! ## 2. Good Gaussian objective event `ℰ_G` and sharp spherical tail (4.1) -/

/-- The good Gaussian objective event `ℰ_G` of Step 4.1. -/
def GoodGaussObj (p : ℕ) (G : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  |G.trace / (p : ℝ)| ≤ Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ∧
  (1 / 2 : ℝ) ≤ sigmaG G ^ 2 ∧ sigmaG G ^ 2 ≤ 3 / 2 ∧
  opNorm (symPart G) ≤ 6 * Real.sqrt (p : ℝ)

lemma goodGaussObj_measurableSet (p : ℕ) :
    MeasurableSet {G : Fin p → Fin p → ℝ | GoodGaussObj p (Matrix.of G)} := by
  have htr : Continuous (fun G : Fin p → Fin p → ℝ => |(Matrix.of G).trace / (p : ℝ)|) := by
    have ht : Continuous (fun G : Fin p → Fin p → ℝ => (Matrix.of G).trace) :=
      continuous_finsetSum _ fun a _ => (continuous_apply a).comp (continuous_apply a)
    fun_prop
  have hsig : Continuous (fun G : Fin p → Fin p → ℝ => sigmaG (Matrix.of G) ^ 2) :=
    (sigmaG_of_continuous p).pow 2
  have hsym : Continuous (fun G : Fin p → Fin p → ℝ => symPart (Matrix.of G)) := by
    refine continuous_matrix fun a b => ?_
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
      smul_eq_mul]
    have h1 : Continuous (fun G : Fin p → Fin p → ℝ => G a b) :=
      (continuous_apply b).comp (continuous_apply a)
    have h2 : Continuous (fun G : Fin p → Fin p → ℝ => G b a) :=
      (continuous_apply a).comp (continuous_apply b)
    fun_prop
  have hop : Continuous (fun G : Fin p → Fin p → ℝ => opNorm (symPart (Matrix.of G))) :=
    (opNorm_continuous p).comp hsym
  have heq : {G : Fin p → Fin p → ℝ | GoodGaussObj p (Matrix.of G)} =
      {G | |(Matrix.of G).trace / (p : ℝ)| ≤ Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))} ∩
      {G | (1 / 2 : ℝ) ≤ sigmaG (Matrix.of G) ^ 2} ∩
      {G | sigmaG (Matrix.of G) ^ 2 ≤ 3 / 2} ∩
      {G | opNorm (symPart (Matrix.of G)) ≤ 6 * Real.sqrt (p : ℝ)} := by
    ext G; simp [GoodGaussObj, and_assoc]
  rw [heq]
  exact (((htr.measurable measurableSet_Iic).inter (hsig.measurable measurableSet_Ici)).inter
    (hsig.measurable measurableSet_Iic)).inter (hop.measurable measurableSet_Iic)

/-- Deterministic consequences of `GoodGaussObj p G` for `p ≥ 20`. -/
lemma goodGaussObj_props {p : ℕ} (hp : 20 ≤ p) {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : GoodGaussObj p G) :
    NonScalarSym G ∧ 0 < sigmaG G ∧ (sigmaG G)⁻¹ ≤ Real.sqrt 2 ∧
      opNorm (normG G) ≤ 10 * Real.sqrt (p : ℝ) ∧
      frobNormSq (normG G) = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
  have hp0 : 0 < p := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp
  have hσ_nn : 0 ≤ sigmaG G := Real.sqrt_nonneg _
  have hσ_pos : 0 < sigmaG G := by
    by_contra h0
    have hle : sigmaG G = 0 := le_antisymm (not_lt.mp h0) hσ_nn
    have hsq := hG.2.1
    rw [hle, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  have hns : NonScalarSym G := by
    rintro ⟨c, hc⟩
    have htr : G.trace = c * (p : ℝ) := by
      rw [← symPart_trace, hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have htf : traceFreePart G = 0 := by
      unfold traceFreePart
      rw [hc, htr, mul_div_cancel_right₀ c (by linarith : (p : ℝ) ≠ 0), sub_self]
    have hsig0 : sigmaG G = 0 := by
      unfold sigmaG; rw [htf, frobNormSq_eq_sum]; simp
    linarith
  have hinv_le : (sigmaG G)⁻¹ ≤ Real.sqrt 2 := by
    have hsq_le : ((sigmaG G)⁻¹) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      have hpos2 : 0 < sigmaG G ^ 2 := by positivity
      rw [inv_le_comm₀ hpos2 (by norm_num)]
      linarith [hG.2.1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg 2) hsq_le
  have hlog_le : 2 * Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog_sq : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (p : ℝ))]
      rw [Real.log_pow]; norm_num
    have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : 4 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      have hsq : (4 * Real.sqrt (p : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq
    rw [div_le_one (by linarith)]
    linarith
  have htr_le1 : |G.trace / (p : ℝ)| ≤ 1 :=
    hG.1.trans ((Real.sqrt_le_sqrt hlog_le).trans (by norm_num))
  have htf_op : opNorm (traceFreePart G) ≤ 6 * Real.sqrt (p : ℝ) + 1 := by
    unfold traceFreePart
    calc opNorm (symPart G - (G.trace / (p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ))
        ≤ opNorm (symPart G) + opNorm ((G.trace / (p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
          opNorm_sub_le hp0 _ _
      _ = opNorm (symPart G) + |G.trace / (p : ℝ)| * opNorm (1 : Matrix (Fin p) (Fin p) ℝ) := by
          rw [opNorm_smul hp0]
      _ = opNorm (symPart G) + |G.trace / (p : ℝ)| := by rw [opNorm_one hp0, mul_one]
      _ ≤ 6 * Real.sqrt (p : ℝ) + 1 := add_le_add hG.2.2.2 htr_le1
  have hnorm_op : opNorm (normG G) ≤ 10 * Real.sqrt (p : ℝ) := by
    unfold normG
    rw [opNorm_smul hp0, abs_of_nonneg (inv_nonneg.mpr hσ_nn)]
    have hsqrt2 : Real.sqrt 2 ≤ 1.5 := by
      have hsq : (Real.sqrt 2) ^ 2 ≤ (1.5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hsqrtp : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have hsq : (4 : ℝ) ^ 2 ≤ (Real.sqrt (p : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
    have h1 : (sigmaG G)⁻¹ * opNorm (traceFreePart G) ≤ 1.5 * (6 * Real.sqrt (p : ℝ) + 1) :=
      mul_le_mul (hinv_le.trans hsqrt2) htf_op (opNorm_nonneg _) (by norm_num)
    linarith
  exact ⟨hns, hσ_pos, hinv_le, hnorm_op, normG_frobNormSq hp0 hns⟩

/-- `Pr(¬ GoodGaussObj p G) ≤ 2/p + 64/(p(p+1)) + 2 exp(-2.3 p)` for `p ≥ 20`. -/
lemma gaussMatMeasure_not_goodGaussObj_le {p : ℕ} (hp : 20 ≤ p) :
    gaussMatMeasure p {G : Fin p → Fin p → ℝ | ¬ GoodGaussObj p (Matrix.of G)} ≤
      ENNReal.ofReal (2 / (p : ℝ) + 64 / ((p : ℝ) * ((p : ℝ) + 1)) +
        2 * Real.exp (-2.3 * (p : ℝ))) := by
  have hp0 : 0 < p := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp
  let m : ℝ := (p : ℝ) * ((p : ℝ) + 1) / 2
  have hsub : {G : Fin p → Fin p → ℝ | ¬ GoodGaussObj p (Matrix.of G)} ⊆
      {G | Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ |(Matrix.of G).trace / (p : ℝ)|} ∪
      {G | m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|} ∪
      {G | 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G))} := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨htr, hfrob⟩, hop⟩ := hnot
    apply hG
    refine ⟨htr.le, ?_, ?_, hop.le⟩
    · have htr_sq : (Matrix.of G).trace ^ 2 / (p : ℝ) ≤ 2 * Real.log (p : ℝ) := by
        have h1 : ((Matrix.of G).trace / (p : ℝ)) ^ 2 ≤ 2 * Real.log (p : ℝ) / (p : ℝ) := by
          rw [← sq_abs]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) htr.le 2
          rwa [Real.sq_sqrt (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ p); positivity)]
            at hsq
        have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ p)
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have hl : (p : ℝ) * ((Matrix.of G).trace / (p : ℝ)) ^ 2 = (Matrix.of G).trace ^ 2 / (p : ℝ) := by
          field_simp [hpne]
        have hr : (p : ℝ) * (2 * Real.log (p : ℝ) / (p : ℝ)) = 2 * Real.log (p : ℝ) := by
          field_simp [hpne]
        linarith
      have hf_lo : 3 * m / 4 ≤ frobNormSq (symPart (Matrix.of G)) := by
        have := (abs_lt.mp hfrob).1; linarith
      have htf_lo : 3 * m / 4 - 2 * Real.log (p : ℝ) ≤ frobNormSq (traceFreePart (Matrix.of G)) := by
        rw [frobNormSq_traceFreePart_eq hp0]; linarith
      have hlog_p : Real.log (p : ℝ) ≤ (p : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      unfold sigmaG
      rw [Real.sq_sqrt (by have := frobNormSq_nonneg (traceFreePart (Matrix.of G)); positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      dsimp only [m] at htf_lo
      nlinarith
    · have hf_hi : frobNormSq (symPart (Matrix.of G)) ≤ 5 * m / 4 := by
        have := (abs_lt.mp hfrob).2; linarith
      have htf_hi : frobNormSq (traceFreePart (Matrix.of G)) ≤ 5 * m / 4 := by
        rw [frobNormSq_traceFreePart_eq hp0]
        have hnn : 0 ≤ (Matrix.of G).trace ^ 2 / (p : ℝ) := by positivity
        linarith
      unfold sigmaG
      rw [Real.sq_sqrt (by have := frobNormSq_nonneg (traceFreePart (Matrix.of G)); positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      dsimp only [m] at htf_hi
      nlinarith
  have h1 := gaussMatMeasure_trace_tail (p := p) (by omega)
  have h2 := gaussMatMeasure_symPart_frobNormSq_tail (p := p) (by omega)
  have h3 := gaussMatMeasure_symPart_opNorm_tail (p := p) hp0
  calc gaussMatMeasure p {G | ¬ GoodGaussObj p (Matrix.of G)}
      ≤ gaussMatMeasure p _ := measure_mono hsub
    _ ≤ gaussMatMeasure p {G | Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤
            |(Matrix.of G).trace / (p : ℝ)|} +
          gaussMatMeasure p {G | m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|} +
          gaussMatMeasure p {G | 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G))} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (2 / (p : ℝ)) + ENNReal.ofReal (64 / ((p : ℝ) * ((p : ℝ) + 1))) +
          ENNReal.ofReal (2 * Real.exp (-2.3 * (p : ℝ))) :=
        add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (2 / (p : ℝ) + 64 / ((p : ℝ) * ((p : ℝ) + 1)) +
          2 * Real.exp (-2.3 * (p : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Chi-square lower tail at `(15/16) p`: `Pr(‖g‖₂² ≤ (15/16) p) ≤ exp(-p / 2048)`. -/
lemma chiSq_lower_tail_15_16 (p : ℕ) :
    stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(p : ℝ) / 2048)) := by
  have hmgf := stdGauss_exp_diag_sq_lintegral (p := p) (a := fun _ => -(1 / 30 : ℝ))
    (fun _ => by norm_num)
  have h1 : ∀ g : Fin p → ℝ,
      (∑ r : Fin p, -(1 / 30 : ℝ) * (g r) ^ 2) = -(1 / 30 : ℝ) * euclidNormSq g := by
    intro g; rw [euclidNormSq, Finset.mul_sum]
  simp_rw [h1] at hmgf
  have h2 : (∏ _r : Fin p, (Real.sqrt (1 - 2 * -(1 / 30 : ℝ)))⁻¹) =
      ((Real.sqrt (16 / 15 : ℝ))⁻¹) ^ p := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2; norm_num
  rw [h2] at hmgf
  have hf_meas : Measurable (fun g : Fin p → ℝ =>
      ENNReal.ofReal (Real.exp (-(1 / 30 : ℝ) * euclidNormSq g))) :=
    ((Real.continuous_exp.comp (continuous_const.mul (euclidNormSq_continuous p))).measurable).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss p) hf_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (-(p : ℝ) / 32)))
  have hsub : {g : Fin p → ℝ | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)} ⊆
      {g : Fin p → ℝ | ENNReal.ofReal (Real.exp (-(p : ℝ) / 32)) ≤
        ENNReal.ofReal (Real.exp (-(1 / 30 : ℝ) * euclidNormSq g))} := by
    intro g hg
    have hg' : euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ) := hg
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have hmul : ENNReal.ofReal (Real.exp (-(p : ℝ) / 32)) *
      stdGauss p {g : Fin p → ℝ | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)} ≤
      ENNReal.ofReal (((Real.sqrt (16 / 15 : ℝ))⁻¹) ^ p) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (hmgf ▸ hmarkov)
  have hbase : Real.exp (1 / 32 : ℝ) * (Real.sqrt (16 / 15 : ℝ))⁻¹ ≤ Real.exp (-(1 / 2048 : ℝ)) := by
    have hpos : 0 < Real.sqrt (16 / 15 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [mul_inv_le_iff₀ hpos, ← div_le_iff₀' (Real.exp_pos (-(1 / 2048 : ℝ))), ← Real.exp_sub]
    have h65 : (1 / 32 : ℝ) - -(1 / 2048 : ℝ) = 65 / 2048 := by norm_num
    rw [h65]
    have hexp_neg : (1983 / 2048 : ℝ) ≤ Real.exp (-(65 / 2048 : ℝ)) := by
      have h := Real.add_one_le_exp (-(65 / 2048 : ℝ)); linarith
    have hexp_sq : (15 / 16 : ℝ) ≤ Real.exp (-(65 / 1024 : ℝ)) := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1983 / 2048) hexp_neg 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * -(65 / 2048 : ℝ) = -(65 / 1024 : ℝ) by norm_num] at hsq
      linarith [show (15 / 16 : ℝ) ≤ (1983 / 2048 : ℝ) ^ 2 by norm_num]
    have hle_sq : Real.exp (65 / 1024 : ℝ) ≤ 16 / 15 := by
      rw [← inv_inv (Real.exp (65 / 1024 : ℝ)), ← Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hsq2 : (Real.exp (65 / 2048 : ℝ)) ^ 2 ≤ (Real.sqrt (16 / 15 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul, Real.sq_sqrt (by norm_num),
        show (2 : ℕ) * (65 / 2048 : ℝ) = 65 / 1024 by norm_num]
      exact hle_sq
    exact le_of_pow_le_pow_left₀ two_ne_zero (le_of_lt hpos) hsq2
  have hpow_le : Real.exp ((p : ℝ) / 32) * ((Real.sqrt (16 / 15 : ℝ))⁻¹) ^ p ≤
      Real.exp (-(p : ℝ) / 2048) := by
    rw [show Real.exp ((p : ℝ) / 32) = (Real.exp (1 / 32 : ℝ)) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [show Real.exp (-(p : ℝ) / 2048) = (Real.exp (-(1 / 2048 : ℝ))) ^ p by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase p
  calc stdGauss p {g | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)}
      = ENNReal.ofReal (Real.exp ((p : ℝ) / 32)) *
          (ENNReal.ofReal (Real.exp (-(p : ℝ) / 32)) *
            stdGauss p {g | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            show (p : ℝ) / 32 + -(p : ℝ) / 32 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one,
            one_mul]
    _ ≤ ENNReal.ofReal (Real.exp ((p : ℝ) / 32)) *
          ENNReal.ofReal (((Real.sqrt (16 / 15 : ℝ))⁻¹) ^ p) := mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp ((p : ℝ) / 32) * ((Real.sqrt (16 / 15 : ℝ))⁻¹) ^ p) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(p : ℝ) / 2048)) := ENNReal.ofReal_le_ofReal hpow_le

/-- One-sided sharp spherical quadratic-form tail for any symmetric traceless `H` with
    `‖H‖_F² = p(p+2)/2` and `‖H‖_op ≤ 10 √p`. -/
lemma spherical_quadForm_sharp_upper_tail {p : ℕ} (hp : 32 ≤ p)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH_herm : H.IsHermitian) (hH_tr : H.trace = 0)
    (hH_frob : frobNormSq H = (p : ℝ) * ((p : ℝ) + 2) / 2)
    (hH_op : opNorm H ≤ 10 * Real.sqrt (p : ℝ))
    {t : ℝ} (ht_pos : 0 < t) (ht_hi : t ≤ 5 * Real.sqrt (Real.log (p : ℝ)))
    (hp_log : 3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ)) :
    sphereMeasure p {d : Fin p → ℝ | t ≤ d ⬝ᵥ H.mulVec d} ≤
      ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2) + Real.exp (-(p : ℝ) / 2048)) := by
  have hp0 : 0 < p := by omega
  have hpR : (32 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨U, ev, hU1, hU2, hspec⟩ := isHermitian_spectral_decomp hH_herm
  have htr : ∑ r : Fin p, ev r = 0 := by
    have h2 : (U * Matrix.diagonal ev * Uᵀ).trace = ∑ r : Fin p, ev r := by
      rw [Matrix.trace_mul_comm (U * Matrix.diagonal ev) Uᵀ, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, Matrix.trace_diagonal]
    rw [← h2, ← hspec]; exact hH_tr
  have hfrob : ∑ r : Fin p, (ev r) ^ 2 = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
    have h2 : frobNormSq (U * Matrix.diagonal ev * Uᵀ) = ∑ r : Fin p, (ev r) ^ 2 := by
      rw [frobNormSq_conj_orth hU1, frobNormSq_eq_sum]
      refine Finset.sum_congr rfl fun r _ => by simp [Matrix.diagonal_apply]
    rw [← h2, ← hspec]; exact hH_frob
  have hev_le : ∀ r : Fin p, |ev r| ≤ 10 * Real.sqrt (p : ℝ) := by
    intro r
    have h1 := opNorm_diagonal_eq_sup hp0 ev r
    have h2 : opNorm (Matrix.diagonal ev) = opNorm H := by rw [hspec, opNorm_conj_orth hU1]
    linarith [h2 ▸ h1]
  let lam : ℝ := (15 / 16 : ℝ) * t / ((p : ℝ) + 2)
  have hlam_pos : 0 < lam := by positivity
  have h2lam_ev : ∀ r : Fin p, |2 * lam * ev r| ≤ 1 / 32 := by
    intro r
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlam_pos]
    have h1 : 2 * lam * |ev r| ≤ 2 * ((15 / 16 : ℝ) * (5 * Real.sqrt (Real.log (p : ℝ))) /
        ((p : ℝ) + 2)) * (10 * Real.sqrt (p : ℝ)) := by
      have hlam_le : lam ≤ (15 / 16 : ℝ) * (5 * Real.sqrt (Real.log (p : ℝ))) / ((p : ℝ) + 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi (by norm_num)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlam_le (by norm_num)) (hev_le r)
        (abs_nonneg _) (by positivity)
    have h2 : 2 * ((15 / 16 : ℝ) * (5 * Real.sqrt (Real.log (p : ℝ))) / ((p : ℝ) + 2)) *
        (10 * Real.sqrt (p : ℝ)) ≤ 100 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
      have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [le_div_iff₀ hsp]
      have hp2 : (p : ℝ) ≤ (p : ℝ) + 2 := by linarith
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
      have hmul : 2 * ((15 / 16 : ℝ) * (5 * Real.sqrt (Real.log (p : ℝ))) / ((p : ℝ) + 2)) *
          (10 * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) =
          (1500 / 16 : ℝ) * Real.sqrt (Real.log (p : ℝ)) * ((p : ℝ) / ((p : ℝ) + 2)) := by
        calc 2 * ((15 / 16 : ℝ) * (5 * Real.sqrt (Real.log (p : ℝ))) / ((p : ℝ) + 2)) *
              (10 * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ)
            = (1500 / 16 : ℝ) * Real.sqrt (Real.log (p : ℝ)) *
                (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) / ((p : ℝ) + 2) := by ring
          _ = (1500 / 16 : ℝ) * Real.sqrt (Real.log (p : ℝ)) * ((p : ℝ) / ((p : ℝ) + 2)) := by
              rw [hsq]; ring
      rw [hmul]
      have hrat : (p : ℝ) / ((p : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1500 : (1500 / 16 : ℝ) * Real.sqrt (Real.log (p : ℝ)) * ((p : ℝ) / ((p : ℝ) + 2)) ≤
          100 * Real.sqrt (Real.log (p : ℝ)) := by
        have h1' : (1500 / 16 : ℝ) * Real.sqrt (Real.log (p : ℝ)) * ((p : ℝ) / ((p : ℝ) + 2)) ≤
            (1500 / 16 : ℝ) * Real.sqrt (Real.log (p : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
        linarith [Real.sqrt_nonneg (Real.log (p : ℝ))]
      exact h1500
    have h3 : 100 * Real.sqrt (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) ≤ 1 / 32 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]; linarith
    exact h1.trans (h2.trans h3)
  -- Bound the diagonal Gaussian MGF `𝔼[exp(lam * ∑ ev_r g_r²)]`
  have ha_lt : ∀ r : Fin p, lam * ev r < 1 / 2 := fun r => by
    have := (abs_le.mp (h2lam_ev r)).2; linarith
  have hmgf := stdGauss_exp_diag_sq_lintegral (p := p) (a := fun r => lam * ev r) ha_lt
  have hprod_le : (∏ r : Fin p, (Real.sqrt (1 - 2 * (lam * ev r)))⁻¹) ≤
      Real.exp ((17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2)) := by
    have hlog_eq : (∏ r : Fin p, (Real.sqrt (1 - 2 * (lam * ev r)))⁻¹) =
        Real.exp (∑ r : Fin p, (-(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - lam * ev r)) := by
      have hterm : ∀ r : Fin p, (Real.sqrt (1 - 2 * (lam * ev r)))⁻¹ =
          Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r))) := by
        intro r
        have hpos : 0 < 1 - 2 * (lam * ev r) := by linarith [ha_lt r]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hpos), Real.rpow_def_of_pos hpos]
        congr 1; ring
      have hsum0 : ∑ r : Fin p, lam * ev r = 0 := by rw [← Finset.mul_sum, htr, mul_zero]
      rw [Finset.sum_sub_distrib, hsum0, sub_zero, Real.exp_sum]
      exact Finset.prod_congr rfl fun r _ => hterm r
    rw [hlog_eq]
    refine Real.exp_le_exp.mpr ?_
    have hterm_le : ∀ r : Fin p,
        -(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - lam * ev r ≤
          (17 / 16 : ℝ) * lam ^ 2 * (ev r) ^ 2 := by
      intro r
      have hxr := h2lam_ev r
      have hx1 : -1 < 2 * lam * ev r := by linarith [(abs_le.mp hxr).1]
      have hx2 : 2 * lam * ev r < 1 := by linarith [(abs_le.mp hxr).2]
      have hlog := neg_half_log_one_sub_le (x := 2 * lam * ev r) hx1 hx2
      have hstep : (2 * lam * ev r) ^ 2 / (4 * (1 - |2 * lam * ev r|)) ≤
          (17 / 16 : ℝ) * lam ^ 2 * (ev r) ^ 2 := by
        have hden : (31 / 32 : ℝ) ≤ 1 - |2 * lam * ev r| := by linarith
        have hden_pos : 0 < 4 * (1 - |2 * lam * ev r|) := by linarith
        rw [div_le_iff₀ hden_pos]
        have hsq_nn : 0 ≤ lam ^ 2 * (ev r) ^ 2 := by positivity
        nlinarith
      have hrew : -(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - lam * ev r =
          -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * ev r) - (2 * lam * ev r) / 2 := by
        rw [show 2 * (lam * ev r) = 2 * lam * ev r by ring]; ring
      linarith
    calc ∑ r : Fin p, (-(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - lam * ev r)
        ≤ ∑ r : Fin p, (17 / 16 : ℝ) * lam ^ 2 * (ev r) ^ 2 :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = (17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2) := by
          rw [← Finset.mul_sum, hfrob]
  -- Markov bound on `{g | (15/16) p t ≤ ∑ ev_r g_r²}`
  have hdiag_tail : stdGauss p {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤
      ∑ r : Fin p, ev r * (g r) ^ 2} ≤ ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2)) := by
    have hf_meas : Measurable (fun g : Fin p → ℝ =>
        ENNReal.ofReal (Real.exp (∑ r : Fin p, (lam * ev r) * (g r) ^ 2))) := by
      have hc : Continuous (fun g : Fin p → ℝ =>
          Real.exp (∑ r : Fin p, (lam * ev r) * (g r) ^ 2)) :=
        Real.continuous_exp.comp (continuous_finsetSum _ fun r _ =>
          continuous_const.mul ((continuous_apply r).pow 2))
      exact hc.measurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss p) hf_meas.aemeasurable
      (ENNReal.ofReal (Real.exp (lam * ((15 / 16 : ℝ) * (p : ℝ) * t))))
    have hsub : {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤ ∑ r : Fin p, ev r * (g r) ^ 2} ⊆
        {g : Fin p → ℝ | ENNReal.ofReal (Real.exp (lam * ((15 / 16 : ℝ) * (p : ℝ) * t))) ≤
          ENNReal.ofReal (Real.exp (∑ r : Fin p, (lam * ev r) * (g r) ^ 2))} := by
      intro g hg
      have hg' : (15 / 16 : ℝ) * (p : ℝ) * t ≤ ∑ r : Fin p, ev r * (g r) ^ 2 := hg
      have hrew : (∑ r : Fin p, (lam * ev r) * (g r) ^ 2) = lam * ∑ r : Fin p, ev r * (g r) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [Set.mem_ofPred_eq, hrew]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg' hlam_pos.le))
    have hmul : ENNReal.ofReal (Real.exp (lam * ((15 / 16 : ℝ) * (p : ℝ) * t))) *
        stdGauss p {g | (15 / 16 : ℝ) * (p : ℝ) * t ≤ ∑ r : Fin p, ev r * (g r) ^ 2} ≤
        ENNReal.ofReal (Real.exp ((17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2))) :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        ((hmgf ▸ hmarkov).trans (ENNReal.ofReal_le_ofReal hprod_le))
    have hexp_le : (17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2) -
        lam * ((15 / 16 : ℝ) * (p : ℝ) * t) ≤ -(3 / 8 : ℝ) * t ^ 2 := by
      have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by linarith
      have hsimp : (17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2) -
          lam * ((15 / 16 : ℝ) * (p : ℝ) * t) =
          -(15 / 16 : ℝ) ^ 2 * (15 / 32 : ℝ) * ((p : ℝ) / ((p : ℝ) + 2)) * t ^ 2 := by
        dsimp only [lam]; field_simp [ne_of_gt hp2_pos]; ring
      rw [hsimp]
      have hrat : (16 / 17 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by norm_num) hp2_pos]; linarith
      nlinarith [sq_nonneg t]
    calc stdGauss p {g | (15 / 16 : ℝ) * (p : ℝ) * t ≤ ∑ r : Fin p, ev r * (g r) ^ 2}
        = ENNReal.ofReal (Real.exp (-(lam * ((15 / 16 : ℝ) * (p : ℝ) * t)))) *
            (ENNReal.ofReal (Real.exp (lam * ((15 / 16 : ℝ) * (p : ℝ) * t))) *
              stdGauss p {g | (15 / 16 : ℝ) * (p : ℝ) * t ≤ ∑ r : Fin p, ev r * (g r) ^ 2}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(lam * ((15 / 16 : ℝ) * (p : ℝ) * t)))) *
            ENNReal.ofReal (Real.exp ((17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2))) :=
            mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp ((17 / 16 : ℝ) * lam ^ 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2) -
            lam * ((15 / 16 : ℝ) * (p : ℝ) * t))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)
  -- Rotate back from `Uᵀ g` to `g` and combine with `chiSq_lower_tail_15_16`
  have hH_quad_tail : stdGauss p {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g} ≤
      ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2)) := by
    have hU_mp := stdGauss_measurePreserving_orth hU1
    have hmeas_q : MeasurableSet
        {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g} := by
      have hc : Continuous (fun g : Fin p → ℝ => g ⬝ᵥ H.mulVec g) :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      exact hc.measurable measurableSet_Ici
    have hpre : (fun g : Fin p → ℝ => U.mulVec g) ⁻¹'
        {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g} =
        {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤ ∑ r : Fin p, ev r * (g r) ^ 2} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hq : U.mulVec g ⬝ᵥ H.mulVec (U.mulVec g) = ∑ r : Fin p, ev r * (g r) ^ 2 := by
        rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hq]
    rw [← hU_mp.map_eq, Measure.map_apply hU_mp.measurable hmeas_q, hpre]
    exact hdiag_tail
  have hmeas_d : MeasurableSet {d : Fin p → ℝ | t ≤ d ⬝ᵥ H.mulVec d} := by
    have hc : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ H.mulVec d) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact hc.measurable measurableSet_Ici
  unfold sphereMeasure
  rw [Measure.map_apply (unitNormalize_measurable p) hmeas_d]
  have hsub_u : unitNormalize ⁻¹' {d : Fin p → ℝ | t ≤ d ⬝ᵥ H.mulVec d} ⊆
      {g : Fin p → ℝ | (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g} ∪
      {g : Fin p → ℝ | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)} := by
    intro g hg
    by_cases hlow : euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)
    · exact Or.inr hlow
    · left
      push Not at hlow
      have hpos : 0 < euclidNormSq g := by linarith [show (0 : ℝ) < (15 / 16 : ℝ) * (p : ℝ) by positivity]
      have hgne : g ≠ 0 := mt euclidNormSq_eq_zero.mpr (ne_of_gt hpos)
      have hg' : t ≤ unitNormalize g ⬝ᵥ H.mulVec (unitNormalize g) := hg
      rw [unitNormalize_of_ne_zero hgne, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul] at hg'
      have hmul : (euclidNorm g)⁻¹ * ((euclidNorm g)⁻¹ * (g ⬝ᵥ H.mulVec g)) =
          (euclidNormSq g)⁻¹ * (g ⬝ᵥ H.mulVec g) := by
        rw [← mul_assoc, ← mul_inv, ← sq, euclidNorm_sq]
      rw [hmul] at hg'
      have hq_ge : t * euclidNormSq g ≤ g ⬝ᵥ H.mulVec g := by
        have h1 := mul_le_mul_of_nonneg_left hg' (le_of_lt hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul, mul_comm] at h1
      show (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g
      nlinarith
  calc stdGauss p (unitNormalize ⁻¹' {d | t ≤ d ⬝ᵥ H.mulVec d})
      ≤ stdGauss p ({g | (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g} ∪
          {g | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)}) := measure_mono hsub_u
    _ ≤ stdGauss p {g | (15 / 16 : ℝ) * (p : ℝ) * t ≤ g ⬝ᵥ H.mulVec g} +
          stdGauss p {g | euclidNormSq g ≤ (15 / 16 : ℝ) * (p : ℝ)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2)) +
          ENNReal.ofReal (Real.exp (-(p : ℝ) / 2048)) :=
        add_le_add hH_quad_tail (chiSq_lower_tail_15_16 p)
    _ = ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2) + Real.exp (-(p : ℝ) / 2048)) :=
        (ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)).symm

/-- **Equation (4.1):** Two-sided sharp spherical quadratic-form tail for `G ∈ GoodGaussObj p`. -/
theorem spherical_quadForm_sharp_tail {p : ℕ} (hp : 32 ≤ p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : GoodGaussObj p G)
    {t : ℝ} (ht_pos : 0 < t) (ht_hi : t ≤ 5 * Real.sqrt (Real.log (p : ℝ)))
    (hp_log : 3200 * Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ)) :
    sphereMeasure p {d : Fin p → ℝ | t ≤ |d ⬝ᵥ (normG G).mulVec d|} ≤
      ENNReal.ofReal (2 * (Real.exp (-(3 / 8 : ℝ) * t ^ 2) + Real.exp (-(p : ℝ) / 2048))) := by
  have hp0 : 0 < p := by omega
  obtain ⟨_, _, _, hop, hfrob⟩ := goodGaussObj_props (by omega) hG
  have h1 := spherical_quadForm_sharp_upper_tail hp (normG_isHermitian G) (normG_trace hp0 G)
    hfrob hop ht_pos ht_hi hp_log
  have hneg_herm : (-normG G).IsHermitian := (normG_isHermitian G).neg
  have hneg_tr : (-normG G).trace = 0 := by rw [Matrix.trace_neg, normG_trace hp0 G, neg_zero]
  have hneg_frob : frobNormSq (-normG G) = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
    rw [← hfrob, frobNormSq_eq_sum, frobNormSq_eq_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
  have hneg_op : opNorm (-normG G) ≤ 10 * Real.sqrt (p : ℝ) := by rwa [opNorm_neg hp0]
  have h2 := spherical_quadForm_sharp_upper_tail hp hneg_herm hneg_tr hneg_frob hneg_op
    ht_pos ht_hi hp_log
  have hsub : {d : Fin p → ℝ | t ≤ |d ⬝ᵥ (normG G).mulVec d|} ⊆
      {d | t ≤ d ⬝ᵥ (normG G).mulVec d} ∪ {d | t ≤ d ⬝ᵥ (-normG G).mulVec d} := by
    intro d hd
    have hd' : t ≤ |d ⬝ᵥ (normG G).mulVec d| := hd
    rcases le_abs.mp hd' with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Matrix.neg_mulVec, dotProduct_neg] using h)
  calc sphereMeasure p {d | t ≤ |d ⬝ᵥ (normG G).mulVec d|}
      ≤ sphereMeasure p ({d | t ≤ d ⬝ᵥ (normG G).mulVec d} ∪
          {d | t ≤ d ⬝ᵥ (-normG G).mulVec d}) := measure_mono hsub
    _ ≤ sphereMeasure p {d | t ≤ d ⬝ᵥ (normG G).mulVec d} +
          sphereMeasure p {d | t ≤ d ⬝ᵥ (-normG G).mulVec d} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2) + Real.exp (-(p : ℝ) / 2048)) +
          ENNReal.ofReal (Real.exp (-(3 / 8 : ℝ) * t ^ 2) + Real.exp (-(p : ℝ) / 2048)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * (Real.exp (-(3 / 8 : ℝ) * t ^ 2) + Real.exp (-(p : ℝ) / 2048))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/-! ## 3. Mills' ratio, Gaussian pair bound, and second-moment lower bound on `max_i Z_i` -/

/-- Standard normal upper tail `Φ^c(t) = Pr(Z ≥ t)` as a real number. -/
noncomputable def stdGaussTail (t : ℝ) : ℝ :=
  (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal

lemma stdGaussTail_nonneg (t : ℝ) : 0 ≤ stdGaussTail t := ENNReal.toReal_nonneg

lemma stdGaussTail_le_one (t : ℝ) : stdGaussTail t ≤ 1 := by
  unfold stdGaussTail
  calc (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal
      ≤ (gaussianReal 0 1 Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp [measure_univ]

/-- Mills' ratio lower bound: for `t > 0`, `t / (t² + 1) * φ(t) ≤ Φ^c(t)`. -/
lemma gaussianReal_tail_ge_mills {t : ℝ} (ht : 0 < t) :
    t / (t ^ 2 + 1) * stdGaussPDF1 t ≤ stdGaussTail t := by
  let F : ℝ → ℝ := fun x => -(x / (x ^ 2 + 1)) * stdGaussPDF1 x
  let F' : ℝ → ℝ := fun x => ((x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2) * stdGaussPDF1 x
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hden : x ^ 2 + 1 ≠ 0 := by positivity
    have hd_rat : HasDerivAt (fun u : ℝ => -(u / (u ^ 2 + 1)))
        (-((1 * (x ^ 2 + 1) - x * (2 * x)) / (x ^ 2 + 1) ^ 2)) x := by
      have hd1 : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
      exact ((hasDerivAt_id x).div hd1 hden).neg
    have hd_pdf : HasDerivAt stdGaussPDF1 (-x * stdGaussPDF1 x) x := by
      have harg : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x := by
        have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * x)) x := by
          have h0 := (hasDerivAt_pow 2 x).neg
          convert h0 using 1; ring
        have h2 := h1.div_const (2 : ℝ)
        convert h2 using 1; ring
      have hexp := harg.exp
      have hmul := hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      have hpdf_eq : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) =
          stdGaussPDF1 := rfl
      rw [hpdf_eq] at hmul
      convert hmul using 1
      unfold stdGaussPDF1; ring
    have hprod := hd_rat.mul hd_pdf
    convert hprod using 1
    dsimp only [F']
    field_simp [hden]; ring
  have hF'_le : ∀ x : ℝ, F' x ≤ stdGaussPDF1 x := by
    intro x
    dsimp only [F']
    have h1 : (x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (stdGaussPDF1_pos x).le).trans (by rw [one_mul])
  have hF'_cont : Continuous F' := by
    dsimp only [F']; unfold stdGaussPDF1
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity)
      (by fun_prop)
  have hpdf_cont : Continuous stdGaussPDF1 := by unfold stdGaussPDF1; fun_prop
  have hpdf_int : Integrable stdGaussPDF1 (volume : Measure ℝ) := by
    have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine (h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; unfold stdGaussPDF1; congr 2; ring
  have hbound : ∀ R : ℝ, t ≤ R → F R - F t ≤ stdGaussTail t := by
    intro R hR
    have hftc : ∫ x in t..R, F' x = F R - F t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hF'_cont.intervalIntegrable t R)
    have hmono : ∫ x in t..R, F' x ≤ ∫ x in t..R, stdGaussPDF1 x :=
      intervalIntegral.integral_mono_on hR (hF'_cont.intervalIntegrable t R)
        (hpdf_cont.intervalIntegrable t R) (fun x _ => hF'_le x)
    have hset : ∫ x in t..R, stdGaussPDF1 x ≤ stdGaussTail t := by
      rw [intervalIntegral.integral_of_le hR]
      have hsub_set : Set.Ioc t R ⊆ {x : ℝ | t ≤ x} := fun x hx => le_of_lt hx.1
      have hle_lint : (∫⁻ x in Set.Ioc t R, ENNReal.ofReal (stdGaussPDF1 x)) ≤
          gaussianReal 0 1 {x : ℝ | t ≤ x} := by
        rw [gaussianReal_zero_one_eq_withDensity,
          withDensity_apply _ (show MeasurableSet {x : ℝ | t ≤ x} from measurableSet_Ici)]
        exact lintegral_mono_set hsub_set
      have heq_int : ENNReal.ofReal (∫ x in Set.Ioc t R, stdGaussPDF1 x) =
          ∫⁻ x in Set.Ioc t R, ENNReal.ofReal (stdGaussPDF1 x) :=
        ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
          (Filter.Eventually.of_forall fun x => (stdGaussPDF1_pos x).le)
      have hnn : 0 ≤ ∫ x in Set.Ioc t R, stdGaussPDF1 x :=
        setIntegral_nonneg measurableSet_Ioc fun x _ => (stdGaussPDF1_pos x).le
      unfold stdGaussTail
      rw [← ENNReal.toReal_ofReal hnn, heq_int]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hle_lint
    linarith
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < R / (R ^ 2 + 1)),
      abs_of_pos (stdGaussPDF1_pos R)]
    have hpdf_le1 : stdGaussPDF1 R ≤ 1 := by
      unfold stdGaussPDF1
      have hexp_le : Real.exp (-R ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (2 * Real.pi)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]; linarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
      have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
      nlinarith [Real.exp_nonneg (-R ^ 2 / 2)]
    have hrat_le : R / (R ^ 2 + 1) ≤ R⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]
      nlinarith
    calc R / (R ^ 2 + 1) * stdGaussPDF1 R ≤ R / (R ^ 2 + 1) * 1 :=
          mul_le_mul_of_nonneg_left hpdf_le1 (by positivity)
      _ = R / (R ^ 2 + 1) := mul_one _
      _ ≤ R⁻¹ := hrat_le
  have hsub_tend : Tendsto (fun R => F R - F t) atTop (𝓝 (0 - F t)) :=
    hF_tend.sub tendsto_const_nhds
  have hle_lim : 0 - F t ≤ stdGaussTail t :=
    le_of_tendsto hsub_tend (by filter_upwards [Filter.eventually_ge_atTop t] with R hR; exact hbound R hR)
  dsimp only [F] at hle_lim
  linarith

/-- Tail shift bound: for `0 ≤ δ ≤ t`, `Φ^c(t - δ) ≤ Φ^c(t) + δ exp(t δ) φ(t)`. -/
lemma gaussianReal_tail_sub_le {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδt : δ ≤ t) :
    stdGaussTail (t - δ) ≤ stdGaussTail t + δ * Real.exp (t * δ) * stdGaussPDF1 t := by
  have hsplit : {x : ℝ | t - δ ≤ x} = {x : ℝ | t ≤ x} ∪ Set.Ico (t - δ) t := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hx
      by_cases ht : t ≤ x
      · exact Or.inl ht
      · exact Or.inr ⟨hx, not_le.mp ht⟩
    · rintro (h | ⟨h, _⟩)
      · linarith
      · exact h
  have hmeas_ico : MeasurableSet (Set.Ico (t - δ) t) := measurableSet_Ico
  have hico_le : gaussianReal 0 1 (Set.Ico (t - δ) t) ≤
      ENNReal.ofReal (δ * stdGaussPDF1 (t - δ)) := by
    rw [gaussianReal_zero_one_eq_withDensity, withDensity_apply _ hmeas_ico]
    have hpt : ∀ x ∈ Set.Ico (t - δ) t,
        ENNReal.ofReal (stdGaussPDF1 x) ≤ ENNReal.ofReal (stdGaussPDF1 (t - δ)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      unfold stdGaussPDF1
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx0 : 0 ≤ t - δ := by linarith
      nlinarith [hx.1]
    calc (∫⁻ x in Set.Ico (t - δ) t, ENNReal.ofReal (stdGaussPDF1 x))
        ≤ ∫⁻ _ in Set.Ico (t - δ) t, ENNReal.ofReal (stdGaussPDF1 (t - δ)) :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal (stdGaussPDF1 (t - δ)) * volume (Set.Ico (t - δ) t) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (stdGaussPDF1 (t - δ)) * ENNReal.ofReal δ := by
          rw [Real.volume_Ico, show t - (t - δ) = δ by ring]
      _ = ENNReal.ofReal (δ * stdGaussPDF1 (t - δ)) := by
          rw [← ENNReal.ofReal_mul (stdGaussPDF1_pos _).le, mul_comm]
  have hpdf_shift : stdGaussPDF1 (t - δ) ≤ Real.exp (t * δ) * stdGaussPDF1 t := by
    unfold stdGaussPDF1
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg δ]
  have hmeas_le : gaussianReal 0 1 {x : ℝ | t - δ ≤ x} ≤
      gaussianReal 0 1 {x : ℝ | t ≤ x} + ENNReal.ofReal (δ * Real.exp (t * δ) * stdGaussPDF1 t) := by
    rw [hsplit]
    refine (measure_union_le _ _).trans (add_le_add le_rfl (hico_le.trans (ENNReal.ofReal_le_ofReal ?_)))
    calc δ * stdGaussPDF1 (t - δ) ≤ δ * (Real.exp (t * δ) * stdGaussPDF1 t) :=
          mul_le_mul_of_nonneg_left hpdf_shift hδ0
      _ = δ * Real.exp (t * δ) * stdGaussPDF1 t := by ring
  unfold stdGaussTail
  have hrhs_nn : 0 ≤ δ * Real.exp (t * δ) * stdGaussPDF1 t :=
    mul_nonneg (mul_nonneg hδ0 (Real.exp_nonneg _)) (stdGaussPDF1_pos t).le
  calc (gaussianReal 0 1 {x : ℝ | t - δ ≤ x}).toReal
      ≤ (gaussianReal 0 1 {x : ℝ | t ≤ x} +
          ENNReal.ofReal (δ * Real.exp (t * δ) * stdGaussPDF1 t)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
          hmeas_le
    _ = (gaussianReal 0 1 {x : ℝ | t ≤ x}).toReal + δ * Real.exp (t * δ) * stdGaussPDF1 t := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hrhs_nn]

/-- Joint Gaussian pair bound for two unit vectors `u, v ∈ S^{p-1}` with `(u·v)² ≤ ρ < 1`. -/
lemma gaussMatMeasure_pair_atomScore_le {p : ℕ} (hp : 2 ≤ p)
    {u v : Fin p → ℝ} (hu : u ∈ unitSphere p) (hv : v ∈ unitSphere p)
    {ρ M t δ : ℝ} (hρ_ge : (u ⬝ᵥ v) ^ 2 ≤ ρ) (hρ_lt : ρ < 1)
    (_ht : 0 < t) (hM : 0 ≤ M) (hδ0 : 0 ≤ δ) (hρM : ρ * M ≤ δ) (hδt : δ ≤ t) :
    (gaussMatMeasure p {G : Fin p → Fin p → ℝ |
      t ≤ u ⬝ᵥ (Matrix.of G).mulVec u ∧ t ≤ v ⬝ᵥ (Matrix.of G).mulVec v}).toReal ≤
      Real.exp (-M ^ 2 / 2) +
        stdGaussTail t * (stdGaussTail t + δ * Real.exp (t * δ) * stdGaussPDF1 t) := by
  let r : ℝ := (u ⬝ᵥ v) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := lt_of_le_of_lt hρ_ge hρ_lt
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  let A₁ : Matrix (Fin p) (Fin p) ℝ := rankOneMat u
  let A₂ : Matrix (Fin p) (Fin p) ℝ := (Real.sqrt (1 - r ^ 2))⁻¹ • (rankOneMat v - r • rankOneMat u)
  have hf1 : frobNormSq A₁ = 1 := by
    unfold frobNormSq A₁
    rw [frobInner_rankOneMat]
    have hquad : u ⬝ᵥ (rankOneMat u).mulVec u = (euclidNormSq u) ^ 2 := by
      rw [euclidNormSq_eq_dotProduct]; simp only [dotProduct, Matrix.mulVec, rankOneMat,
        Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hquad, mem_unitSphere_iff.mp hu, one_pow]
  have hfv : frobNormSq (rankOneMat v) = 1 := by
    unfold frobNormSq
    rw [frobInner_rankOneMat]
    have hquad : v ⬝ᵥ (rankOneMat v).mulVec v = (euclidNormSq v) ^ 2 := by
      rw [euclidNormSq_eq_dotProduct]; simp only [dotProduct, Matrix.mulVec, rankOneMat,
        Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hquad, mem_unitSphere_iff.mp hv, one_pow]
  have hinner_uv : frobInner (rankOneMat u) (rankOneMat v) = r := by
    rw [frobInner_rankOneMat]
    have hq : v ⬝ᵥ (rankOneMat u).mulVec v = (u ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hq]
  have h12 : frobInner A₁ A₂ = 0 := by
    dsimp only [A₁, A₂]
    rw [frobInner_smul_right, frobInner_sub_right, frobInner_smul_right, hinner_uv]
    change (Real.sqrt (1 - r ^ 2))⁻¹ * (r - r * frobNormSq A₁) = 0
    rw [hf1]; ring
  have hf2 : frobNormSq A₂ = 1 := by
    unfold frobNormSq
    dsimp only [A₂]
    rw [frobInner_smul_left, frobInner_smul_right, frobInner_sub_left, frobInner_sub_right,
      frobInner_sub_right, frobInner_smul_left, frobInner_smul_left, frobInner_smul_right,
      frobInner_smul_right, frobInner_comm (rankOneMat v) (rankOneMat u), hinner_uv]
    change (Real.sqrt (1 - r ^ 2))⁻¹ * ((Real.sqrt (1 - r ^ 2))⁻¹ *
      (frobNormSq (rankOneMat v) - r * r - (r * r - r * (r * frobNormSq A₁)))) = 1
    rw [hfv, hf1, ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (le_of_lt h1r)]
    field_simp [ne_of_gt h1r]; ring
  have hpair := gaussMatMeasure_pair_frobInner_law hp hf1 hf2 h12
  have hdecomp : ∀ G : Fin p → Fin p → ℝ,
      v ⬝ᵥ (Matrix.of G).mulVec v =
        r * frobInner A₁ (Matrix.of G) + Real.sqrt (1 - r ^ 2) * frobInner A₂ (Matrix.of G) := by
    intro G
    have hA : rankOneMat v = r • A₁ + Real.sqrt (1 - r ^ 2) • A₂ := by
      dsimp only [A₁, A₂]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr h1r)), one_smul]
      abel
    rw [← frobInner_rankOneMat, frobInner_comm, hA, frobInner_add_left, frobInner_smul_left,
      frobInner_smul_left]
  have hu_eq : ∀ G : Fin p → Fin p → ℝ,
      u ⬝ᵥ (Matrix.of G).mulVec u = frobInner A₁ (Matrix.of G) := fun G => by
    rw [← frobInner_rankOneMat, frobInner_comm]
  let E : Set (ℝ × ℝ) := {xy | t ≤ xy.1 ∧ t ≤ r * xy.1 + Real.sqrt (1 - r ^ 2) * xy.2}
  let B₁ : Set (ℝ × ℝ) := {xy | M ≤ xy.1}
  let B₂ : Set (ℝ × ℝ) := {x : ℝ | t ≤ x} ×ˢ {y : ℝ | t - δ ≤ y}
  have hE_sub : E ⊆ B₁ ∪ B₂ := by
    rintro ⟨x, y⟩ ⟨hx, hxy⟩
    dsimp only at hx hxy
    by_cases hxM : M ≤ x
    · exact Or.inl hxM
    · right
      refine ⟨hx, ?_⟩
      have hxlt : x < M := not_le.mp hxM
      have hrx : r * x ≤ δ := by
        have h1 : r * x ≤ ρ * M := by nlinarith
        linarith
      have hsq_le1 : Real.sqrt (1 - r ^ 2) ≤ 1 := by
        have hsq : (Real.sqrt (1 - r ^ 2)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt h1r)]; nlinarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have hy_nn : 0 ≤ Real.sqrt (1 - r ^ 2) * y := by linarith
      have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right hy_nn (Real.sqrt_pos.mpr h1r)
      have hy_le : Real.sqrt (1 - r ^ 2) * y ≤ y := by nlinarith
      show t - δ ≤ y
      linarith
  have hpre : {G : Fin p → Fin p → ℝ |
      t ≤ u ⬝ᵥ (Matrix.of G).mulVec u ∧ t ≤ v ⬝ᵥ (Matrix.of G).mulVec v} =
      (fun G => (frobInner A₁ (Matrix.of G), frobInner A₂ (Matrix.of G))) ⁻¹' E := by
    ext G; simp [E, hu_eq, hdecomp]
  have hB1_meas : MeasurableSet B₁ := measurable_fst measurableSet_Ici
  have hB2_meas : MeasurableSet B₂ :=
    (show MeasurableSet {x : ℝ | t ≤ x} from measurableSet_Ici).prod
      (show MeasurableSet {y : ℝ | t - δ ≤ y} from measurableSet_Ici)
  have hμ_le : gaussMatMeasure p {G | t ≤ u ⬝ᵥ (Matrix.of G).mulVec u ∧
      t ≤ v ⬝ᵥ (Matrix.of G).mulVec v} ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (B₁ ∪ B₂) := by
    rw [hpre, ← hpair.map_eq, Measure.map_apply hpair.measurable (hB1_meas.union hB2_meas)]
    exact measure_mono (Set.preimage_mono hE_sub)
  have hB1_val : ((gaussianReal 0 1).prod (gaussianReal 0 1)) B₁ ≤
      ENNReal.ofReal (Real.exp (-M ^ 2 / 2)) := by
    have hrew : B₁ = {x : ℝ | M ≤ x} ×ˢ Set.univ := by ext ⟨x, y⟩; simp [B₁]
    rw [hrew, Measure.prod_prod, measure_univ, mul_one]
    exact gaussianReal_tail_le hM
  have hB2_val : ((gaussianReal 0 1).prod (gaussianReal 0 1)) B₂ =
      ENNReal.ofReal (stdGaussTail t * stdGaussTail (t - δ)) := by
    rw [Measure.prod_prod, ENNReal.ofReal_mul (stdGaussTail_nonneg t)]
    unfold stdGaussTail
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have htot := hμ_le.trans ((measure_union_le B₁ B₂).trans (add_le_add hB1_val hB2_val.le))
  have htot' : (gaussMatMeasure p {G | t ≤ u ⬝ᵥ (Matrix.of G).mulVec u ∧
      t ≤ v ⬝ᵥ (Matrix.of G).mulVec v}).toReal ≤
      Real.exp (-M ^ 2 / 2) + stdGaussTail t * stdGaussTail (t - δ) := by
    have hsum_nn : 0 ≤ Real.exp (-M ^ 2 / 2) + stdGaussTail t * stdGaussTail (t - δ) :=
      add_nonneg (Real.exp_nonneg _) (mul_nonneg (stdGaussTail_nonneg _) (stdGaussTail_nonneg _))
    have hrhs_eq : ENNReal.ofReal (Real.exp (-M ^ 2 / 2)) +
        ENNReal.ofReal (stdGaussTail t * stdGaussTail (t - δ)) =
        ENNReal.ofReal (Real.exp (-M ^ 2 / 2) + stdGaussTail t * stdGaussTail (t - δ)) :=
      (ENNReal.ofReal_add (Real.exp_nonneg _)
        (mul_nonneg (stdGaussTail_nonneg _) (stdGaussTail_nonneg _))).symm
    rw [hrhs_eq] at htot
    calc (gaussMatMeasure p _).toReal
        ≤ (ENNReal.ofReal (Real.exp (-M ^ 2 / 2) + stdGaussTail t * stdGaussTail (t - δ))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      _ = Real.exp (-M ^ 2 / 2) + stdGaussTail t * stdGaussTail (t - δ) :=
          ENNReal.toReal_ofReal hsum_nn
  exact htot'.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gaussianReal_tail_sub_le hδ0 hδt) (stdGaussTail_nonneg t)))

/-- Second-moment lower bound on `max_i d_iᵀ G d_i` for fixed unit atoms `D` with max squared
    off-diagonal overlap at most `ρ < 1`. -/
theorem gaussMatMeasure_max_score_lower_bound {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    {D : Fin k → Fin p → ℝ} (hD : ∀ i, D i ∈ unitSphere p)
    {ρ M t δ : ℝ} (hρ_ov : ∀ i j : Fin k, i ≠ j → (D i ⬝ᵥ D j) ^ 2 ≤ ρ) (hρ_lt : ρ < 1)
    (ht : 0 < t) (hM : 0 ≤ M) (hδ0 : 0 ≤ δ) (hρM : ρ * M ≤ δ) (hδt : δ ≤ t) :
    gaussMatMeasure p {G : Fin p → Fin p → ℝ | ∀ i : Fin k, atomScore D (Matrix.of G) i < t} ≤
      ENNReal.ofReal (1 / ((k : ℝ) * stdGaussTail t) +
        Real.exp (-M ^ 2 / 2) / (stdGaussTail t) ^ 2 +
        δ * Real.exp (t * δ) * (t ^ 2 + 1) / t) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set q₀ := stdGaussTail t
  have hq₀_pos : 0 < q₀ := by
    have hm := gaussianReal_tail_ge_mills ht
    have hpos : 0 < t / (t ^ 2 + 1) * stdGaussPDF1 t :=
      mul_pos (div_pos ht (by positivity)) (stdGaussPDF1_pos t)
    linarith
  -- Indicator count `N(G) = ∑_i 1_{s_i ≥ t}`
  let E_i : Fin k → Set (Fin p → Fin p → ℝ) := fun i => {G | t ≤ atomScore D (Matrix.of G) i}
  have hE_meas : ∀ i : Fin k, MeasurableSet (E_i i) := fun i => by
    have hc : Continuous (fun G : Fin p → Fin p → ℝ => atomScore D (Matrix.of G) i) := by
      unfold atomScore
      exact continuous_const.dotProduct (continuous_id.matrixOf.matrix_mulVec continuous_const)
    exact hc.measurable measurableSet_Ici
  let N : (Fin p → Fin p → ℝ) → ℝ := fun G => ∑ i : Fin k, (E_i i).indicator (fun _ => (1 : ℝ)) G
  have hN_meas : Measurable N :=
    Finset.measurable_sum _ fun i _ => measurable_const.indicator (hE_meas i)
  have hN_bd : ∀ G, |N G| ≤ (k : ℝ) := fun G => by
    dsimp only [N]
    have hnn : 0 ≤ ∑ i : Fin k, (E_i i).indicator (fun _ => (1 : ℝ)) G :=
      Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) G
    rw [abs_of_nonneg hnn]
    calc ∑ i : Fin k, (E_i i).indicator (fun _ => (1 : ℝ)) G
        ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            by_cases h : G ∈ E_i i <;> simp [h]
      _ = (k : ℝ) := by simp
  have hN_int : Integrable N (gaussMatMeasure p) :=
    (integrable_const (k : ℝ)).mono' hN_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => by rw [Real.norm_eq_abs]; exact hN_bd G)
  have hN2_int : Integrable (fun G => (N G) ^ 2) (gaussMatMeasure p) :=
    (integrable_const ((k : ℝ) ^ 2)).mono' (hN_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hN_bd G) 2)
  -- Single-index probability `Pr(E_i) = q₀`
  have hE_prob : ∀ i : Fin k, (gaussMatMeasure p (E_i i)).toReal = q₀ := by
    intro i
    have hf : frobNormSq (rankOneMat (D i)) = 1 := by
      unfold frobNormSq
      rw [frobInner_rankOneMat]
      have hq : D i ⬝ᵥ (rankOneMat (D i)).mulVec (D i) = (euclidNormSq (D i)) ^ 2 := by
        rw [euclidNormSq_eq_dotProduct]
        simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hq, mem_unitSphere_iff.mp (hD i), one_pow]
    have hlaw := gaussMatMeasure_frobInner_law (by omega : 1 ≤ p) hf
    have hpre : E_i i = (fun G => frobInner (rankOneMat (D i)) (Matrix.of G)) ⁻¹' {x | t ≤ x} := by
      ext G; simp [E_i, atomScore, ← frobInner_rankOneMat, frobInner_comm]
    rw [hpre, ← Measure.map_apply hlaw.measurable (show MeasurableSet {x : ℝ | t ≤ x} from measurableSet_Ici),
      hlaw.map_eq]
    rfl
  have hEN : (∫ G, N G ∂(gaussMatMeasure p)) = (k : ℝ) * q₀ := by
    dsimp only [N]
    rw [integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hE_meas i)]
    have h1 : ∀ i : Fin k,
        (∫ G, (E_i i).indicator (fun _ => (1 : ℝ)) G ∂(gaussMatMeasure p)) = q₀ := fun i => by
      change (∫ G, (E_i i).indicator (1 : (Fin p → Fin p → ℝ) → ℝ) G ∂(gaussMatMeasure p)) = q₀
      rw [integral_indicator_one (hE_meas i), Measure.real, hE_prob i]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEN2 : (∫ G, (N G) ^ 2 ∂(gaussMatMeasure p)) ≤
      (k : ℝ) * q₀ + (k : ℝ) ^ 2 *
        (Real.exp (-M ^ 2 / 2) + q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t)) := by
    have hprod_ind : ∀ (i j : Fin k) (G : Fin p → Fin p → ℝ),
        (E_i i).indicator (fun _ => (1 : ℝ)) G * (E_i j).indicator (fun _ => (1 : ℝ)) G =
          (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G := fun i j G => by
      by_cases hi : G ∈ E_i i <;> by_cases hj : G ∈ E_i j <;> simp [hi, hj]
    have hexp : ∀ G, (N G) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G := by
      intro G
      dsimp only [N]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hprod_ind i j G
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_const (1 : ℝ)).indicator ((hE_meas i).inter (hE_meas j))]
    have hinner : ∀ i : Fin k,
        (∫ G, ∑ j : Fin k, (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G ∂(gaussMatMeasure p)) ≤
        q₀ + (k : ℝ) * (Real.exp (-M ^ 2 / 2) + q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t)) := by
      intro i
      rw [integral_finsetSum _ fun j _ =>
        (integrable_const (1 : ℝ)).indicator ((hE_meas i).inter (hE_meas j))]
      have hterm : ∀ j : Fin k,
          (∫ G, (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G ∂(gaussMatMeasure p)) ≤
          (if j = i then q₀ else 0) +
            (Real.exp (-M ^ 2 / 2) + q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t)) := by
        intro j
        have hind : (∫ G, (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G ∂(gaussMatMeasure p)) =
            (gaussMatMeasure p (E_i i ∩ E_i j)).toReal := by
          change (∫ G, (E_i i ∩ E_i j).indicator (1 : (Fin p → Fin p → ℝ) → ℝ) G ∂(gaussMatMeasure p)) = _
          rw [integral_indicator_one ((hE_meas i).inter (hE_meas j)), Measure.real]
        rw [hind]
        by_cases hji : j = i
        · subst hji
          rw [Set.inter_self, hE_prob j, ite_eq_left rfl]
          have hnn : 0 ≤ Real.exp (-M ^ 2 / 2) +
              q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t) := by
            have := stdGaussPDF1_pos t; positivity
          linarith
        · rw [ite_eq_right hji, zero_add]
          exact gaussMatMeasure_pair_atomScore_le hp (hD i) (hD j) (hρ_ov i j (Ne.symm hji))
            hρ_lt ht hM hδ0 hρM hδt
      calc ∑ j : Fin k, ∫ G, (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G ∂(gaussMatMeasure p)
          ≤ ∑ j : Fin k, ((if j = i then q₀ else 0) +
              (Real.exp (-M ^ 2 / 2) + q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t))) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = q₀ + (k : ℝ) * (Real.exp (-M ^ 2 / 2) +
              q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => q₀),
              ite_eq_left (Finset.mem_univ i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    calc ∑ i : Fin k, ∫ G, ∑ j : Fin k, (E_i i ∩ E_i j).indicator (fun _ => (1 : ℝ)) G ∂(gaussMatMeasure p)
        ≤ ∑ _i : Fin k, (q₀ + (k : ℝ) * (Real.exp (-M ^ 2 / 2) +
            q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t))) :=
          Finset.sum_le_sum fun i _ => hinner i
      _ = (k : ℝ) * q₀ + (k : ℝ) ^ 2 *
            (Real.exp (-M ^ 2 / 2) + q₀ * (q₀ + δ * Real.exp (t * δ) * stdGaussPDF1 t)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Variance `𝔼[(N - k q₀)²] = 𝔼[N²] - (k q₀)²`
  have hvar_int : Integrable (fun G => (N G - (k : ℝ) * q₀) ^ 2) (gaussMatMeasure p) := by
    have hrew : (fun G => (N G - (k : ℝ) * q₀) ^ 2) =
        fun G => (N G) ^ 2 - (2 * ((k : ℝ) * q₀)) * N G + ((k : ℝ) * q₀) ^ 2 := by
      funext G; ring
    rw [hrew]
    exact (hN2_int.sub (hN_int.const_mul _)).add (integrable_const _)
  have hvar : (∫ G, (N G - (k : ℝ) * q₀) ^ 2 ∂(gaussMatMeasure p)) ≤
      (k : ℝ) * q₀ + (k : ℝ) ^ 2 * Real.exp (-M ^ 2 / 2) +
        (k : ℝ) ^ 2 * q₀ * (δ * Real.exp (t * δ) * stdGaussPDF1 t) := by
    have hrew : (fun G => (N G - (k : ℝ) * q₀) ^ 2) =
        fun G => ((N G) ^ 2 - (2 * ((k : ℝ) * q₀)) * N G) + ((k : ℝ) * q₀) ^ 2 := by
      funext G; ring
    have h1 := integral_add (μ := gaussMatMeasure p)
      (hN2_int.sub (hN_int.const_mul (2 * ((k : ℝ) * q₀))))
      (integrable_const (((k : ℝ) * q₀) ^ 2))
    have h2 := integral_sub (μ := gaussMatMeasure p) hN2_int (hN_int.const_mul (2 * ((k : ℝ) * q₀)))
    have h3 := integral_const_mul (μ := gaussMatMeasure p) (2 * ((k : ℝ) * q₀)) N
    have h4 : (∫ _G : Fin p → Fin p → ℝ, ((k : ℝ) * q₀) ^ 2 ∂(gaussMatMeasure p)) =
        ((k : ℝ) * q₀) ^ 2 := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hrew]
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, h3, h4, hEN]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussMatMeasure p)
    (f := fun G => (N G - (k : ℝ) * q₀) ^ 2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hvar_int (((k : ℝ) * q₀) ^ 2)
  have hsub0 : {G : Fin p → Fin p → ℝ | ∀ i : Fin k, atomScore D (Matrix.of G) i < t} ⊆
      {G : Fin p → Fin p → ℝ | ((k : ℝ) * q₀) ^ 2 ≤ (N G - (k : ℝ) * q₀) ^ 2} := by
    intro G hG
    have hN0 : N G = 0 := by
      dsimp only [N]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : G ∉ E_i i := not_le.mpr (hG i)
      simp [hnot]
    rw [Set.mem_ofPred_eq, hN0, zero_sub, neg_sq]
  have hle_toReal : (gaussMatMeasure p {G | ∀ i, atomScore D (Matrix.of G) i < t}).toReal ≤
      1 / ((k : ℝ) * q₀) + Real.exp (-M ^ 2 / 2) / q₀ ^ 2 +
        δ * Real.exp (t * δ) * (t ^ 2 + 1) / t := by
    have hkq_pos : 0 < ((k : ℝ) * q₀) ^ 2 := by positivity
    have h1 : ((k : ℝ) * q₀) ^ 2 *
        (gaussMatMeasure p {G | ∀ i, atomScore D (Matrix.of G) i < t}).toReal ≤
        (k : ℝ) * q₀ + (k : ℝ) ^ 2 * Real.exp (-M ^ 2 / 2) +
          (k : ℝ) ^ 2 * q₀ * (δ * Real.exp (t * δ) * stdGaussPDF1 t) :=
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub0))
        (le_of_lt hkq_pos)).trans (hmarkov.trans hvar)
    have h2 := (le_div_iff₀' hkq_pos).mpr h1
    have hmills : stdGaussPDF1 t / q₀ ≤ (t ^ 2 + 1) / t := by
      have hm := gaussianReal_tail_ge_mills ht
      rw [div_le_div_iff₀ hq₀_pos ht]
      have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ t ^ 2 + 1)
      have hsimp : (t ^ 2 + 1) * (t / (t ^ 2 + 1) * stdGaussPDF1 t) = stdGaussPDF1 t * t := by
        field_simp [show t ^ 2 + 1 ≠ 0 by positivity]
      linarith
    have hdiv : ((k : ℝ) * q₀ + (k : ℝ) ^ 2 * Real.exp (-M ^ 2 / 2) +
        (k : ℝ) ^ 2 * q₀ * (δ * Real.exp (t * δ) * stdGaussPDF1 t)) / ((k : ℝ) * q₀) ^ 2 =
        1 / ((k : ℝ) * q₀) + Real.exp (-M ^ 2 / 2) / q₀ ^ 2 +
          δ * Real.exp (t * δ) * (stdGaussPDF1 t / q₀) := by
      field_simp [ne_of_gt hkR, ne_of_gt hq₀_pos]
    rw [hdiv] at h2
    have hlast : δ * Real.exp (t * δ) * (stdGaussPDF1 t / q₀) ≤
        δ * Real.exp (t * δ) * ((t ^ 2 + 1) / t) :=
      mul_le_mul_of_nonneg_left hmills (by positivity)
    linarith [show δ * Real.exp (t * δ) * ((t ^ 2 + 1) / t) =
      δ * Real.exp (t * δ) * (t ^ 2 + 1) / t by ring]
  calc gaussMatMeasure p {G | ∀ i, atomScore D (Matrix.of G) i < t}
      = ENNReal.ofReal (gaussMatMeasure p {G | ∀ i, atomScore D (Matrix.of G) i < t}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal hle_toReal

/-- Union bound for `max_i |d_iᵀ G d_i|` under `jointGaussMeasure p k`:
    for `p ≥ 1`, `t ≥ 0`, `Pr(∃ i, |s_i| ≥ t) ≤ 2 k exp(-t²/2)`. -/
lemma jointGaussMeasure_max_abs_score_tail {p k : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    jointGaussMeasure p k {x | ∃ i : Fin k, t ≤ |atomScore x.1 (Matrix.of x.2) i|} ≤
      ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-t ^ 2 / 2)) := by
  have hp0 : 0 < p := by omega
  let S : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | ∃ i : Fin k, t ≤ |atomScore x.1 (Matrix.of x.2) i|}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ i : Fin k, {x | t ≤ |atomScore x.1 (Matrix.of x.2) i|} := by
      ext x; simp [S]
    rw [heq]
    refine MeasurableSet.iUnion fun i => ?_
    have hc : Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) =>
        |atomScore x.1 (Matrix.of x.2) i|) := by
      unfold atomScore
      have hDi : Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) => x.1 i) :=
        (continuous_apply i).comp continuous_fst
      have hG : Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) => Matrix.of x.2) :=
        continuous_snd.matrixOf
      exact (hDi.dotProduct (hG.matrix_mulVec hDi)).abs
    exact hc.measurable measurableSet_Ici
  have hslice : ∀ D : Fin k → Fin p → ℝ, (∀ i, D i ∈ unitSphere p) →
      gaussMatMeasure p {G | ∃ i : Fin k, t ≤ |atomScore D (Matrix.of G) i|} ≤
        ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-t ^ 2 / 2)) := by
    intro D hD
    have hunion : {G : Fin p → Fin p → ℝ | ∃ i : Fin k, t ≤ |atomScore D (Matrix.of G) i|} =
        ⋃ i ∈ (Finset.univ : Finset (Fin k)), {G | t ≤ |atomScore D (Matrix.of G) i|} := by
      ext G; simp
    rw [hunion]
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ i : Fin k,
        gaussMatMeasure p {G | t ≤ |atomScore D (Matrix.of G) i|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := fun i => by
      have hf : frobNormSq (rankOneMat (D i)) = 1 := by
        unfold frobNormSq; rw [frobInner_rankOneMat]
        have hq : D i ⬝ᵥ (rankOneMat (D i)).mulVec (D i) = (euclidNormSq (D i)) ^ 2 := by
          rw [euclidNormSq_eq_dotProduct]
          simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hq, mem_unitSphere_iff.mp (hD i), one_pow]
      have hlaw := gaussMatMeasure_frobInner_law hp hf
      have hpre : {G : Fin p → Fin p → ℝ | t ≤ |atomScore D (Matrix.of G) i|} =
          (fun G => frobInner (rankOneMat (D i)) (Matrix.of G)) ⁻¹' {x | t ≤ |x|} := by
        ext G; simp [atomScore, ← frobInner_rankOneMat, frobInner_comm]
      have hmeas : MeasurableSet {x : ℝ | t ≤ |x|} := continuous_abs.measurable measurableSet_Ici
      rw [hpre, ← Measure.map_apply hlaw.measurable hmeas, hlaw.map_eq]
      exact gaussianReal_abs_tail_le ht
    calc ∑ i : Fin k, gaussMatMeasure p {G | t ≤ |atomScore D (Matrix.of G) i|}
        ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = (k : ENNReal) * ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-t ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
          congr 1; ring
  unfold jointGaussMeasure
  rw [Measure.prod_apply hS_meas]
  calc ∫⁻ D, gaussMatMeasure p (Prod.mk D ⁻¹' S) ∂(atomsMeasure p k)
      ≤ ∫⁻ _D, ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-t ^ 2 / 2)) ∂(atomsMeasure p k) := by
        refine lintegral_mono_ae ?_
        filter_upwards [atomsMeasure_ae_mem_unitSphere hp0] with D hD
        exact hslice D hD
    _ = ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-t ^ 2 / 2)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Pairwise overlap event `𝒟₀ = {∀ i ≠ j, (d_i · d_j)² ≤ 10 log p / p}` fails with probability
    at most `k² √5 / p⁴`. -/
lemma atomsMeasure_pairwise_overlap_tail {p k : ℕ} (hp : 2 ≤ p) :
    atomsMeasure p k {D : Fin k → Fin p → ℝ |
        ∃ i j : Fin k, i ≠ j ∧ 10 * Real.log (p : ℝ) / (p : ℝ) < (D i ⬝ᵥ D j) ^ 2} ≤
      ENNReal.ofReal ((k : ℝ) ^ 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
  have hp0 : 0 < p := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hsub : {D : Fin k → Fin p → ℝ |
        ∃ i j : Fin k, i ≠ j ∧ 10 * Real.log (p : ℝ) / (p : ℝ) < (D i ⬝ᵥ D j) ^ 2} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin k)),
        ⋃ j ∈ (Finset.univ.erase i : Finset (Fin k)),
          {D : Fin k → Fin p → ℝ | 10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D i ⬝ᵥ D j) ^ 2} := by
    rintro D ⟨i, j, hij, hlt⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_erase, exists_true_left,
      Set.mem_ofPred_eq, and_true]
    exact ⟨i, j, Ne.symm hij, hlt.le⟩
  have hpair : ∀ i j : Fin k, j ≠ i →
      atomsMeasure p k {D : Fin k → Fin p → ℝ |
        10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D i ⬝ᵥ D j) ^ 2} ≤
      ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) := by
    intro i j hji
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin p → ℝ) j
      have hmp : MeasurePreserving e (atomsMeasure p (m + 1))
          ((sphereMeasure p).prod (Measure.pi fun _ : Fin m => sphereMeasure p)) := by
        unfold atomsMeasure
        exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => sphereMeasure p) j
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
      let S : Set ((Fin p → ℝ) × (Fin m → Fin p → ℝ)) :=
        {xy | 10 * Real.log (p : ℝ) / (p : ℝ) ≤ (xy.2 i' ⬝ᵥ xy.1) ^ 2}
      have hS_meas : MeasurableSet S := by
        have hc : Continuous (fun xy : (Fin p → ℝ) × (Fin m → Fin p → ℝ) =>
            (xy.2 i' ⬝ᵥ xy.1) ^ 2) :=
          (((continuous_apply i').comp continuous_snd).dotProduct continuous_fst).pow 2
        exact hc.measurable measurableSet_Ici
      have hpre : e ⁻¹' S =
          {D : Fin (m + 1) → Fin p → ℝ | 10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D i ⬝ᵥ D j) ^ 2} := by
        ext D
        change 10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D (j.succAbove i') ⬝ᵥ D j) ^ 2 ↔
          10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D i ⬝ᵥ D j) ^ 2
        rw [hi']
      rw [← hpre, ← Measure.map_apply hmp.measurable hS_meas, hmp.map_eq,
        Measure.prod_apply_symm hS_meas]
      have hae_sph : ∀ᵐ y : Fin m → Fin p → ℝ ∂(Measure.pi fun _ : Fin m => sphereMeasure p),
          y i' ∈ unitSphere p := by
        have h1 := atomsMeasure_ae_mem_unitSphere (p := p) (k := m) hp0
        exact h1.mono fun y hy => hy i'
      calc ∫⁻ y, sphereMeasure p {x | (x, y) ∈ S} ∂(Measure.pi fun _ : Fin m => sphereMeasure p)
          ≤ ∫⁻ _y, ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4)
              ∂(Measure.pi fun _ : Fin m => sphereMeasure p) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_sph] with y hy
            have htail := spherical_coord_sq_tail (q := p) hp0 hy (t := 10 * Real.log (p : ℝ))
              (by have := Real.log_pos (by linarith : (1 : ℝ) < p); positivity)
            have hset_eq : {x : Fin p → ℝ | (x, y) ∈ S} =
                {x : Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (y i' ⬝ᵥ x) ^ 2} := by
              ext x; simp only [Set.mem_ofPred_eq, S]
              exact div_le_iff₀' (by linarith : (0 : ℝ) < p)
            rw [hset_eq]
            refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
            have hexp : Real.exp (-2 * (10 * Real.log (p : ℝ)) / 5) = ((p : ℝ) ^ 4)⁻¹ := by
              rw [show -2 * (10 * Real.log (p : ℝ)) / 5 = -((4 : ℕ) * Real.log (p : ℝ)) by
                push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
            rw [hexp, div_eq_mul_inv]
        _ = ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) := by
            rw [lintegral_const, measure_univ, mul_one]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ i : Fin k, atomsMeasure p k
          (⋃ j ∈ (Finset.univ.erase i),
            {D | 10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D i ⬝ᵥ D j) ^ 2})
      ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          atomsMeasure p k {D | 10 * Real.log (p : ℝ) / (p : ℝ) ≤ (D i ⬝ᵥ D j) ^ 2} :=
        Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin k, ∑ _j ∈ Finset.univ.erase _i, ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          hpair i j (Finset.mem_erase.mp hj).1
    _ ≤ ∑ _i : Fin k, (k : ENNReal) * ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_left ?_ _
        have hle : (Finset.univ.erase i).card ≤ k :=
          (Finset.card_erase_le).trans (by simp)
        exact_mod_cast hle
    _ = ((k : ENNReal) * (k : ENNReal)) * ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ = ENNReal.ofReal ((k : ℝ) ^ 2 * Real.sqrt 5 / (p : ℝ) ^ 4) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma sMax_lower_terms234 {p k : ℕ} {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hp20 : 20 ≤ p) (hpk : p < k) (hk_hi : (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ))
    (h2 : (1000 / (α ^ 2 * ε)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2)
    (h3 : (2400 / (α * ε)) * Real.log (p : ℝ) ^ 2 ≤ Real.sqrt (p : ℝ))
    (h5 : (12 / ε) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2)
    (h6 : 80 * Real.log (p : ℝ) ^ 2 ≤ Real.sqrt (p : ℝ))
    (hq₀_lb : α * (k : ℝ) ^ (-(α ^ 2)) / (15 * Real.log (p : ℝ)) ≤
      stdGaussTail (α * Real.sqrt (2 * Real.log (k : ℝ))))
    (ht_pos : 0 < α * Real.sqrt (2 * Real.log (k : ℝ)))
    (ht_le : α * Real.sqrt (2 * Real.log (k : ℝ)) ≤ 2 * Real.sqrt (Real.log (p : ℝ)))
    (ht_ge_α : α ≤ α * Real.sqrt (2 * Real.log (k : ℝ)))
    (ht2_le : (α * Real.sqrt (2 * Real.log (k : ℝ))) ^ 2 + 1 ≤ 5 * Real.log (p : ℝ))
    (hδ0 : 0 ≤ (10 * Real.log (p : ℝ) / (p : ℝ)) * (4 * Real.sqrt (Real.log (p : ℝ))))
    (hδ_le : (10 * Real.log (p : ℝ) / (p : ℝ)) * (4 * Real.sqrt (Real.log (p : ℝ))) ≤
      40 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) :
    let t : ℝ := α * Real.sqrt (2 * Real.log (k : ℝ))
    let M : ℝ := 4 * Real.sqrt (Real.log (p : ℝ))
    let ρ : ℝ := 10 * Real.log (p : ℝ) / (p : ℝ)
    let δ : ℝ := ρ * M
    Real.exp (-M ^ 2 / 2) / (stdGaussTail t) ^ 2 ≤ ε / 4 ∧
    δ * Real.exp (t * δ) * (t ^ 2 + 1) / t ≤ ε / 4 ∧
    (k : ℝ) ^ 2 * Real.sqrt 5 / (p : ℝ) ^ 4 ≤ ε / 4 := by
  intro t M ρ δ
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp20
  have hpkR : (p : ℝ) < (k : ℝ) := by exact_mod_cast hpk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogp_gt2 : (2 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [Real.exp_pos 1]
  have hlog_le_sqrtp : Real.log (p : ℝ) ≤ Real.sqrt (p : ℝ) := by
    nlinarith [sq_nonneg (Real.log (p : ℝ)), h6]
  set q₀ := stdGaussTail t
  have hq₀_pos : 0 < q₀ :=
    lt_of_lt_of_le (div_pos (mul_pos hα0 (Real.rpow_pos_of_pos hkpos _)) (by positivity)) hq₀_lb
  have hterm2 : Real.exp (-M ^ 2 / 2) / q₀ ^ 2 ≤ ε / 4 := by
    have hMexp : Real.exp (-M ^ 2 / 2) = ((p : ℝ) ^ 8)⁻¹ := by
      have hM2 : -M ^ 2 / 2 = -((8 : ℕ) * Real.log (p : ℝ)) := by
        dsimp only [M]; rw [mul_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
      rw [hM2, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
    have hk_le_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hlog_p : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith
    have hk_pow_le : (k : ℝ) ^ (2 * α ^ 2) ≤ (p : ℝ) ^ 4 := by
      calc (k : ℝ) ^ (2 * α ^ 2) ≤ ((p : ℝ) ^ 2) ^ (2 * α ^ 2) :=
            Real.rpow_le_rpow hkpos.le hk_le_p2 (by positivity)
        _ = (p : ℝ) ^ (4 * α ^ 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        _ ≤ (p : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
        _ = (p : ℝ) ^ 4 := by exact_mod_cast Real.rpow_natCast (p : ℝ) 4
    have hq2_lo : α ^ 2 / (225 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 4) ≤ q₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hkpos.le _)) (by positivity)) hq₀_lb 2
      have hk2 : ((k : ℝ) ^ (-(α ^ 2))) ^ 2 = ((k : ℝ) ^ (2 * α ^ 2))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
          show -(α ^ 2) * (2 : ℕ) = -(2 * α ^ 2) by push_cast; ring, Real.rpow_neg hkpos.le]
      have hrew : (α * (k : ℝ) ^ (-(α ^ 2)) / (15 * Real.log (p : ℝ))) ^ 2 =
          α ^ 2 / (225 * Real.log (p : ℝ) ^ 2 * (k : ℝ) ^ (2 * α ^ 2)) := by
        rw [div_pow, mul_pow, hk2, mul_pow]
        have hpos_k : (k : ℝ) ^ (2 * α ^ 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hkpos _)
        field_simp [hpos_k]; ring
      rw [hrew] at hsq
      refine le_trans ?_ hsq
      exact div_le_div_of_nonneg_left (sq_nonneg α)
        (mul_pos (by positivity) (Real.rpow_pos_of_pos hkpos _))
        (mul_le_mul_of_nonneg_left hk_pow_le (by positivity))
    rw [hMexp, div_le_div_iff₀ (pow_pos hq₀_pos 2) (by norm_num)]
    have h2' : 1000 * Real.log (p : ℝ) ^ 2 ≤ α ^ 2 * ε * (p : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ α ^ 2 * ε by positivity)
      have hsimp : α ^ 2 * ε * (1000 / (α ^ 2 * ε) * Real.log (p : ℝ) ^ 2) =
          1000 * Real.log (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hα0, ne_of_gt hε]
      linarith only [hmul, hsimp]
    have h4_le : ((p : ℝ) ^ 8)⁻¹ * 4 ≤ ε * (α ^ 2 / (225 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 4)) := by
      rw [inv_mul_eq_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hp2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
      have hstep : 4 * (225 * Real.log (p : ℝ) ^ 2) ≤ ε * α ^ 2 * (p : ℝ) ^ 2 := by
        have hcomm : α ^ 2 * ε * (p : ℝ) ^ 2 = ε * α ^ 2 * (p : ℝ) ^ 2 := by ring
        have hsq_nn : 0 ≤ Real.log (p : ℝ) ^ 2 := sq_nonneg _
        linarith only [h2', hcomm, hsq_nn]
      have hp4_nn : 0 ≤ (p : ℝ) ^ 4 := by positivity
      calc 4 * (225 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 4)
          = (4 * (225 * Real.log (p : ℝ) ^ 2)) * (p : ℝ) ^ 4 := by ring
        _ ≤ (ε * α ^ 2 * (p : ℝ) ^ 2) * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hstep hp4_nn
        _ ≤ (ε * α ^ 2 * (p : ℝ) ^ 2) * ((p : ℝ) ^ 4 * (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp4_nn hp2_ge1) (by positivity)
        _ = ε * α ^ 2 * (p : ℝ) ^ 8 := by ring
    exact h4_le.trans (mul_le_mul_of_nonneg_left hq2_lo hε.le)
  have hterm3 : δ * Real.exp (t * δ) * (t ^ 2 + 1) / t ≤ ε / 4 := by
    have htδ_le1 : t * δ ≤ 1 := by
      have h1' : t * δ ≤ (2 * Real.sqrt (Real.log (p : ℝ))) * (40 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) :=
        mul_le_mul ht_le hδ_le hδ0 (by positivity)
      have hsq : Real.sqrt (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
        have h1'' : (Real.sqrt (Real.log (p : ℝ))) ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hlogp_gt2])]; nlinarith only [hlogp_gt2]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith only [hlogp_gt2]) h1''
      have h2' : (2 * Real.sqrt (Real.log (p : ℝ))) * (40 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) ≤
          80 * Real.log (p : ℝ) ^ 3 / (p : ℝ) := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (by linarith only [hpR])
        have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 80 * Real.log (p : ℝ) ^ 2 by positivity)
        linarith only [hmul,
          show 2 * Real.sqrt (Real.log (p : ℝ)) * (40 * Real.log (p : ℝ) ^ 2) =
            Real.sqrt (Real.log (p : ℝ)) * (80 * Real.log (p : ℝ) ^ 2) by ring,
          show Real.log (p : ℝ) * (80 * Real.log (p : ℝ) ^ 2) = 80 * Real.log (p : ℝ) ^ 3 by ring]
      have h3' : 80 * Real.log (p : ℝ) ^ 3 / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith only [hpR])]
        have hsp2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt (by linarith only [hpR])
        have hmul := mul_le_mul h6 hlog_le_sqrtp (by linarith only [hlogp_gt2]) (Real.sqrt_nonneg _)
        linarith only [hmul, hsp2,
          show 80 * Real.log (p : ℝ) ^ 2 * Real.log (p : ℝ) = 80 * Real.log (p : ℝ) ^ 3 by ring]
      linarith only [h1', h2', h3']
    have hexp_le3 : Real.exp (t * δ) ≤ 3 :=
      (Real.exp_le_exp.mpr htδ_le1).trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    have hnum_le : δ * Real.exp (t * δ) * (t ^ 2 + 1) ≤
        (40 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) * 3 * (5 * Real.log (p : ℝ)) :=
      mul_le_mul (mul_le_mul hδ_le hexp_le3 (Real.exp_nonneg _) (by positivity))
        ht2_le (by positivity) (by positivity)
    rw [div_le_div_iff₀ ht_pos (by norm_num)]
    have h3' : 2400 * Real.log (p : ℝ) ^ 2 ≤ α * ε * Real.sqrt (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ α * ε by positivity)
      have hsimp : α * ε * (2400 / (α * ε) * Real.log (p : ℝ) ^ 2) = 2400 * Real.log (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hα0, ne_of_gt hε]
      linarith only [hmul, hsimp]
    have hsp2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
      Real.mul_self_sqrt (by linarith only [hpR])
    have h600 : 2400 * Real.log (p : ℝ) ^ 3 ≤ α * ε * (p : ℝ) := by
      have hmul := mul_le_mul h3' hlog_le_sqrtp (by linarith only [hlogp_gt2]) (by positivity)
      linarith only [hmul,
        show 2400 * Real.log (p : ℝ) ^ 2 * Real.log (p : ℝ) = 2400 * Real.log (p : ℝ) ^ 3 by ring,
        show α * ε * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = α * ε * (p : ℝ) by rw [mul_assoc, hsp2]]
    have h4_le : ((40 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) * 3 * (5 * Real.log (p : ℝ))) * 4 ≤
        ε * α := by
      have hrew : (40 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) * 3 * (5 * Real.log (p : ℝ)) * 4 =
          2400 * Real.log (p : ℝ) ^ 3 / (p : ℝ) := by ring
      rw [hrew, div_le_iff₀ (by linarith only [hpR])]
      linarith only [h600, show ε * α * (p : ℝ) = α * ε * (p : ℝ) by ring]
    have hεt : ε * α ≤ ε * t := mul_le_mul_of_nonneg_left ht_ge_α hε.le
    linarith only [hnum_le, h4_le, hεt]
  have hterm4 : (k : ℝ) ^ 2 * Real.sqrt 5 / (p : ℝ) ^ 4 ≤ ε / 4 := by
    have hsqrt5 : Real.sqrt 5 ≤ 3 := by
      have hsq : (Real.sqrt 5) ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hk2 : (k : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * Real.log (p : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ hkpos.le hk_hi 2; rwa [mul_pow] at hsq
    have h5' : 12 * Real.log (p : ℝ) ^ 2 ≤ ε * (p : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h5 hε.le
      have hsimp : ε * (12 / ε * Real.log (p : ℝ) ^ 2) = 12 * Real.log (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hε]
      linarith only [hmul, hsimp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hstep : (k : ℝ) ^ 2 * Real.sqrt 5 * 4 ≤ 12 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      have h1' := mul_le_mul hk2 hsqrt5 (Real.sqrt_nonneg _) (by positivity)
      linarith only [h1',
        show (p : ℝ) ^ 2 * Real.log (p : ℝ) ^ 2 * 3 * 4 = 12 * Real.log (p : ℝ) ^ 2 * (p : ℝ) ^ 2 by ring]
    calc (k : ℝ) ^ 2 * Real.sqrt 5 * 4 ≤ (12 * Real.log (p : ℝ) ^ 2) * (p : ℝ) ^ 2 := hstep
      _ ≤ (ε * (p : ℝ) ^ 2) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h5' (by positivity)
      _ = ε * (p : ℝ) ^ 4 := by ring
  exact ⟨hterm2, hterm3, hterm4⟩

private lemma sMax_lower_chebyshev_bounds {p k : ℕ} {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hp20 : 20 ≤ p) (hpk : p < k) (hk_hi : (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ))
    (h1 : (60 / (α * ε)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ ((1 - α ^ 2) / 2))
    (h2 : (1000 / (α ^ 2 * ε)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2)
    (h3 : (2400 / (α * ε)) * Real.log (p : ℝ) ^ 2 ≤ Real.sqrt (p : ℝ))
    (h4 : (1000 / α) * Real.log (p : ℝ) ^ 2 ≤ Real.sqrt (p : ℝ))
    (h5 : (12 / ε) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2)
    (h6 : 80 * Real.log (p : ℝ) ^ 2 ≤ Real.sqrt (p : ℝ)) :
    let t : ℝ := α * Real.sqrt (2 * Real.log (k : ℝ))
    let M : ℝ := 4 * Real.sqrt (Real.log (p : ℝ))
    let ρ : ℝ := 10 * Real.log (p : ℝ) / (p : ℝ)
    let δ : ℝ := ρ * M
    0 < t ∧ 0 ≤ M ∧ ρ < 1 ∧ 0 ≤ δ ∧ δ ≤ t ∧
    1 / ((k : ℝ) * stdGaussTail t) ≤ ε / 4 ∧
    Real.exp (-M ^ 2 / 2) / (stdGaussTail t) ^ 2 ≤ ε / 4 ∧
    δ * Real.exp (t * δ) * (t ^ 2 + 1) / t ≤ ε / 4 ∧
    (k : ℝ) ^ 2 * Real.sqrt 5 / (p : ℝ) ^ 4 ≤ ε / 4 := by
  intro t M ρ δ
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp20
  have hpkR : (p : ℝ) < (k : ℝ) := by exact_mod_cast hpk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogp_gt2 : (2 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [Real.exp_pos 1]
  have hlogk_ge : Real.log (p : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by linarith) hpkR.le
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have h1' : Real.log (k : ℝ) ≤ Real.log ((p : ℝ) * Real.log (p : ℝ)) :=
      Real.log_le_log (by linarith) hk_hi
    rw [Real.log_mul (by linarith) (by linarith)] at h1'
    have hll : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hsp_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
    have hsq' : (Real.sqrt (p : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq'
  have ht_pos : 0 < t := mul_pos hα0 (Real.sqrt_pos.mpr (by linarith))
  have ht_le : t ≤ 2 * Real.sqrt (Real.log (p : ℝ)) := by
    have hs : Real.sqrt (2 * Real.log (k : ℝ)) ≤ 2 * Real.sqrt (Real.log (p : ℝ)) := by
      have hsq : (Real.sqrt (2 * Real.log (k : ℝ))) ^ 2 ≤ (2 * Real.sqrt (Real.log (p : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by linarith)]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    nlinarith
  have ht_ge_α : α ≤ t := by
    have h1' : (1 : ℝ) ≤ Real.sqrt (2 * Real.log (k : ℝ)) := by
      have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (2 * Real.log (k : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
    nlinarith
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]
    rw [div_lt_one (by linarith)]
    nlinarith [sq_nonneg (Real.log (p : ℝ)), h6]
  have hδ0 : 0 ≤ δ := by dsimp only [δ, ρ, M]; positivity
  have hδ_le : δ ≤ 40 * Real.log (p : ℝ) ^ 2 / (p : ℝ) := by
    dsimp only [δ, ρ, M]
    have hsq : Real.sqrt (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
      have h1' : (Real.sqrt (Real.log (p : ℝ))) ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h1'
    have hnum : 10 * Real.log (p : ℝ) * (4 * Real.sqrt (Real.log (p : ℝ))) ≤
        40 * Real.log (p : ℝ) ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (by linarith)
  have hδ_le_t : δ ≤ t := by
    have h4' : 1000 * Real.log (p : ℝ) ^ 2 ≤ α * Real.sqrt (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h4 hα0.le
      have hsimp : α * (1000 / α * Real.log (p : ℝ) ^ 2) = 1000 * Real.log (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hα0]
      linarith
    have hsmall : 40 * Real.log (p : ℝ) ^ 2 / (p : ℝ) ≤ α := by
      rw [div_le_iff₀ (by linarith)]
      have h1' : 40 * Real.log (p : ℝ) ^ 2 ≤ 1000 * Real.log (p : ℝ) ^ 2 := by
        linarith [sq_nonneg (Real.log (p : ℝ))]
      have h2' : α * Real.sqrt (p : ℝ) ≤ α * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hsp_le_p hα0.le
      linarith
    linarith
  have ht2_le : t ^ 2 + 1 ≤ 5 * Real.log (p : ℝ) := by
    have hsq : t ^ 2 ≤ 4 * Real.log (p : ℝ) :=
      calc t ^ 2 ≤ (2 * Real.sqrt (Real.log (p : ℝ))) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
        _ = 4 * Real.log (p : ℝ) := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    linarith
  set q₀ := stdGaussTail t
  have hq₀_lb : α * (k : ℝ) ^ (-(α ^ 2)) / (15 * Real.log (p : ℝ)) ≤ q₀ := by
    have hm := gaussianReal_tail_ge_mills ht_pos
    have hexp : Real.exp (-t ^ 2 / 2) = (k : ℝ) ^ (-(α ^ 2)) := by
      have ht2 : -t ^ 2 / 2 = Real.log (k : ℝ) * (-(α ^ 2)) := by
        dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [ht2, Real.rpow_def_of_pos hkpos]
    have h2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
      have hsq : (Real.sqrt (2 * Real.pi)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith [Real.pi_le_four]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hpi_inv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) h2pi
    have hrat : α / (5 * Real.log (p : ℝ)) ≤ t / (t ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc α * (t ^ 2 + 1) ≤ α * (5 * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left ht2_le hα0.le
        _ ≤ t * (5 * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_right ht_ge_α (by positivity)
    have hcoeff : α / (15 * Real.log (p : ℝ)) ≤ t / (t ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h1' := mul_le_mul hrat hpi_inv (by norm_num) (by positivity)
      linarith [show α / (5 * Real.log (p : ℝ)) * (1 / 3) = α / (15 * Real.log (p : ℝ)) by ring]
    have hpdf : t / (t ^ 2 + 1) * stdGaussPDF1 t =
        (t / (t ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) * (k : ℝ) ^ (-(α ^ 2)) := by
      unfold stdGaussPDF1; rw [hexp]; ring
    have hkr_nn : 0 ≤ (k : ℝ) ^ (-(α ^ 2)) := Real.rpow_nonneg hkpos.le _
    have hmul := mul_le_mul_of_nonneg_right hcoeff hkr_nn
    rw [hpdf] at hm
    calc α * (k : ℝ) ^ (-(α ^ 2)) / (15 * Real.log (p : ℝ))
        = α / (15 * Real.log (p : ℝ)) * (k : ℝ) ^ (-(α ^ 2)) := by ring
      _ ≤ (t / (t ^ 2 + 1) * (Real.sqrt (2 * Real.pi))⁻¹) * (k : ℝ) ^ (-(α ^ 2)) := hmul
      _ ≤ q₀ := hm
  have hq₀_pos : 0 < q₀ :=
    lt_of_lt_of_le (div_pos (mul_pos hα0 (Real.rpow_pos_of_pos hkpos _)) (by positivity)) hq₀_lb
  let β : ℝ := (1 - α ^ 2) / 2
  have hterm1 : 1 / ((k : ℝ) * q₀) ≤ ε / 4 := by
    have hk_pow : (p : ℝ) ^ β ≤ (k : ℝ) * (k : ℝ) ^ (-(α ^ 2)) := by
      have hk1' : (k : ℝ) * (k : ℝ) ^ (-(α ^ 2)) = (k : ℝ) ^ (1 - α ^ 2) := by
        calc (k : ℝ) * (k : ℝ) ^ (-(α ^ 2))
            = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(α ^ 2)) := by rw [Real.rpow_one]
          _ = (k : ℝ) ^ ((1 : ℝ) + -(α ^ 2)) := (Real.rpow_add hkpos 1 (-(α ^ 2))).symm
          _ = (k : ℝ) ^ (1 - α ^ 2) := by rw [sub_eq_add_neg]
      rw [hk1']
      have h1α2_pos : 0 < 1 - α ^ 2 := by nlinarith
      calc (p : ℝ) ^ β ≤ (p : ℝ) ^ (1 - α ^ 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [β]; linarith)
        _ ≤ (k : ℝ) ^ (1 - α ^ 2) :=
            Real.rpow_le_rpow (by linarith) hpkR.le h1α2_pos.le
    have hkq_lo : α * (p : ℝ) ^ β / (15 * Real.log (p : ℝ)) ≤ (k : ℝ) * q₀ := by
      calc α * (p : ℝ) ^ β / (15 * Real.log (p : ℝ))
          ≤ α * ((k : ℝ) * (k : ℝ) ^ (-(α ^ 2))) / (15 * Real.log (p : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_pow hα0.le) (by positivity)
        _ = (k : ℝ) * (α * (k : ℝ) ^ (-(α ^ 2)) / (15 * Real.log (p : ℝ))) := by ring
        _ ≤ (k : ℝ) * q₀ := mul_le_mul_of_nonneg_left hq₀_lb hkpos.le
    rw [div_le_div_iff₀ (mul_pos hkpos hq₀_pos) (by norm_num)]
    have h1' : 60 * Real.log (p : ℝ) ^ 2 ≤ α * ε * (p : ℝ) ^ β := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ α * ε by positivity)
      have hsimp : α * ε * (60 / (α * ε) * Real.log (p : ℝ) ^ 2) = 60 * Real.log (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hα0, ne_of_gt hε]
      linarith only [hmul, hsimp]
    have hlog1 : Real.log (p : ℝ) ≤ Real.log (p : ℝ) ^ 2 := by nlinarith only [hlogp_gt2]
    have h60 : 60 * Real.log (p : ℝ) ≤ α * ε * (p : ℝ) ^ β := by linarith only [h1', hlog1]
    have h4_le : 4 ≤ ε * (α * (p : ℝ) ^ β / (15 * Real.log (p : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith only [h60, show ε * (α * (p : ℝ) ^ β) = α * ε * (p : ℝ) ^ β by ring]
    have hkq_ε : ε * (α * (p : ℝ) ^ β / (15 * Real.log (p : ℝ))) ≤ ε * ((k : ℝ) * q₀) :=
      mul_le_mul_of_nonneg_left hkq_lo hε.le
    linarith only [h4_le, hkq_ε]
  obtain ⟨hterm2, hterm3, hterm4⟩ :=
    sMax_lower_terms234 hα0 hα1 hε hp20 hpk hk_hi h2 h3 h5 h6 hq₀_lb ht_pos ht_le ht_ge_α ht2_le
      hδ0 hδ_le
  exact ⟨ht_pos, hM0, hρ_lt, hδ0, hδ_le_t, hterm1, hterm2, hterm3, hterm4⟩

/-- Uniform lower tail on `max_i d_iᵀ G d_i` for any fixed `α ∈ (0, 1)` and `p < k ≤ p log p`:
    `Pr(sMax D G < α √(2 log k)) → 0` uniformly over `p < k ≤ p log p`. -/
theorem jointGaussMeasure_sMax_lower_uniform {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ k : ℕ,
      p < k → (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) →
      jointGaussMeasure p k
        {x | sMax x.1 (Matrix.of x.2) < α * Real.sqrt (2 * Real.log (k : ℝ))} ≤
        ENNReal.ofReal ε := by
  intro ε hε
  -- Asymptotic exponent `β = (1 - α²) / 2 > 0`
  let β : ℝ := (1 - α ^ 2) / 2
  have hβ : 0 < β := by dsimp only [β]; nlinarith
  -- Choose `p₀` large enough that all error terms are each ≤ ε / 4
  have hlog_pow : ∀ (C a : ℝ), 0 ≤ C → 0 < a → ∀ᶠ p : ℕ in atTop,
      C * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ a := by
    intro C a hC ha
    have ht := isLittleO_log_rpow_atTop (show 0 < a / 2 by positivity)
    rw [Asymptotics.isLittleO_iff] at ht
    have h1 := tendsto_natCast_atTop_atTop.eventually
      (ht (show 0 < (max 1 C)⁻¹ by positivity))
    filter_upwards [h1, Filter.eventually_ge_atTop 4] with p hp h4
    have hpR : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hrp_nn : 0 ≤ (p : ℝ) ^ (a / 2) := Real.rpow_nonneg (by linarith) (a / 2)
    have hle : Real.log (p : ℝ) ≤ (max 1 C)⁻¹ * (p : ℝ) ^ (a / 2) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrp_nn] at hp
      exact hp
    have hsq := pow_le_pow_left₀ hlog_nn hle 2
    have hrpow : ((p : ℝ) ^ (a / 2)) ^ 2 = (p : ℝ) ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [mul_pow, hrpow] at hsq
    have hC_le : C ≤ max 1 C := le_max_right _ _
    have hmax1 : 1 ≤ max 1 C := le_max_left _ _
    have hinv2 : ((max 1 C)⁻¹) ^ 2 ≤ (max 1 C)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hmax1)
    have hmul : C * Real.log (p : ℝ) ^ 2 ≤ C * ((max 1 C)⁻¹ * (p : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right hinv2 (by positivity))) hC
    calc C * Real.log (p : ℝ) ^ 2 ≤ (C * (max 1 C)⁻¹) * (p : ℝ) ^ a := by linarith
      _ ≤ 1 * (p : ℝ) ^ a := mul_le_mul_of_nonneg_right
          (by rw [mul_inv_le_iff₀ (by positivity)]; linarith) (by positivity)
      _ = (p : ℝ) ^ a := one_mul _
  -- Collect finitely many eventual conditions in `p`
  have hev1 := hlog_pow (60 / (α * ε)) β (by positivity) hβ
  have hev2 := hlog_pow (1000 / (α ^ 2 * ε)) 2 (by positivity) (by norm_num)
  have hev3 := hlog_pow (2400 / (α * ε)) (1 / 2) (by positivity) (by norm_num)
  have hev4 := hlog_pow (1000 / α) (1 / 2) (by positivity) (by norm_num)
  have hev5 := hlog_pow (12 / ε) 2 (by positivity) (by norm_num)
  have hev_all : ∀ᶠ p : ℕ in atTop,
      20 ≤ p ∧
      (60 / (α * ε)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ β ∧
      (1000 / (α ^ 2 * ε)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 : ℝ) ∧
      (2400 / (α * ε)) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (1 / 2 : ℝ) ∧
      (1000 / α) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (1 / 2 : ℝ) ∧
      (12 / ε) * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 : ℝ) ∧
      80 * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 20, hev1, hev2, hev3, hev4, hev5,
      hlog_pow 80 (1 / 2) (by norm_num) (by norm_num)] with p h20 h1 h2 h3 h4 h5 h6
    exact ⟨h20, h1, h2, h3, h4, h5, h6⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨p₀, hp₀⟩ := hev_all
  refine ⟨p₀, fun p hp k hpk hk_hi => ?_⟩
  obtain ⟨hp20, h1, h2, h3, h4, h5, h6⟩ := hp₀ p hp
  have hp0 : 0 < p := by omega
  have hk1 : 1 ≤ k := by omega
  have hsqrtp_eq : (p : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (p : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hp2_eq : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (p : ℝ) 2
  rw [hsqrtp_eq] at h3 h4 h6
  rw [hp2_eq] at h2 h5
  let t : ℝ := α * Real.sqrt (2 * Real.log (k : ℝ))
  let M : ℝ := 4 * Real.sqrt (Real.log (p : ℝ))
  let ρ : ℝ := 10 * Real.log (p : ℝ) / (p : ℝ)
  let δ : ℝ := ρ * M
  obtain ⟨ht_pos, hM0, hρ_lt, hδ0, hδ_le_t, hterm1, hterm2, hterm3, hterm4⟩ :=
    sMax_lower_chebyshev_bounds hα0 hα1 hε hp20 hpk hk_hi h1 h2 h3 h4 h5 h6
  set q₀ := stdGaussTail t
  -- Combine slice bound on `𝒟₀` with `atomsMeasure_pairwise_overlap_tail`
  let Bad : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | sMax x.1 (Matrix.of x.2) < t}
  have hBad_eq : Bad = {x | ∀ i : Fin k, atomScore x.1 (Matrix.of x.2) i < t} := by
    ext x
    simp only [Bad, Set.mem_ofPred_eq]
    constructor
    · intro h i; exact lt_of_le_of_lt (atomScore_le_sMax x.1 (Matrix.of x.2) i) h
    · intro h
      obtain ⟨i₀, hi₀⟩ := sMax_exists_attained hk1 x.1 (Matrix.of x.2)
      rw [← hi₀]; exact h i₀
  have hBad_meas : MeasurableSet Bad := by
    rw [hBad_eq]
    have heq : {x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) |
        ∀ i : Fin k, atomScore x.1 (Matrix.of x.2) i < t} =
        ⋂ i : Fin k, {x | atomScore x.1 (Matrix.of x.2) i < t} := by ext x; simp
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    have hc : Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) =>
        atomScore x.1 (Matrix.of x.2) i) := by
      unfold atomScore
      have hDi : Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) => x.1 i) :=
        (continuous_apply i).comp continuous_fst
      exact hDi.dotProduct (continuous_snd.matrixOf.matrix_mulVec hDi)
    exact hc.measurable measurableSet_Iio
  let Dbad : Set (Fin k → Fin p → ℝ) :=
    {D | ∃ i j : Fin k, i ≠ j ∧ ρ < (D i ⬝ᵥ D j) ^ 2}
  have hDbad_meas : MeasurableSet Dbad := by
    have heq : Dbad = ⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {D | ρ < (D i ⬝ᵥ D j) ^ 2} := by
      ext D; simp [Dbad]
    rw [heq]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    have hc : Continuous (fun D : Fin k → Fin p → ℝ => (D i ⬝ᵥ D j) ^ 2) :=
      ((continuous_apply i).dotProduct (continuous_apply j)).pow 2
    exact hc.measurable measurableSet_Ioi
  unfold jointGaussMeasure
  rw [Measure.prod_apply hBad_meas]
  have hslice_le : ∀ᵐ D ∂(atomsMeasure p k),
      gaussMatMeasure p (Prod.mk D ⁻¹' Bad) ≤
        Dbad.indicator (fun _ => (1 : ENNReal)) D +
          ENNReal.ofReal (3 * ε / 4) := by
    filter_upwards [atomsMeasure_ae_mem_unitSphere hp0] with D hD
    by_cases hDb : D ∈ Dbad
    · rw [Set.indicator_of_mem hDb]
      calc gaussMatMeasure p (Prod.mk D ⁻¹' Bad) ≤ gaussMatMeasure p Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ 1 + ENNReal.ofReal (3 * ε / 4) := le_self_add
    · rw [Set.indicator_of_notMem hDb, zero_add]
      have hov : ∀ i j : Fin k, i ≠ j → (D i ⬝ᵥ D j) ^ 2 ≤ ρ := by
        intro i j hij
        by_contra hgt
        exact hDb ⟨i, j, hij, not_le.mp hgt⟩
      have hpre : Prod.mk D ⁻¹' Bad = {G | ∀ i : Fin k, atomScore D (Matrix.of G) i < t} := by
        rw [hBad_eq]; rfl
      rw [hpre]
      refine (gaussMatMeasure_max_score_lower_bound (by omega) hk1 hD hov hρ_lt ht_pos
        hM0 hδ0 le_rfl hδ_le_t).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
  calc ∫⁻ D, gaussMatMeasure p (Prod.mk D ⁻¹' Bad) ∂(atomsMeasure p k)
      ≤ ∫⁻ D, (Dbad.indicator (fun _ => (1 : ENNReal)) D + ENNReal.ofReal (3 * ε / 4))
          ∂(atomsMeasure p k) := lintegral_mono_ae hslice_le
    _ = atomsMeasure p k Dbad + ENNReal.ofReal (3 * ε / 4) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator hDbad_meas,
          lintegral_const, lintegral_const, Measure.restrict_apply_univ, one_mul, measure_univ,
          mul_one]
    _ ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * Real.sqrt 5 / (p : ℝ) ^ 4) + ENNReal.ofReal (3 * ε / 4) :=
        add_le_add (atomsMeasure_pairwise_overlap_tail (by omega)) le_rfl
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (3 * ε / 4) :=
        add_le_add (ENNReal.ofReal_le_ofReal hterm4) le_rfl
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Step 4.1 summary:** For each `ε > 0` and all sufficiently large `p`,
    uniformly over `p < k ≤ c₁ p log p`, with probability `≥ 1 - ε`,
    `GoodGaussObj p G`, `c_{i*} ∈ [0.9 √(log p), 4 √(log p)]`, and all standardized scores
    `c_i = d_iᵀ Ĝ d_i` are pairwise distinct. -/
theorem jointGaussMeasure_step41_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ k ∈ recoveryRange .gaussian p,
      jointGaussMeasure p k {x | ¬ (GoodGaussObj p (Matrix.of x.2) ∧
        0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax x.1 (normG (Matrix.of x.2)) ∧
        sMax x.1 (normG (Matrix.of x.2)) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
        ∀ i j : Fin k, i ≠ j →
          atomScore x.1 (normG (Matrix.of x.2)) i ≠ atomScore x.1 (normG (Matrix.of x.2)) j)} ≤
        ENNReal.ofReal ε := by
  intro ε hε
  have hα : (0 : ℝ) < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hα1 : Real.sqrt (3 / 4) < 1 := by
    have hsq : (Real.sqrt (3 / 4 : ℝ)) ^ 2 < (1 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  obtain ⟨p₁, hp₁⟩ := jointGaussMeasure_sMax_lower_uniform hα hα1 (ε / 3) (by positivity)
  have hlog_p : ∀ᶠ p : ℕ in atTop,
      20 ≤ p ∧
      2 / (p : ℝ) + 64 / ((p : ℝ) * ((p : ℝ) + 1)) + 2 * Real.exp (-2.3 * (p : ℝ)) ≤ ε / 3 ∧
      2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ ε / 3 ∧
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ 0.05 * Real.sqrt (Real.log (p : ℝ)) := by
    have h1 : ∀ᶠ p : ℕ in atTop, (300 / ε) ≤ (p : ℝ) :=
      Filter.eventually_atTop.mpr ⟨Nat.ceil (300 / ε) + 20, fun p hp => by
        have h1' : 300 / ε ≤ (Nat.ceil (300 / ε) : ℝ) := Nat.le_ceil _
        have h2' : (Nat.ceil (300 / ε) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ p)
        linarith⟩
    filter_upwards [Filter.eventually_ge_atTop 1000, h1] with p hp1000 hpε
    have hpR : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
    have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h300 : 300 ≤ ε * (p : ℝ) := by rwa [div_le_iff₀ hε, mul_comm] at hpε
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have hexp : 2 * Real.exp (-2.3 * (p : ℝ)) ≤ 2 / (p : ℝ) := by
        have h1' : (p : ℝ) ≤ Real.exp (2.3 * (p : ℝ)) := by
          have := Real.add_one_le_exp (2.3 * (p : ℝ)); linarith
        rw [show (-2.3 : ℝ) * (p : ℝ) = -(2.3 * (p : ℝ)) by ring, Real.exp_neg, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) h1') (by norm_num)
      have h64 : 64 / ((p : ℝ) * ((p : ℝ) + 1)) ≤ 64 / (p : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
      have h68 : 68 / (p : ℝ) ≤ ε / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hsum : 2 / (p : ℝ) + 64 / (p : ℝ) + 2 / (p : ℝ) = 68 / (p : ℝ) := by ring
      linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      have hsq : (Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))) ^ 2 ≤
          (0.05 * Real.sqrt (Real.log (p : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hlog_pos.le,
          div_le_iff₀ (by linarith)]
        nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hev : ∀ᶠ p : ℕ in atTop,
      p₁ ≤ p ∧ 20 ≤ p ∧
      2 / (p : ℝ) + 64 / ((p : ℝ) * ((p : ℝ) + 1)) + 2 * Real.exp (-2.3 * (p : ℝ)) ≤ ε / 3 ∧
      2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ ε / 3 ∧
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ 0.05 * Real.sqrt (Real.log (p : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop p₁, hlog_p] with p hp1 ⟨h20, h1, h2, h3⟩
    exact ⟨hp1, h20, h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨p₀, hp₀⟩ := hev
  refine ⟨p₀, fun p hp k ⟨hpk, hk_hi⟩ => ?_⟩
  obtain ⟨hp1, h20, hg_b, hup_b, htr_b⟩ := hp₀ p hp
  have hp0 : 0 < p := by omega
  have hk1 : 1 ≤ k := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
  have hpkR : (p : ℝ) < (k : ℝ) := by exact_mod_cast hpk
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlogk_ge : Real.log (p : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log (by linarith) hpkR.le
  have hk_hi' : (k : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    have hk_hi'' : (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) := by
      simpa [ObjectiveLaw.a] using hk_hi
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) hlogp_pos.le]
  let E1 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | ¬ GoodGaussObj p (Matrix.of x.2)}
  let E2 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | ∃ i : Fin k, Real.sqrt (6 * Real.log (p : ℝ)) ≤ |atomScore x.1 (Matrix.of x.2) i|}
  let E3 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | sMax x.1 (Matrix.of x.2) < Real.sqrt (3 / 4) * Real.sqrt (2 * Real.log (k : ℝ))}
  let E4 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | ¬ (∀ i, x.1 i ∈ unitSphere p)}
  let E5 : Set ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | ¬ (∀ i j : Fin k, i ≠ j →
      atomScore x.1 (Matrix.of x.2) i ≠ atomScore x.1 (Matrix.of x.2) j)}
  have hsub : {x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) |
      ¬ (GoodGaussObj p (Matrix.of x.2) ∧
        0.9 * Real.sqrt (Real.log (p : ℝ)) ≤ sMax x.1 (normG (Matrix.of x.2)) ∧
        sMax x.1 (normG (Matrix.of x.2)) ≤ 4 * Real.sqrt (Real.log (p : ℝ)) ∧
        ∀ i j : Fin k, i ≠ j →
          atomScore x.1 (normG (Matrix.of x.2)) i ≠ atomScore x.1 (normG (Matrix.of x.2)) j)} ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, E3, E4, E5, Set.mem_ofPred_eq, not_not, not_exists,
      not_le, not_lt] at hnot
    obtain ⟨⟨⟨⟨hG, hhi⟩, hlo⟩, hD⟩, hdist⟩ := hnot
    obtain ⟨hns, hσ_pos, hσ_inv, _, _⟩ := goodGaussObj_props h20 hG
    have hscore_rel : ∀ i : Fin k,
        atomScore x.1 (normG (Matrix.of x.2)) i =
          (sigmaG (Matrix.of x.2))⁻¹ *
            (atomScore x.1 (Matrix.of x.2) i - (Matrix.of x.2).trace / (p : ℝ)) := by
      intro i
      have h1 := frobInner_eq_sigmaG_normG hp0 (G := Matrix.of x.2) (B := rankOneMat (x.1 i))
        hns (rankOneMat_isHermitian _) (by rw [rankOneMat_trace, mem_unitSphere_iff.mp (hD i)])
      rw [frobInner_rankOneMat, frobInner_rankOneMat] at h1
      have h1' : atomScore x.1 (Matrix.of x.2) i - (Matrix.of x.2).trace / (p : ℝ) =
          sigmaG (Matrix.of x.2) * atomScore x.1 (normG (Matrix.of x.2)) i := by
        unfold atomScore; linarith
      rw [h1', inv_mul_cancel_left₀ (ne_of_gt hσ_pos)]
    have hsMax_rel : sMax x.1 (normG (Matrix.of x.2)) =
        (sigmaG (Matrix.of x.2))⁻¹ *
          (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) := by
      obtain ⟨i₀, hi₀⟩ := sMax_exists_attained hk1 x.1 (Matrix.of x.2)
      obtain ⟨j₀, hj₀⟩ := sMax_exists_attained hk1 x.1 (normG (Matrix.of x.2))
      have hle1 : (sigmaG (Matrix.of x.2))⁻¹ *
          (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ≤
          sMax x.1 (normG (Matrix.of x.2)) := by
        rw [← hi₀, ← hscore_rel i₀]
        exact atomScore_le_sMax x.1 (normG (Matrix.of x.2)) i₀
      have hle2 : sMax x.1 (normG (Matrix.of x.2)) ≤
          (sigmaG (Matrix.of x.2))⁻¹ *
            (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) := by
        rw [← hj₀, hscore_rel j₀]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (atomScore_le_sMax x.1 (Matrix.of x.2) j₀) _)
          (inv_nonneg.mpr hσ_pos.le)
      exact le_antisymm hle2 hle1
    apply hx
    refine ⟨hG, ?_, ?_, ?_⟩
    · -- Lower bound `0.9 √(log p) ≤ sMax D Ĝ`
      rw [hsMax_rel]
      have htr_le : (Matrix.of x.2).trace / (p : ℝ) ≤ 0.05 * Real.sqrt (Real.log (p : ℝ)) :=
        (le_abs_self _).trans (hG.1.trans htr_b)
      have hlo_p : Real.sqrt (3 / 2) * Real.sqrt (Real.log (p : ℝ)) ≤ sMax x.1 (Matrix.of x.2) := by
        have h1' : Real.sqrt (3 / 2) * Real.sqrt (Real.log (p : ℝ)) ≤
            Real.sqrt (3 / 4) * Real.sqrt (2 * Real.log (k : ℝ)) := by
          have hsq : (Real.sqrt (3 / 2 : ℝ) * Real.sqrt (Real.log (p : ℝ))) ^ 2 ≤
              (Real.sqrt (3 / 4 : ℝ) * Real.sqrt (2 * Real.log (k : ℝ))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlogp_pos.le,
              Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
            linarith
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        linarith
      have hσ_le : sigmaG (Matrix.of x.2) ≤ Real.sqrt (3 / 2) := by
        have hsq : sigmaG (Matrix.of x.2) ^ 2 ≤ (Real.sqrt (3 / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; exact hG.2.2.1
        exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
      have hinv_ge : (Real.sqrt (3 / 2))⁻¹ ≤ (sigmaG (Matrix.of x.2))⁻¹ :=
        inv_anti₀ hσ_pos hσ_le
      have hnum : (Real.sqrt (3 / 2) - 0.05) * Real.sqrt (Real.log (p : ℝ)) ≤
          sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ) := by linarith
      have hsqrt32 : (1.2 : ℝ) ≤ Real.sqrt (3 / 2) := by
        have hsq : (1.2 : ℝ) ^ 2 ≤ (Real.sqrt (3 / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
      have hcoeff : (0.9 : ℝ) ≤ (Real.sqrt (3 / 2))⁻¹ * (Real.sqrt (3 / 2) - 0.05) := by
        rw [mul_sub, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
        have hinv12 : (Real.sqrt (3 / 2))⁻¹ ≤ (1.2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt32
        nlinarith
      calc (0.9 : ℝ) * Real.sqrt (Real.log (p : ℝ))
          ≤ ((Real.sqrt (3 / 2))⁻¹ * (Real.sqrt (3 / 2) - 0.05)) * Real.sqrt (Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
        _ = (Real.sqrt (3 / 2))⁻¹ * ((Real.sqrt (3 / 2) - 0.05) * Real.sqrt (Real.log (p : ℝ))) := by
            ring
        _ ≤ (sigmaG (Matrix.of x.2))⁻¹ *
              (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) :=
            mul_le_mul hinv_ge hnum (by nlinarith [Real.sqrt_nonneg (Real.log (p : ℝ))])
              (inv_nonneg.mpr hσ_pos.le)
    · -- Upper bound `sMax D Ĝ ≤ 4 √(log p)`
      rw [hsMax_rel]
      have hsMax_hi : sMax x.1 (Matrix.of x.2) ≤ Real.sqrt (6 * Real.log (p : ℝ)) := by
        obtain ⟨i₀, hi₀⟩ := sMax_exists_attained hk1 x.1 (Matrix.of x.2)
        rw [← hi₀]; exact (le_abs_self _).trans (hhi i₀).le
      have htr_ge : -(0.05 * Real.sqrt (Real.log (p : ℝ))) ≤ (Matrix.of x.2).trace / (p : ℝ) := by
        have := (abs_le.mp (hG.1.trans htr_b)).1; linarith
      have hsqrt6 : Real.sqrt (6 * Real.log (p : ℝ)) = Real.sqrt 6 * Real.sqrt (Real.log (p : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
      have hnum_le : sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ) ≤
          (Real.sqrt 6 + 0.05) * Real.sqrt (Real.log (p : ℝ)) := by linarith
      have hsqrt2_le : Real.sqrt 2 ≤ 1.42 := by
        have hsq : (Real.sqrt 2) ^ 2 ≤ (1.42 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have hsqrt6_le : Real.sqrt 6 ≤ 2.45 := by
        have hsq : (Real.sqrt 6) ^ 2 ≤ (2.45 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      have hle_pos : (sigmaG (Matrix.of x.2))⁻¹ *
          (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ≤
          Real.sqrt 2 * ((Real.sqrt 6 + 0.05) * Real.sqrt (Real.log (p : ℝ))) := by
        have h1' : (sigmaG (Matrix.of x.2))⁻¹ *
            (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ≤
            (sigmaG (Matrix.of x.2))⁻¹ * ((Real.sqrt 6 + 0.05) * Real.sqrt (Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hσ_pos.le)
        exact h1'.trans (mul_le_mul_of_nonneg_right hσ_inv (by positivity))
      have hcoef : Real.sqrt 2 * (Real.sqrt 6 + 0.05) ≤ 4 := by
        have hmul : Real.sqrt 2 * (Real.sqrt 6 + 0.05) ≤ 1.42 * (2.45 + 0.05) :=
          mul_le_mul hsqrt2_le (by linarith) (by linarith [Real.sqrt_nonneg 6]) (by norm_num)
        linarith
      have hfinal : Real.sqrt 2 * ((Real.sqrt 6 + 0.05) * Real.sqrt (Real.log (p : ℝ))) ≤
          4 * Real.sqrt (Real.log (p : ℝ)) := by
        calc Real.sqrt 2 * ((Real.sqrt 6 + 0.05) * Real.sqrt (Real.log (p : ℝ)))
            = (Real.sqrt 2 * (Real.sqrt 6 + 0.05)) * Real.sqrt (Real.log (p : ℝ)) := by ring
          _ ≤ 4 * Real.sqrt (Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
      linarith
    · -- Pairwise distinct standardized scores
      intro i j hij heq
      rw [hscore_rel i, hscore_rel j] at heq
      have h1' := mul_left_cancel₀ (inv_ne_zero (ne_of_gt hσ_pos)) heq
      exact hdist i j hij (sub_left_inj.mp h1')
  have hE1 : jointGaussMeasure p k E1 ≤ ENNReal.ofReal (ε / 3) := by
    have hrew : E1 = Set.univ ×ˢ {G : Fin p → Fin p → ℝ | ¬ GoodGaussObj p (Matrix.of G)} := by
      ext ⟨D, G⟩; simp [E1]
    rw [hrew, jointGaussMeasure, Measure.prod_prod, measure_univ, one_mul]
    exact (gaussMatMeasure_not_goodGaussObj_le h20).trans (ENNReal.ofReal_le_ofReal hg_b)
  have hE2 : jointGaussMeasure p k E2 ≤ ENNReal.ofReal (ε / 3) := by
    refine (jointGaussMeasure_max_abs_score_tail (by omega) (Real.sqrt_nonneg _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-(Real.sqrt (6 * Real.log (p : ℝ))) ^ 2 / 2) = ((p : ℝ) ^ 3)⁻¹ := by
      rw [Real.sq_sqrt (by positivity),
        show -(6 * Real.log (p : ℝ)) / 2 = -((3 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hexp]
    have hle : 2 * (k : ℝ) * ((p : ℝ) ^ 3)⁻¹ ≤ 2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
      have h1' : 2 * (k : ℝ) * ((p : ℝ) ^ 3)⁻¹ ≤ 2 * ((p : ℝ) * Real.log (p : ℝ)) * ((p : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_hi' (by norm_num)) (by positivity)
      have h2' : 2 * ((p : ℝ) * Real.log (p : ℝ)) * ((p : ℝ) ^ 3)⁻¹ =
          2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
        have hpne : (p : ℝ) ≠ 0 := by linarith
        field_simp [hpne]
      linarith
    exact hle.trans hup_b
  have hE3 : jointGaussMeasure p k E3 ≤ ENNReal.ofReal (ε / 3) := hp₁ p hp1 k hpk hk_hi'
  have hE4 : jointGaussMeasure p k E4 = 0 := by
    have hrew : E4 = {D : Fin k → Fin p → ℝ | ¬ ∀ i, D i ∈ unitSphere p} ×ˢ Set.univ := by
      ext ⟨D, G⟩; simp [E4]
    rw [hrew, jointGaussMeasure, Measure.prod_prod, measure_univ, mul_one]
    exact ae_iff.mp (atomsMeasure_ae_mem_unitSphere hp0)
  have hE5 : jointGaussMeasure p k E5 = 0 :=
    ae_iff.mp (distinct_scores_ae_gaussian (p := p) (k := k) (by omega))
  calc jointGaussMeasure p k _
      ≤ jointGaussMeasure p k (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) := measure_mono hsub
    _ ≤ jointGaussMeasure p k E1 + jointGaussMeasure p k E2 + jointGaussMeasure p k E3 +
          jointGaussMeasure p k E4 + jointGaussMeasure p k E5 :=
        (measure_union_le _ _).trans (add_le_add_left
          ((measure_union_le _ _).trans (add_le_add_left
            ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _)) _)
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + 0 + 0 := by
        rw [hE4, hE5]; exact add_le_add (add_le_add (add_le_add (add_le_add hE1 hE2) hE3) le_rfl) le_rfl
    _ = ENNReal.ofReal ε := by
        rw [add_zero, add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## 4. C11 (`dual_gaussian_gap_ratio`) -/

private lemma dual_gaussian_gap_ratio_eventually_params {η δ : ℝ} (hη : 0 < η) (hδ_pos : 0 < δ) :
    ∀ᶠ p : ℕ in atTop,
      20 ≤ p ∧
      2 / (p : ℝ) ≤ η / 4 ∧
      4 / (δ ^ 2 * (p : ℝ) * ((p : ℝ) + 1)) ≤ η / 4 ∧
      4 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ δ / 2 ∧
      1 / ((p : ℝ) + 2) ≤ δ / 2 ∧
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ δ * Real.sqrt (2 * Real.log (p : ℝ)) := by
  let B : ℝ := max (max (16 / η) (16 / (δ ^ 2 * η))) (max (16 / δ) (4 / δ ^ 2))
  let P2 : ℕ := Nat.ceil B + 20
  filter_upwards [Filter.eventually_ge_atTop P2] with p hp
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast (by omega : 20 ≤ p)
  have hP : B ≤ (p : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ p)
    linarith
  have hp_η : 16 / η ≤ (p : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hp_δη : 16 / (δ ^ 2 * η) ≤ (p : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hp_δ : 16 / δ ≤ (p : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP
  have hp_δ2 : 4 / δ ^ 2 ≤ (p : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP
  have hlog_p : Real.log (p : ℝ) ≤ (p : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 16 ≤ η * (p : ℝ) := by rwa [div_le_iff₀ hη, mul_comm] at hp_η
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 16 ≤ δ ^ 2 * η * (p : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at hp_δη
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 16 ≤ δ * (p : ℝ) := by rwa [div_le_iff₀ hδ_pos, mul_comm] at hp_δ
    nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 16 ≤ δ * (p : ℝ) := by rwa [div_le_iff₀ hδ_pos, mul_comm] at hp_δ
    linarith
  · have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hsq : (Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ))) ^ 2 ≤
        (δ * Real.sqrt (2 * Real.log (p : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
        div_le_iff₀ (by linarith)]
      have : 4 ≤ δ ^ 2 * (p : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at hp_δ2
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma dual_gaussian_gap_ratio_det {p k : ℕ} {ε δ : ℝ}
    (h20 : 20 ≤ p) (hpk : p < k) (hδ_pos : 0 < δ) (hδ_le8 : δ ≤ 1 / 8) (hδ_leε : δ ≤ ε / 16)
    (hlg_b : 4 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ δ / 2)
    (h1p_b : 1 / ((p : ℝ) + 2) ≤ δ / 2)
    (hsq_b : Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ δ * Real.sqrt (2 * Real.log (p : ℝ)))
    {D : Fin k → Fin p → ℝ} {G : Fin p → Fin p → ℝ}
    (htr : |(Matrix.of G).trace / (p : ℝ)| < Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)))
    (hfrob : |frobNormSq (symPart (Matrix.of G)) - (p : ℝ) * ((p : ℝ) + 1) / 2| <
      δ * ((p : ℝ) * ((p : ℝ) + 1) / 2))
    (hhi : ∀ i : Fin k, |atomScore D (Matrix.of G) i| <
      (1 + δ) * Real.sqrt (2 * Real.log (k : ℝ)))
    (hlo : (1 - δ) * Real.sqrt (2 * Real.log (k : ℝ)) ≤ sMax D (Matrix.of G)) :
    |(sMax D (Matrix.of G) - (Matrix.of G).trace / (p : ℝ)) ^ 2 /
      (sphereScoreVar (Matrix.of G) * (2 * Real.log (k : ℝ))) - 1| < ε := by
  have hp0 : 0 < p := by omega
  have hk1 : 1 ≤ k := by omega
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
  have hpkR : (p : ℝ) < (k : ℝ) := by exact_mod_cast hpk
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlogk_ge : Real.log (p : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log (by linarith) hpkR.le
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  let m : ℝ := (p : ℝ) * ((p : ℝ) + 1) / 2
  have hvar_eq : sphereScoreVar (Matrix.of G) = sigmaG (Matrix.of G) ^ 2 :=
    sphereScoreVar_eq_sigmaG_sq (by omega) (Matrix.of G)
  have htr_sq : (Matrix.of G).trace ^ 2 / (p : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have h1 : ((Matrix.of G).trace / (p : ℝ)) ^ 2 ≤ 2 * Real.log (p : ℝ) / (p : ℝ) := by
      rw [← sq_abs]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htr.le 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ p)
    have hpne : (p : ℝ) ≠ 0 := by linarith
    have hl : (p : ℝ) * ((Matrix.of G).trace / (p : ℝ)) ^ 2 =
        (Matrix.of G).trace ^ 2 / (p : ℝ) := by field_simp [hpne]
    have hr : (p : ℝ) * (2 * Real.log (p : ℝ) / (p : ℝ)) = 2 * Real.log (p : ℝ) := by
      field_simp [hpne]
    linarith
  have hsig_eq : sigmaG (Matrix.of G) ^ 2 =
      2 / ((p : ℝ) * ((p : ℝ) + 2)) *
        (frobNormSq (symPart (Matrix.of G)) - (Matrix.of G).trace ^ 2 / (p : ℝ)) := by
    unfold sigmaG
    rw [Real.sq_sqrt (by have := frobNormSq_nonneg (traceFreePart (Matrix.of G)); positivity),
      frobNormSq_traceFreePart_eq hp0]
  have hsig_hi : sigmaG (Matrix.of G) ^ 2 ≤ 1 + 2 * δ := by
    rw [hsig_eq]
    have h1 : frobNormSq (symPart (Matrix.of G)) ≤ (1 + δ) * m := by
      have := (abs_lt.mp hfrob).2; dsimp only [m]; linarith
    have h2 : 0 ≤ (Matrix.of G).trace ^ 2 / (p : ℝ) := by positivity
    have h3 : 2 / ((p : ℝ) * ((p : ℝ) + 2)) * ((1 + δ) * m) =
        (1 + δ) * ((p : ℝ) + 1) / ((p : ℝ) + 2) := by
      have hpne : (p : ℝ) ≠ 0 := by linarith
      have hp2ne : (p : ℝ) + 2 ≠ 0 := by linarith
      dsimp only [m]; field_simp [hpne, hp2ne]
    have h4 : (1 + δ) * ((p : ℝ) + 1) / ((p : ℝ) + 2) ≤ 1 + δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hle : 2 / ((p : ℝ) * ((p : ℝ) + 2)) *
        (frobNormSq (symPart (Matrix.of G)) - (Matrix.of G).trace ^ 2 / (p : ℝ)) ≤
        2 / ((p : ℝ) * ((p : ℝ) + 2)) * ((1 + δ) * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hsig_lo : 1 - 2 * δ ≤ sigmaG (Matrix.of G) ^ 2 := by
    rw [hsig_eq]
    have h1 : (1 - δ) * m ≤ frobNormSq (symPart (Matrix.of G)) := by
      have := (abs_lt.mp hfrob).1; dsimp only [m]; linarith
    have h3 : 2 / ((p : ℝ) * ((p : ℝ) + 2)) * ((1 - δ) * m) =
        (1 - δ) * (1 - 1 / ((p : ℝ) + 2)) := by
      have hpne : (p : ℝ) ≠ 0 := by linarith
      have hp2ne : (p : ℝ) + 2 ≠ 0 := by linarith
      dsimp only [m]; field_simp [hpne, hp2ne]; ring
    have h4 : 2 / ((p : ℝ) * ((p : ℝ) + 2)) * (2 * Real.log (p : ℝ)) =
        4 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) := by ring
    have hle : 2 / ((p : ℝ) * ((p : ℝ) + 2)) * ((1 - δ) * m - 2 * Real.log (p : ℝ)) ≤
        2 / ((p : ℝ) * ((p : ℝ) + 2)) *
          (frobNormSq (symPart (Matrix.of G)) - (Matrix.of G).trace ^ 2 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [mul_sub, h3, h4] at hle
    nlinarith
  have hsMax_hi : sMax D (Matrix.of G) ≤ (1 + δ) * Real.sqrt (2 * Real.log (k : ℝ)) := by
    obtain ⟨i₀, hi₀⟩ := sMax_exists_attained hk1 D (Matrix.of G)
    rw [← hi₀]
    exact (le_abs_self _).trans (hhi i₀).le
  have hb_le : |(Matrix.of G).trace / (p : ℝ)| ≤ δ * Real.sqrt (2 * Real.log (k : ℝ)) := by
    have hsq_mono : Real.sqrt (2 * Real.log (p : ℝ)) ≤ Real.sqrt (2 * Real.log (k : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    exact htr.le.trans (hsq_b.trans (mul_le_mul_of_nonneg_left hsq_mono hδ_pos.le))
  set Δ := sMax D (Matrix.of G) - (Matrix.of G).trace / (p : ℝ)
  have hΔ_lo : (1 - 2 * δ) * Real.sqrt (2 * Real.log (k : ℝ)) ≤ Δ := by
    have := (abs_le.mp hb_le).2; dsimp only [Δ] at *; linarith
  have hΔ_hi : Δ ≤ (1 + 2 * δ) * Real.sqrt (2 * Real.log (k : ℝ)) := by
    have := (abs_le.mp hb_le).1; dsimp only [Δ] at *; linarith
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hΔ_nn : 0 ≤ (1 - 2 * δ) * Real.sqrt (2 * Real.log (k : ℝ)) :=
    mul_nonneg h12δ.le (Real.sqrt_nonneg _)
  have hΔ2_lo : (1 - 2 * δ) ^ 2 * (2 * Real.log (k : ℝ)) ≤ Δ ^ 2 := by
    have hsq := pow_le_pow_left₀ hΔ_nn hΔ_lo 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hΔ2_hi : Δ ^ 2 ≤ (1 + 2 * δ) ^ 2 * (2 * Real.log (k : ℝ)) := by
    have hsq := pow_le_pow_left₀ (hΔ_nn.trans hΔ_lo) hΔ_hi 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hsig_pos : 0 < sigmaG (Matrix.of G) ^ 2 := lt_of_lt_of_le h12δ hsig_lo
  have hden_pos : 0 < sphereScoreVar (Matrix.of G) * (2 * Real.log (k : ℝ)) := by
    rw [hvar_eq]; exact mul_pos hsig_pos (by positivity)
  rw [abs_lt]
  constructor
  · have h1 : (1 - ε) * (sphereScoreVar (Matrix.of G) * (2 * Real.log (k : ℝ))) < Δ ^ 2 := by
      rw [hvar_eq]
      have hcoef : (1 - ε) * (1 + 2 * δ) < (1 - 2 * δ) ^ 2 := by
        have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
        have h16 : 16 * δ ≤ ε := by linarith
        nlinarith
      have hmul_lt : (1 - ε) * sigmaG (Matrix.of G) ^ 2 < (1 - 2 * δ) ^ 2 := by
        rcases le_or_gt (1 - ε) 0 with hle | hgt
        · have : (1 - ε) * sigmaG (Matrix.of G) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle hsig_pos.le
          have : 0 < (1 - 2 * δ) ^ 2 := sq_pos_of_pos h12δ
          linarith
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsig_hi hgt.le) hcoef
      calc (1 - ε) * (sigmaG (Matrix.of G) ^ 2 * (2 * Real.log (k : ℝ)))
          = ((1 - ε) * sigmaG (Matrix.of G) ^ 2) * (2 * Real.log (k : ℝ)) := by ring
        _ < (1 - 2 * δ) ^ 2 * (2 * Real.log (k : ℝ)) :=
            mul_lt_mul_of_pos_right hmul_lt (by positivity)
        _ ≤ Δ ^ 2 := hΔ2_lo
    have h2 := (lt_div_iff₀ hden_pos).mpr h1
    linarith
  · have h1 : Δ ^ 2 < (1 + ε) * (sphereScoreVar (Matrix.of G) * (2 * Real.log (k : ℝ))) := by
      rw [hvar_eq]
      have hcoef : (1 + 2 * δ) ^ 2 < (1 + ε) * (1 - 2 * δ) := by
        have h16 : 16 * δ ≤ ε := by linarith
        nlinarith
      have hmul_lt : (1 + 2 * δ) ^ 2 < (1 + ε) * sigmaG (Matrix.of G) ^ 2 :=
        hcoef.trans_le (mul_le_mul_of_nonneg_left hsig_lo (by linarith))
      calc Δ ^ 2 ≤ (1 + 2 * δ) ^ 2 * (2 * Real.log (k : ℝ)) := hΔ2_hi
        _ < ((1 + ε) * sigmaG (Matrix.of G) ^ 2) * (2 * Real.log (k : ℝ)) :=
            mul_lt_mul_of_pos_right hmul_lt (by positivity)
        _ = (1 + ε) * (sigmaG (Matrix.of G) ^ 2 * (2 * Real.log (k : ℝ))) := by ring
    have h2 := (div_lt_iff₀ hden_pos).mpr h1
    linarith

/-- **C11** (Dual statements, `a = 1`). For `p < k ≤ c_1 p log p`, with
    `Δ = s_max - Tr(G)/p` and `σ² = Var_d(dᵀ G d | G)`, `Δ² / (σ² · 2 log k) → 1` in
    probability. -/
theorem dual_gaussian_gap_ratio (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .gaussian p) :
    TendstoZeroInProb (fun p => jointGaussMeasure p (kseq p)) (fun p x =>
      (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ^ 2 /
        (sphereScoreVar (Matrix.of x.2) * (2 * Real.log (kseq p : ℝ))) - 1) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η0 hη0
  let η : ℝ := η0 / 2
  have hη : 0 < η := half_pos hη0
  let δ : ℝ := min (1 / 8) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_leε : δ ≤ ε / 16 := min_le_right _ _
  obtain ⟨p₁, hp₁⟩ := jointGaussMeasure_sMax_lower_uniform
    (α := 1 - δ) (by linarith) (by linarith) (η / 4) (by positivity)
  have hup_tend : ∀ᶠ p : ℕ in atTop, 2 * (p : ℝ) ^ (-(2 * δ)) ≤ η / 4 := by
    have ht : Tendsto (fun x : ℝ => x ^ (-(2 * δ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    have ht2 := (ht.const_mul (2 : ℝ)).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at ht2
    have hmem := ht2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    filter_upwards [hmem] with p hp; exact le_of_lt hp
  have hbig := dual_gaussian_gap_ratio_eventually_params hη hδ_pos
  have hev : ∀ᶠ p : ℕ in atTop,
      p₁ ≤ p ∧ kseq p ∈ recoveryRange .gaussian p ∧
      2 * (p : ℝ) ^ (-(2 * δ)) ≤ η / 4 ∧
      20 ≤ p ∧
      2 / (p : ℝ) ≤ η / 4 ∧
      4 / (δ ^ 2 * (p : ℝ) * ((p : ℝ) + 1)) ≤ η / 4 ∧
      4 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 2)) ≤ δ / 2 ∧
      1 / ((p : ℝ) + 2) ≤ δ / 2 ∧
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ δ * Real.sqrt (2 * Real.log (p : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop p₁, hk, hup_tend, hbig] with
      p hp1 hk_mem hup ⟨h20, htr, hfr, hlg, h1p, hsq⟩
    exact ⟨hp1, hk_mem, hup, h20, htr, hfr, hlg, h1p, hsq⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨P0, hP0⟩ := hev
  refine ⟨P0, fun p hp => ?_⟩
  obtain ⟨hp1, ⟨hpk, hk_hi⟩, hup, h20, htr_b, hfr_b, hlg_b, h1p_b, hsq_b⟩ := hP0 p hp
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast h20
  have hpkR : (p : ℝ) < (kseq p : ℝ) := by exact_mod_cast hpk
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlogk_ge : Real.log (p : ℝ) ≤ Real.log (kseq p : ℝ) :=
    Real.log_le_log (by linarith) hpkR.le
  have hlogk_pos : 0 < Real.log (kseq p : ℝ) := by linarith
  have hk_hi' : (kseq p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) := by
    have hrc : recConst ≤ 1 := by unfold recConst; norm_num
    have hk_hi'' : (kseq p : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) := by
      simpa [ObjectiveLaw.a] using hk_hi
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) hlogp_pos.le]
  let m : ℝ := (p : ℝ) * ((p : ℝ) + 1) / 2
  let tLo : ℝ := (1 - δ) * Real.sqrt (2 * Real.log (kseq p : ℝ))
  let tHi : ℝ := (1 + δ) * Real.sqrt (2 * Real.log (kseq p : ℝ))
  let E1 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ |(Matrix.of x.2).trace / (p : ℝ)|}
  let E2 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | δ * m ≤ |frobNormSq (symPart (Matrix.of x.2)) - m|}
  let E3 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | ∃ i : Fin (kseq p), tHi ≤ |atomScore x.1 (Matrix.of x.2) i|}
  let E4 : Set ((Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    {x | sMax x.1 (Matrix.of x.2) < tLo}
  have hsub : {x : (Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ) |
      ε ≤ |(sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ^ 2 /
        (sphereScoreVar (Matrix.of x.2) * (2 * Real.log (kseq p : ℝ))) - 1|} ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, E3, E4, Set.mem_ofPred_eq, not_le, not_lt,
      not_exists] at hnot
    obtain ⟨⟨⟨htr, hfrob⟩, hhi⟩, hlo⟩ := hnot
    have hlt := dual_gaussian_gap_ratio_det h20 hpk hδ_pos hδ_le8 hδ_leε hlg_b h1p_b hsq_b
      htr hfrob hhi hlo
    exact not_lt_of_ge hx hlt
  have hE1 : jointGaussMeasure p (kseq p) E1 ≤ ENNReal.ofReal (η / 4) := by
    have hrew : E1 = Set.univ ×ˢ
        {G : Fin p → Fin p → ℝ | Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤
          |(Matrix.of G).trace / (p : ℝ)|} := by ext ⟨D, G⟩; simp [E1]
    rw [hrew, jointGaussMeasure, Measure.prod_prod, measure_univ, one_mul]
    exact (gaussMatMeasure_trace_tail (by omega)).trans (ENNReal.ofReal_le_ofReal htr_b)
  have hE2 : jointGaussMeasure p (kseq p) E2 ≤ ENNReal.ofReal (η / 4) := by
    have hrew : E2 = Set.univ ×ˢ
        {G : Fin p → Fin p → ℝ | δ * m ≤ |frobNormSq (symPart (Matrix.of G)) - m|} := by
      ext ⟨D, G⟩; simp [E2]
    rw [hrew, jointGaussMeasure, Measure.prod_prod, measure_univ, one_mul]
    exact (gaussMatMeasure_symPart_frobNormSq_tail_eps (by omega) hδ_pos).trans
      (ENNReal.ofReal_le_ofReal hfr_b)
  have hE3 : jointGaussMeasure p (kseq p) E3 ≤ ENNReal.ofReal (η / 4) := by
    refine (jointGaussMeasure_max_abs_score_tail (by omega) (by dsimp only [tHi]; positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-tHi ^ 2 / 2) = (kseq p : ℝ) ^ (-(1 + δ) ^ 2) := by
      have ht2 : -tHi ^ 2 / 2 = Real.log (kseq p : ℝ) * (-(1 + δ) ^ 2) := by
        dsimp only [tHi]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [ht2, Real.rpow_def_of_pos (by linarith)]
    rw [hexp]
    have hprod : (kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + δ) ^ 2) =
        (kseq p : ℝ) ^ (-(2 * δ + δ ^ 2)) := by
      have hkpos : (0 : ℝ) < (kseq p : ℝ) := by linarith
      calc (kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + δ) ^ 2)
          = (kseq p : ℝ) ^ (1 : ℝ) * (kseq p : ℝ) ^ (-(1 + δ) ^ 2) := by rw [Real.rpow_one]
        _ = (kseq p : ℝ) ^ ((1 : ℝ) + -(1 + δ) ^ 2) :=
              (Real.rpow_add hkpos (1 : ℝ) (-(1 + δ) ^ 2)).symm
        _ = (kseq p : ℝ) ^ (-(2 * δ + δ ^ 2)) := by congr 1; ring
    have hle1 : (kseq p : ℝ) ^ (-(2 * δ + δ ^ 2)) ≤ (p : ℝ) ^ (-(2 * δ)) := by
      calc (kseq p : ℝ) ^ (-(2 * δ + δ ^ 2)) ≤ (kseq p : ℝ) ^ (-(2 * δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
        _ ≤ (p : ℝ) ^ (-(2 * δ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hpkR.le (by linarith)
    calc 2 * (kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + δ) ^ 2)
        = 2 * ((kseq p : ℝ) * (kseq p : ℝ) ^ (-(1 + δ) ^ 2)) := by ring
      _ = 2 * (kseq p : ℝ) ^ (-(2 * δ + δ ^ 2)) := by rw [hprod]
      _ ≤ 2 * (p : ℝ) ^ (-(2 * δ)) := mul_le_mul_of_nonneg_left hle1 (by norm_num)
      _ ≤ η / 4 := hup
  have hE4 : jointGaussMeasure p (kseq p) E4 ≤ ENNReal.ofReal (η / 4) :=
    hp₁ p hp1 (kseq p) hpk hk_hi'
  have hsum_le : jointGaussMeasure p (kseq p) {x |
      ε ≤ |(sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ^ 2 /
        (sphereScoreVar (Matrix.of x.2) * (2 * Real.log (kseq p : ℝ))) - 1|} ≤
      ENNReal.ofReal η := by
    calc jointGaussMeasure p (kseq p) _
        ≤ jointGaussMeasure p (kseq p) (E1 ∪ E2 ∪ E3 ∪ E4) := measure_mono hsub
      _ ≤ jointGaussMeasure p (kseq p) E1 + jointGaussMeasure p (kseq p) E2 +
            jointGaussMeasure p (kseq p) E3 + jointGaussMeasure p (kseq p) E4 :=
          (measure_union_le _ _).trans (add_le_add_left
            ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _)
      _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) +
            ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
          add_le_add (add_le_add (add_le_add hE1 hE2) hE3) hE4
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle_η : (jointGaussMeasure p (kseq p) {x |
      ε ≤ |(sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ^ 2 /
        (sphereScoreVar (Matrix.of x.2) * (2 * Real.log (kseq p : ℝ))) - 1|}).toReal ≤ η := by
    calc (jointGaussMeasure p (kseq p) _).toReal
        ≤ (ENNReal.ofReal η).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
      _ = η := ENNReal.toReal_ofReal hη.le
  dsimp only [η] at hle_η
  linarith

end OverICARecoveryThreshold
