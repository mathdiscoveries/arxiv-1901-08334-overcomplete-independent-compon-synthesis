/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.Concentration

/-!
# Gaussian moments, matrix tails, and continuity helpers

Reusable pure-kernel lemmas on standard Gaussian moments, centered chi-square
moments, traceless spherical quadratic-form moments, `gaussMatMeasure` linear,
trace, spectral-norm, and Frobenius-norm tails, continuity of `opNorm` and
`lambdaMin`, Chebyshev averaging, and PSD nullspace characterization.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory


/-! ## 1. Independent Coordinate Moment Helpers and Lemma 3.1 + C1 -/

/-- For any two distinct coordinates `r ≠ s` under `stdGauss p`, `𝔼[f(g r) * h(g s)] = 𝔼[f] * 𝔼[h]`. -/
lemma stdGauss_mul_coord_integral {p : ℕ} {r s : Fin p} (hrs : r ≠ s)
    {f h : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
    (hh : Integrable h (gaussianReal 0 1)) :
    (∫ g : Fin p → ℝ, f (g r) * h (g s) ∂(stdGauss p)) =
      (∫ x : ℝ, f x ∂(gaussianReal 0 1)) * (∫ y : ℝ, h y ∂(gaussianReal 0 1)) := by
  let g0 : (Fin p → ℝ) → ℝ × ℝ := fun x => (x r, x s)
  have hmp : MeasurePreserving g0 (stdGauss p) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hmeas : Measurable g0 := (measurable_pi_apply r).prodMk (measurable_pi_apply s)
    refine ⟨hmeas, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
    rw [Measure.map_apply hmeas (hA.prod hB)]
    let t : Fin p → Set ℝ := fun i =>
      if i = r then A else if i = s then B else Set.univ
    have hpre : g0 ⁻¹' (A ×ˢ B) = Set.univ.pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, g0, t]
      constructor
      · rintro ⟨hrA, hsB⟩ i
        by_cases hir : i = r
        · subst hir; simpa using hrA
        · by_cases his : i = s
          · subst his; simp [hir, hsB]
          · simp [hir, his]
      · intro hx
        refine ⟨?_, ?_⟩
        · simpa using hx r
        · simpa [hrs.symm] using hx s
    rw [hpre, stdGauss, Measure.pi_pi]
    have hsplit : (∏ i : Fin p, gaussianReal 0 1 (t i)) =
        gaussianReal 0 1 (t r) * gaussianReal 0 1 (t s) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hs_mem, ← mul_assoc]
      have hrest : (∏ i ∈ (Finset.univ.erase r).erase s, gaussianReal 0 1 (t i)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have his : i ≠ s := (Finset.mem_erase.mp hi).1
        have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [t, hir, his, measure_univ]
      rw [hrest, mul_one]
    rw [hsplit]
    simp [t, hrs.symm]
  have hprod : Integrable (fun q : ℝ × ℝ => f q.1 * h q.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hf.mul_prod hh
  have hmap := integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hprod.aestronglyMeasurable)
  rw [hmp.map_eq, integral_prod_mul] at hmap
  exact hmap.symm

/-- For any pairwise distinct coordinates under `stdGauss p`, expectations of products factor
    (here for a single coordinate `r` isolated from all others via `piFinSuccAbove`). -/
lemma stdGauss_coord_mul_rest_integral {p : ℕ} (r : Fin p)
    {f : ℝ → ℝ} {h : (Fin p → ℝ) → ℝ}
    (_hf : Integrable f (gaussianReal 0 1))
    (hh_indep : ∀ (g : Fin p → ℝ) (x : ℝ), h (Function.update g r x) = h g)
    (hh : Integrable h (stdGauss p)) :
    (∫ g : Fin p → ℝ, f (g r) * h g ∂(stdGauss p)) =
      (∫ x : ℝ, f x ∂(gaussianReal 0 1)) * (∫ g : Fin p → ℝ, h g ∂(stdGauss p)) := by
  cases p with
  | zero => exact Fin.elim0 r
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r
    have hmp : MeasurePreserving e.symm
        ((gaussianReal 0 1).prod (stdGauss n)) (stdGauss (n + 1)) := by
      unfold stdGauss
      exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) r).symm
    let h' : (Fin n → ℝ) → ℝ := fun y => h (e.symm (0, y))
    have hh_eq : ∀ (x : ℝ) (y : Fin n → ℝ), h (e.symm (x, y)) = h' y := by
      intro x y
      have hupd : e.symm (0, y) = Function.update (e.symm (x, y)) r 0 := by
        ext i
        by_cases hir : i = r
        · subst hir; simp [e]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
          simp [e, hir]
      dsimp only [h']
      rw [hupd, hh_indep]
    have hlhs : (∫ g : Fin (n + 1) → ℝ, f (g r) * h g ∂(stdGauss (n + 1))) =
        ∫ q : ℝ × (Fin n → ℝ), f q.1 * h' q.2 ∂((gaussianReal 0 1).prod (stdGauss n)) := by
      rw [← hmp.integral_comp e.symm.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
      dsimp only
      rw [hh_eq x y]
      simp [e]
    have hrhs : (∫ g : Fin (n + 1) → ℝ, h g ∂(stdGauss (n + 1))) =
        ∫ y : Fin n → ℝ, h' y ∂(stdGauss n) := by
      rw [← hmp.integral_comp e.symm.measurableEmbedding]
      have hconst : (fun q : ℝ × (Fin n → ℝ) => h (e.symm q)) = fun q => (1 : ℝ) * h' q.2 := by
        funext ⟨x, y⟩; rw [one_mul, hh_eq x y]
      rw [hconst, integral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := h')]
      simp [Measure.real, measure_univ]
    rw [hlhs, hrhs, integral_prod_mul]

lemma stdGauss_coord_pow_integral {p : ℕ} (r : Fin p) (m : ℕ) :
    (∫ g : Fin p → ℝ, (g r) ^ (2 * m) ∂(stdGauss p)) =
      ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) := by
  have hmp := stdGauss_coord_law (p := p) r
  rw [← gaussianReal_even_moment m, ← hmp.map_eq]
  symm
  exact integral_map (measurable_pi_apply r).aemeasurable
    (continuous_pow (2 * m)).aestronglyMeasurable

lemma stdGauss_integrable_coord_pow {p : ℕ} (r : Fin p) (n : ℕ) :
    Integrable (fun g : Fin p → ℝ => (g r) ^ n) (stdGauss p) := by
  have hmp := stdGauss_coord_law (p := p) r
  have hint := integrable_gaussianReal_pow n
  rw [← hmp.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurable_pi_apply r).aemeasurable).mp hint

lemma stdGauss_integrable_prod_coord_pows {p : ℕ} (r s : Fin p) (a b : ℕ) :
    Integrable (fun g : Fin p → ℝ => (g r) ^ a * (g s) ^ b) (stdGauss p) := by
  have h1 := stdGauss_integrable_coord_pow r (2 * a)
  have h2 := stdGauss_integrable_coord_pow s (2 * b)
  refine (h1.add h2).mono'
    (((continuous_apply r).pow a).mul ((continuous_apply s).pow b)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hsq : |g r| ^ a * |g s| ^ b ≤ (|g r| ^ a) ^ 2 + (|g s| ^ b) ^ 2 := by
    nlinarith [sq_nonneg (|g r| ^ a - |g s| ^ b)]
  have hr : (|g r| ^ a) ^ 2 = (g r) ^ (2 * a) := by
    rw [← pow_mul, mul_comm a 2, pow_mul, sq_abs, ← pow_mul]
  have hs : (|g s| ^ b) ^ 2 = (g s) ^ (2 * b) := by
    rw [← pow_mul, mul_comm b 2, pow_mul, sq_abs, ← pow_mul]
  rw [hr, hs] at hsq
  exact hsq

/-- 1D centered chi-squared `x² - 1` moments under `𝒩(0, 1)`: mean `0`, variance `2`,
    fourth moment `60`, and integrability of powers `1, 2, 3, 4`. -/
lemma gaussianReal_chiSq_centered_moments :
    (∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1)) = 0 ∧
    (∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) = 2 ∧
    (∫ x : ℝ, (x ^ 2 - 1) ^ 4 ∂(gaussianReal 0 1)) = 60 := by
  have h2 := gaussianReal_even_moment 1
  have h4 := gaussianReal_even_moment 2
  have h6 := gaussianReal_even_moment 3
  have h8 := gaussianReal_even_moment 4
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h2 h4 h6 h8
  norm_num at h2 h4 h6 h8
  have hZ1 : (∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1)) = 0 := by
    rw [integral_sub (integrable_gaussianReal_pow 2) (integrable_const 1), h2,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, sub_self]
  have hZ2 : (∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) = 2 := by
    have hexp : ∀ x : ℝ, (x ^ 2 - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := fun x => by ring
    simp_rw [hexp]
    have i42 : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) :=
      (integrable_gaussianReal_pow 4).sub ((integrable_gaussianReal_pow 2).const_mul 2)
    rw [integral_add i42 (integrable_const 1),
      integral_sub (integrable_gaussianReal_pow 4) ((integrable_gaussianReal_pow 2).const_mul 2),
      integral_const_mul, h4, h2, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
    norm_num
  have hZ4 : (∫ x : ℝ, (x ^ 2 - 1) ^ 4 ∂(gaussianReal 0 1)) = 60 := by
    have hexp : ∀ x : ℝ, (x ^ 2 - 1) ^ 4 = x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2 + 1 :=
      fun x => by ring
    simp_rw [hexp]
    have i8 := integrable_gaussianReal_pow 8
    have i6 := (integrable_gaussianReal_pow 6).const_mul 4
    have i4 := (integrable_gaussianReal_pow 4).const_mul 6
    have i2 := (integrable_gaussianReal_pow 2).const_mul 4
    have i0 := integrable_const (μ := gaussianReal 0 1) (1 : ℝ)
    have i86 : Integrable (fun x : ℝ => x ^ 8 - 4 * x ^ 6) (gaussianReal 0 1) := i8.sub i6
    have i864 : Integrable (fun x : ℝ => x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4) (gaussianReal 0 1) :=
      i86.add i4
    have i8642 : Integrable (fun x : ℝ => x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2) (gaussianReal 0 1) :=
      i864.sub i2
    rw [integral_add i8642 i0, integral_sub i864 i2, integral_add i86 i4, integral_sub i8 i6,
      integral_const_mul, integral_const_mul, integral_const_mul,
      h8, h6, h4, h2, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
    norm_num
  exact ⟨hZ1, hZ2, hZ4⟩

lemma integrable_gaussianReal_chiSq_centered_pow (k : ℕ) :
    Integrable (fun x : ℝ => (x ^ 2 - 1) ^ k) (gaussianReal 0 1) := by
  have hbd : ∀ x : ℝ, |(x ^ 2 - 1) ^ k| ≤ (1 + x ^ 2) ^ k := by
    intro x
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hpoly : Integrable (fun x : ℝ => (1 + x ^ 2) ^ k) (gaussianReal 0 1) := by
    have hexp : ∀ x : ℝ, (1 + x ^ 2) ^ k =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ (2 * j) := by
      intro x
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, ← pow_mul, mul_comm]
    simp_rw [hexp]
    exact integrable_finsetSum _ fun j _ => (integrable_gaussianReal_pow (2 * j)).const_mul _
  refine hpoly.mono' (((continuous_pow 2).sub continuous_const).pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd x)

lemma stdGauss_integrable_chiSq_centered_pow {p : ℕ} (r : Fin p) (k : ℕ) :
    Integrable (fun g : Fin p → ℝ => (g r ^ 2 - 1) ^ k) (stdGauss p) := by
  have hmp := stdGauss_coord_law (p := p) r
  have hint := integrable_gaussianReal_chiSq_centered_pow k
  rw [← hmp.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurable_pi_apply r).aemeasurable).mp hint

lemma stdGauss_integrable_chiSq_centered_quad {p : ℕ} (a b c d : Fin p) :
    Integrable (fun g : Fin p → ℝ =>
      (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1)) (stdGauss p) := by
  have hdom := (((stdGauss_integrable_chiSq_centered_pow a 4).add
    (stdGauss_integrable_chiSq_centered_pow b 4)).add
    (stdGauss_integrable_chiSq_centered_pow c 4)).add
    (stdGauss_integrable_chiSq_centered_pow d 4)
  refine hdom.mono'
    ((((((continuous_apply a).pow 2).sub continuous_const).mul
      (((continuous_apply b).pow 2).sub continuous_const)).mul
      (((continuous_apply c).pow 2).sub continuous_const)).mul
      (((continuous_apply d).pow 2).sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  set x := |g a ^ 2 - 1|
  set y := |g b ^ 2 - 1|
  set z := |g c ^ 2 - 1|
  set w := |g d ^ 2 - 1|
  have hxy : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
  have hzw : z * w ≤ (z ^ 2 + w ^ 2) / 2 := by nlinarith [sq_nonneg (z - w)]
  have hprod : x * y * z * w ≤ (x ^ 2 + y ^ 2) * (z ^ 2 + w ^ 2) / 4 := by
    have h1 : (x * y) * (z * w) ≤ ((x ^ 2 + y ^ 2) / 2) * ((z ^ 2 + w ^ 2) / 2) :=
      mul_le_mul hxy hzw (by positivity) (by positivity)
    linarith
  have h4 : (x ^ 2 + y ^ 2) * (z ^ 2 + w ^ 2) / 4 ≤ x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - w ^ 2),
      sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (y ^ 2 - w ^ 2)]
  have hpow4 : ∀ u : ℝ, |u| ^ 4 = u ^ 4 := fun u => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hx4 : x ^ 4 = (g a ^ 2 - 1) ^ 4 := hpow4 _
  have hy4 : y ^ 4 = (g b ^ 2 - 1) ^ 4 := hpow4 _
  have hz4 : z ^ 4 = (g c ^ 2 - 1) ^ 4 := hpow4 _
  have hw4 : w ^ 4 = (g d ^ 2 - 1) ^ 4 := hpow4 _
  change x * y * z * w ≤ (g a ^ 2 - 1) ^ 4 + (g b ^ 2 - 1) ^ 4 +
      (g c ^ 2 - 1) ^ 4 + (g d ^ 2 - 1) ^ 4
  linarith

/-- Fourth mixed moment of centered chi-squared coordinates `(g_i² - 1)` under `stdGauss p`. -/
lemma stdGauss_quad_chiSq_centered_integral {p : ℕ} (a b c d : Fin p) :
    (∫ g : Fin p → ℝ, (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1) ∂(stdGauss p)) =
    if a = b ∧ b = c ∧ c = d then 60
    else if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 4
    else 0 := by
  obtain ⟨hZ1, hZ2, hZ4⟩ := gaussianReal_chiSq_centered_moments
  have hZ_int1 : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) := by
    simpa using integrable_gaussianReal_chiSq_centered_pow 1
  have hZ_int2 := integrable_gaussianReal_chiSq_centered_pow 2
  have hZ_int3 := integrable_gaussianReal_chiSq_centered_pow 3
  have hsingle : ∀ r : Fin p, ∀ h : (Fin p → ℝ) → ℝ,
      (∀ g x, h (Function.update g r x) = h g) → Integrable h (stdGauss p) →
      (∫ g : Fin p → ℝ, (g r ^ 2 - 1) * h g ∂(stdGauss p)) = 0 := by
    intro r h hind hint
    rw [stdGauss_coord_mul_rest_integral r hZ_int1 hind hint, hZ1, zero_mul]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had
        simp only [and_self, ↓reduceIte]
        have hmp := stdGauss_coord_law (p := p) a
        have h4 : ∀ g : Fin p → ℝ,
            (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g a ^ 2 - 1) = (g a ^ 2 - 1) ^ 4 :=
          fun g => by ring
        simp_rw [h4]
        rw [← hZ4, ← hmp.map_eq]
        symm
        exact integral_map (measurable_pi_apply a).aemeasurable
          (((continuous_pow 2).sub continuous_const).pow 4).aestronglyMeasurable
      · simp only [had, and_false, false_and, or_self, ↓reduceIte]
        have hrew : ∀ g : Fin p → ℝ,
            (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g d ^ 2 - 1) =
            (g a ^ 2 - 1) ^ 3 * (g d ^ 2 - 1) := fun g => by ring
        simp_rw [hrew]
        rw [stdGauss_mul_coord_integral had hZ_int3 hZ_int1, hZ1, mul_zero]
    · by_cases hcd : c = d
      · subst hcd
        simp only [hac, false_and, and_false, true_and, true_or, ↓reduceIte]
        have hrew : ∀ g : Fin p → ℝ,
            (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g c ^ 2 - 1) * (g c ^ 2 - 1) =
            (g a ^ 2 - 1) ^ 2 * (g c ^ 2 - 1) ^ 2 := fun g => by ring
        simp_rw [hrew]
        rw [stdGauss_mul_coord_integral hac hZ_int2 hZ_int2, hZ2]; norm_num
      · by_cases had : a = d
        · subst had
          simp only [hac, false_and, and_false, or_false, Ne.symm hac, ↓reduceIte]
          have hrew : ∀ g : Fin p → ℝ,
              (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g c ^ 2 - 1) * (g a ^ 2 - 1) =
              (g a ^ 2 - 1) ^ 3 * (g c ^ 2 - 1) := fun g => by ring
          simp_rw [hrew]
          rw [stdGauss_mul_coord_integral hac hZ_int3 hZ_int1, hZ1, mul_zero]
        · simp only [hac, hcd, had, and_false, or_self, ↓reduceIte]
          have hrew : ∀ g : Fin p → ℝ,
              (g a ^ 2 - 1) * (g a ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1) =
              (g d ^ 2 - 1) * ((g a ^ 2 - 1) ^ 2 * (g c ^ 2 - 1)) := fun g => by ring
          simp_rw [hrew]
          refine hsingle d _ (fun g x => by
            simp only [Function.update_of_ne had, Function.update_of_ne hcd]) ?_
          refine ((stdGauss_integrable_chiSq_centered_pow a 4).add
            (stdGauss_integrable_chiSq_centered_pow c 2)).mono'
            (((((continuous_apply a).pow 2).sub continuous_const).pow 2).mul
              (((continuous_apply c).pow 2).sub continuous_const)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun g => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
          change (g a ^ 2 - 1) ^ 2 * |g c ^ 2 - 1| ≤ (g a ^ 2 - 1) ^ 4 + (g c ^ 2 - 1) ^ 2
          have h1 := sq_nonneg ((g a ^ 2 - 1) ^ 2 - |g c ^ 2 - 1|)
          have h2 : |g c ^ 2 - 1| ^ 2 = (g c ^ 2 - 1) ^ 2 := sq_abs _
          nlinarith
  · by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        simp only [hab, false_and, and_false, true_and, true_or, or_true, ↓reduceIte]
        have hrew : ∀ g : Fin p → ℝ,
            (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g a ^ 2 - 1) * (g b ^ 2 - 1) =
            (g a ^ 2 - 1) ^ 2 * (g b ^ 2 - 1) ^ 2 := fun g => by ring
        simp_rw [hrew]
        rw [stdGauss_mul_coord_integral hab hZ_int2 hZ_int2, hZ2]; norm_num
      · by_cases had : a = d
        · subst had
          simp only [hab, hbd, false_and, and_false, or_self, ↓reduceIte]
          have hrew : ∀ g : Fin p → ℝ,
              (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g a ^ 2 - 1) * (g a ^ 2 - 1) =
              (g a ^ 2 - 1) ^ 3 * (g b ^ 2 - 1) := fun g => by ring
          simp_rw [hrew]
          rw [stdGauss_mul_coord_integral hab hZ_int3 hZ_int1, hZ1, mul_zero]
        · simp only [hab, hbd, had, false_and, and_false, or_self, ↓reduceIte]
          have hrew : ∀ g : Fin p → ℝ,
              (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g a ^ 2 - 1) * (g d ^ 2 - 1) =
              (g d ^ 2 - 1) * ((g a ^ 2 - 1) ^ 2 * (g b ^ 2 - 1)) := fun g => by ring
          simp_rw [hrew]
          refine hsingle d _ (fun g x => by
            simp only [Function.update_of_ne had, Function.update_of_ne hbd]) ?_
          refine ((stdGauss_integrable_chiSq_centered_pow a 4).add
            (stdGauss_integrable_chiSq_centered_pow b 2)).mono'
            (((((continuous_apply a).pow 2).sub continuous_const).pow 2).mul
              (((continuous_apply b).pow 2).sub continuous_const)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun g => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
          change (g a ^ 2 - 1) ^ 2 * |g b ^ 2 - 1| ≤ (g a ^ 2 - 1) ^ 4 + (g b ^ 2 - 1) ^ 2
          have h1 := sq_nonneg ((g a ^ 2 - 1) ^ 2 - |g b ^ 2 - 1|)
          have h2 : |g b ^ 2 - 1| ^ 2 = (g b ^ 2 - 1) ^ 2 := sq_abs _
          nlinarith
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          simp only [hab, false_and, true_and, or_true, ↓reduceIte]
          have hrew : ∀ g : Fin p → ℝ,
              (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g b ^ 2 - 1) * (g a ^ 2 - 1) =
              (g a ^ 2 - 1) ^ 2 * (g b ^ 2 - 1) ^ 2 := fun g => by ring
          simp_rw [hrew]
          rw [stdGauss_mul_coord_integral hab hZ_int2 hZ_int2, hZ2]; norm_num
        · simp only [hab, hac, hbc, false_and, and_false, or_self, ↓reduceIte]
          have hrew : ∀ g : Fin p → ℝ,
              (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g a ^ 2 - 1) =
              (g c ^ 2 - 1) * ((g a ^ 2 - 1) ^ 2 * (g b ^ 2 - 1)) := fun g => by ring
          simp_rw [hrew]
          refine hsingle c _ (fun g x => by
            simp only [Function.update_of_ne hac, Function.update_of_ne hbc]) ?_
          refine ((stdGauss_integrable_chiSq_centered_pow a 4).add
            (stdGauss_integrable_chiSq_centered_pow b 2)).mono'
            (((((continuous_apply a).pow 2).sub continuous_const).pow 2).mul
              (((continuous_apply b).pow 2).sub continuous_const)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun g => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
          change (g a ^ 2 - 1) ^ 2 * |g b ^ 2 - 1| ≤ (g a ^ 2 - 1) ^ 4 + (g b ^ 2 - 1) ^ 2
          have h1 := sq_nonneg ((g a ^ 2 - 1) ^ 2 - |g b ^ 2 - 1|)
          have h2 : |g b ^ 2 - 1| ^ 2 = (g b ^ 2 - 1) ^ 2 := sq_abs _
          nlinarith
      · simp only [hab, hac, had, false_and, or_self, ↓reduceIte]
        have hrew : ∀ g : Fin p → ℝ,
            (g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1) =
            (g a ^ 2 - 1) * ((g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1)) := fun g => by ring
        simp_rw [hrew]
        refine hsingle a _ (fun g x => by
          simp only [Function.update_of_ne (Ne.symm hab), Function.update_of_ne (Ne.symm hac),
            Function.update_of_ne (Ne.symm had)]) ?_
        refine (((stdGauss_integrable_chiSq_centered_pow b 4).add
          (stdGauss_integrable_chiSq_centered_pow c 4)).add
          ((stdGauss_integrable_chiSq_centered_pow d 4).add (integrable_const 1))).mono'
          (((((continuous_apply b).pow 2).sub continuous_const).mul
            (((continuous_apply c).pow 2).sub continuous_const)).mul
            (((continuous_apply d).pow 2).sub continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        change |g b ^ 2 - 1| * |g c ^ 2 - 1| * |g d ^ 2 - 1| ≤
          (g b ^ 2 - 1) ^ 4 + (g c ^ 2 - 1) ^ 4 + ((g d ^ 2 - 1) ^ 4 + 1)
        set x := |g b ^ 2 - 1|
        set y := |g c ^ 2 - 1|
        set z := |g d ^ 2 - 1|
        have h1 : x * y * z * 1 ≤ x ^ 4 + y ^ 4 + z ^ 4 + 1 := by
          have hxy : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
          have hz1 : z * 1 ≤ (z ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (z - 1)]
          have hp1 : (x * y) * (z * 1) ≤ ((x ^ 2 + y ^ 2) / 2) * ((z ^ 2 + 1) / 2) :=
            mul_le_mul hxy hz1 (by positivity) (by positivity)
          nlinarith [sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - 1),
            sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (y ^ 2 - 1)]
        have hpow4 : ∀ u : ℝ, |u| ^ 4 = u ^ 4 := fun u => by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        have hx4 : x ^ 4 = (g b ^ 2 - 1) ^ 4 := hpow4 _
        have hy4 : y ^ 4 = (g c ^ 2 - 1) ^ 4 := hpow4 _
        have hz4 : z ^ 4 = (g d ^ 2 - 1) ^ 4 := hpow4 _
        linarith

/-- **Lemma 3.1 (Exact First Two Moments and Universal Fourth-Moment Bound):**
    For `p ≥ 2`, non-scalar `G`, `Ghat := normG G`, and `c(d) := dᵀ Ĝ d`:
    1. `𝔼[c] = 0`,
    2. `𝔼[c²] = 1`,
    3. `𝔼[c⁴] ≤ 15 p (p + 2) / ((p + 4) (p + 6)) < 15`. -/
theorem normG_quadForm_moments {p : ℕ} (hp : 2 ≤ p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : NonScalarSym G) :
    let Ghat := normG G
    (∫ d : Fin p → ℝ, frobInner Ghat (rankOneMat d) ∂(sphereMeasure p)) = 0 ∧
    (∫ d : Fin p → ℝ, (frobInner Ghat (rankOneMat d)) ^ 2 ∂(sphereMeasure p)) = 1 ∧
    (∫ d : Fin p → ℝ, (frobInner Ghat (rankOneMat d)) ^ 4 ∂(sphereMeasure p)) < 15 := by
  intro Ghat
  have hp0 : 0 < p := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨U, μ, hU1, _hU2, hspec⟩ := isHermitian_spectral_decomp (normG_isHermitian G)
  have htr : ∑ r : Fin p, μ r = 0 := by
    have h1 := normG_trace hp0 G
    have h2 : (U * Matrix.diagonal μ * Uᵀ).trace = ∑ r : Fin p, μ r := by
      rw [Matrix.trace_mul_comm (U * Matrix.diagonal μ) Uᵀ, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, Matrix.trace_diagonal]
    rw [← h2, ← hspec]; exact h1
  have hfrob : ∑ r : Fin p, (μ r) ^ 2 = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
    have h1 := normG_frobNormSq hp0 hG
    have h2 : frobNormSq (U * Matrix.diagonal μ * Uᵀ) = ∑ r : Fin p, (μ r) ^ 2 := by
      rw [frobNormSq_conj_orth hU1, frobNormSq_eq_sum]
      refine Finset.sum_congr rfl fun r _ => by simp [Matrix.diagonal_apply]
    rw [← h2, ← hspec]; exact h1
  have hrot_pow : ∀ m : ℕ,
      (∫ d : Fin p → ℝ, (frobInner Ghat (rankOneMat d)) ^ m ∂(sphereMeasure p)) =
        ∫ d : Fin p → ℝ, (∑ r : Fin p, μ r * (d r) ^ 2) ^ m ∂(sphereMeasure p) := by
    intro m
    rw [← sphereMeasure_integral_comp_orth hp0 hU1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
    dsimp only
    rw [frobInner_rankOneMat]
    have hq : U.mulVec d ⬝ᵥ Ghat.mulVec (U.mulVec d) = ∑ r : Fin p, μ r * (d r) ^ 2 := by
      dsimp only [Ghat]
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      calc U.mulVec d ⬝ᵥ U.mulVec ((Matrix.diagonal μ).mulVec d)
          = (d ᵥ* Uᵀ) ⬝ᵥ U.mulVec ((Matrix.diagonal μ).mulVec d) := by rw [Matrix.vecMul_transpose]
        _ = d ⬝ᵥ (Uᵀ * U).mulVec ((Matrix.diagonal μ).mulVec d) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = d ⬝ᵥ (Matrix.diagonal μ).mulVec d := by rw [hU1, Matrix.one_mulVec]
        _ = ∑ r : Fin p, μ r * (d r) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun r _ => by ring
    rw [hq]
  have hdr2 : ∀ r : Fin p, (∫ d : Fin p → ℝ, (d r) ^ 2 ∂(sphereMeasure p)) = (p : ℝ)⁻¹ := by
    intro r
    have h1 := spherical_moment_eq hp0 (piSingle_one_mem_unitSphere r) 1
    simp only [pow_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, zero_add, add_zero] at h1
    have hdot : ∀ d : Fin p → ℝ, (Pi.single r (1 : ℝ) ⬝ᵥ d) = d r := fun d => by
      simp [dotProduct, Pi.single_apply]
    simp_rw [hdot, integral_const_mul] at h1
    have hpne : (p : ℝ) ≠ 0 := by linarith
    have : (p : ℝ) * ∫ d : Fin p → ℝ, (d r) ^ 2 ∂(sphereMeasure p) = 1 := by
      rw [h1]; field_simp [hpne]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hmean : (∫ d : Fin p → ℝ, frobInner Ghat (rankOneMat d) ∂(sphereMeasure p)) = 0 := by
    have h1 := hrot_pow 1
    simp only [pow_one] at h1
    rw [h1]
    have hint : ∀ r : Fin p, Integrable (fun d : Fin p → ℝ => μ r * (d r) ^ 2) (sphereMeasure p) := by
      intro r
      refine (integrable_const (|μ r|)).mono'
        (continuous_const.mul ((continuous_apply r).pow 2)).aestronglyMeasurable ?_
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := (d r) ^ 2) (sq_nonneg _)]
      have hsq : (d r) ^ 2 ≤ 1 := (mem_unitSphere_iff.mp hd) ▸
        Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ r)
      exact mul_le_of_le_one_right (abs_nonneg _) hsq
    rw [integral_finsetSum _ fun r _ => hint r]
    simp_rw [integral_const_mul, hdr2, ← Finset.sum_mul, htr, zero_mul]
  have hQ_bridge : ∀ m : ℕ,
      (∫ g : Fin p → ℝ, (∑ r : Fin p, μ r * ((g r) ^ 2 - 1)) ^ m ∂(stdGauss p)) =
        (∏ k ∈ Finset.range m, ((p : ℝ) + 2 * (k : ℝ))) *
          ∫ d : Fin p → ℝ, (∑ r : Fin p, μ r * (d r) ^ 2) ^ m ∂(sphereMeasure p) := by
    intro m
    let M0 : ℝ := ∑ r : Fin p, |μ r|
    let f : (Fin p → ℝ) → ℝ := fun d =>
      (∑ r : Fin p, μ r * min 1 ((d r) ^ 2)) ^ m
    have hf_meas : Measurable f :=
      (Finset.measurable_sum _ fun r _ =>
        measurable_const.mul (measurable_const.min ((measurable_pi_apply r).pow_const 2))).pow_const m
    have hf_bd : ∀ d : Fin p → ℝ, |f d| ≤ M0 ^ m := by
      intro d
      dsimp only [f]
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
      calc |∑ r : Fin p, μ r * min 1 ((d r) ^ 2)|
          ≤ ∑ r : Fin p, |μ r * min 1 ((d r) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin p, |μ r| := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]
            have h0 : 0 ≤ min 1 ((d r) ^ 2) := le_min (by norm_num) (sq_nonneg _)
            have h1 : min 1 ((d r) ^ 2) ≤ 1 := min_le_left _ _
            rw [abs_of_nonneg h0]
            exact mul_le_of_le_one_right (abs_nonneg _) h1
    have hf_eq : ∀ d ∈ unitSphere p, f d = (∑ r : Fin p, μ r * (d r) ^ 2) ^ m := by
      intro d hd
      dsimp only [f]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hle : (d r) ^ 2 ≤ 1 := (mem_unitSphere_iff.mp hd) ▸
        Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ r)
      rw [min_eq_right hle]
    have hfac := stdGauss_radial_angular_mul_integral (p := p) m hf_meas
      (pow_nonneg (Finset.sum_nonneg fun r _ => abs_nonneg _) m) hf_bd
    have hrhs_eq : (∫ d : Fin p → ℝ, f d ∂(sphereMeasure p)) =
        ∫ d : Fin p → ℝ, (∑ r : Fin p, μ r * (d r) ^ 2) ^ m ∂(sphereMeasure p) := by
      refine integral_congr_ae ?_
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
      exact hf_eq d hd
    have hlhs_eq : (∫ g : Fin p → ℝ, (euclidNormSq g) ^ m * f (unitNormalize g) ∂(stdGauss p)) =
        ∫ g : Fin p → ℝ, (∑ r : Fin p, μ r * ((g r) ^ 2 - 1)) ^ m ∂(stdGauss p) := by
      refine integral_congr_ae ?_
      filter_upwards [stdGauss_ae_ne_zero hp0] with g hg
      have hu := unitNormalize_mem_unitSphere hp0 g
      rw [hf_eq _ hu, unitNormalize_of_ne_zero hg]
      have hsum_zero : ∑ r : Fin p, μ r * ((g r) ^ 2 - 1) = ∑ r : Fin p, μ r * (g r) ^ 2 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, htr, sub_zero]
      rw [hsum_zero, ← mul_pow]
      congr 1
      have hpos : euclidNormSq g ≠ 0 := mt euclidNormSq_eq_zero.mp hg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, euclidNorm_sq]
      field_simp [hpos]
    rw [← hlhs_eq, ← hrhs_eq]
    exact hfac
  obtain ⟨hZ1, hZ2, _⟩ := gaussianReal_chiSq_centered_moments
  have hZ_int1 : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) := by
    simpa using integrable_gaussianReal_chiSq_centered_pow 1
  have hZ_pair_int : ∀ r s : Fin p,
      Integrable (fun g : Fin p → ℝ => (g r ^ 2 - 1) * (g s ^ 2 - 1)) (stdGauss p) := by
    intro r s
    refine ((stdGauss_integrable_chiSq_centered_pow r 2).add
      (stdGauss_integrable_chiSq_centered_pow s 2)).mono'
      ((((continuous_apply r).pow 2).sub continuous_const).mul
        (((continuous_apply s).pow 2).sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |g r ^ 2 - 1| * |g s ^ 2 - 1| ≤ (g r ^ 2 - 1) ^ 2 + (g s ^ 2 - 1) ^ 2
    nlinarith [sq_nonneg (|g r ^ 2 - 1| - |g s ^ 2 - 1|), sq_abs (g r ^ 2 - 1), sq_abs (g s ^ 2 - 1)]
  have hQ2 : (∫ g : Fin p → ℝ, (∑ r : Fin p, μ r * (g r ^ 2 - 1)) ^ 2 ∂(stdGauss p)) =
      (p : ℝ) * ((p : ℝ) + 2) := by
    have hexp : ∀ g : Fin p → ℝ, (∑ r : Fin p, μ r * (g r ^ 2 - 1)) ^ 2 =
        ∑ r : Fin p, ∑ s : Fin p, (μ r * μ s) * ((g r ^ 2 - 1) * (g s ^ 2 - 1)) := by
      intro g
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ => (hZ_pair_int r s).const_mul _]
    have hinner : ∀ r : Fin p,
        (∫ g : Fin p → ℝ, ∑ s : Fin p, (μ r * μ s) * ((g r ^ 2 - 1) * (g s ^ 2 - 1)) ∂(stdGauss p)) =
        2 * (μ r) ^ 2 := by
      intro r
      rw [integral_finsetSum _ fun s _ => (hZ_pair_int r s).const_mul _]
      rw [Finset.sum_eq_single r]
      · rw [integral_const_mul]
        have hsq : (∫ g : Fin p → ℝ, (g r ^ 2 - 1) * (g r ^ 2 - 1) ∂(stdGauss p)) = 2 := by
          have hmp := stdGauss_coord_law (p := p) r
          have hsq' : ∀ g : Fin p → ℝ, (g r ^ 2 - 1) * (g r ^ 2 - 1) = (g r ^ 2 - 1) ^ 2 :=
            fun g => (sq _).symm
          simp_rw [hsq']
          rw [← hZ2, ← hmp.map_eq]
          symm
          exact integral_map (measurable_pi_apply r).aemeasurable
            (((continuous_pow 2).sub continuous_const).pow 2).aestronglyMeasurable
        rw [hsq]; ring
      · intro s _ hsr
        rw [integral_const_mul, stdGauss_mul_coord_integral (Ne.symm hsr) hZ_int1 hZ_int1,
          hZ1, mul_zero, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hinner, ← Finset.mul_sum, hfrob]; ring
  have hsecond : (∫ d : Fin p → ℝ, (frobInner Ghat (rankOneMat d)) ^ 2 ∂(sphereMeasure p)) = 1 := by
    rw [hrot_pow 2]
    have hb := hQ_bridge 2
    rw [hQ2, Finset.prod_range_succ, Finset.prod_range_one] at hb
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at hb
    have hpos : 0 < (p : ℝ) * ((p : ℝ) + 2) := by positivity
    nlinarith
  have hQ4 : (∫ g : Fin p → ℝ, (∑ r : Fin p, μ r * (g r ^ 2 - 1)) ^ 4 ∂(stdGauss p)) ≤
      15 * (p : ℝ) ^ 2 * ((p : ℝ) + 2) ^ 2 := by
    have hexp : ∀ g : Fin p → ℝ, (∑ r : Fin p, μ r * (g r ^ 2 - 1)) ^ 4 =
        ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          (μ a * μ b * μ c * μ d) * ((g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1)) := by
      intro g
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
    have hsum_eq :
        (∑ a : Fin p, ∫ g : Fin p → ℝ,
          ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (μ a * μ b * μ c * μ d) *
              ((g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1)) ∂(stdGauss p)) =
        48 * (∑ r : Fin p, (μ r) ^ 4) + 12 * (∑ r : Fin p, (μ r) ^ 2) ^ 2 := by
      have hterm : ∀ a b c d : Fin p,
          (μ a * μ b * μ c * μ d) *
            (if a = b ∧ b = c ∧ c = d then (60 : ℝ)
             else if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 4
             else 0) =
          48 * (if a = b ∧ b = c ∧ c = d then (μ a) ^ 4 else 0) +
          4 * (if a = b ∧ c = d then (μ a) ^ 2 * (μ c) ^ 2 else 0) +
          4 * (if a = c ∧ b = d then (μ a) ^ 2 * (μ b) ^ 2 else 0) +
          4 * (if a = d ∧ b = c then (μ a) ^ 2 * (μ b) ^ 2 else 0) := by
        intro a b c d
        by_cases h1 : a = b ∧ b = c ∧ c = d
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp; ring
        · by_cases h2 : a = b ∧ c = d
          · rcases h2 with ⟨rfl, rfl⟩
            have hac : a ≠ c := fun h => h1 ⟨rfl, h, rfl⟩
            simp [hac]; ring
          · by_cases h3 : a = c ∧ b = d
            · rcases h3 with ⟨rfl, rfl⟩
              have hab : a ≠ b := fun h => h1 ⟨h, h.symm, h⟩
              simp [hab, Ne.symm hab]; ring
            · by_cases h4 : a = d ∧ b = c
              · rcases h4 with ⟨rfl, rfl⟩
                have hab : a ≠ b := fun h => h1 ⟨h, rfl, h.symm⟩
                simp [hab, Ne.symm hab]; ring
              · simp [h1, h2, h3, h4]
      have hpull : ∀ a : Fin p,
          (∫ g : Fin p → ℝ,
            ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
              (μ a * μ b * μ c * μ d) *
                ((g a ^ 2 - 1) * (g b ^ 2 - 1) * (g c ^ 2 - 1) * (g d ^ 2 - 1)) ∂(stdGauss p)) =
          ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            (48 * (if a = b ∧ b = c ∧ c = d then (μ a) ^ 4 else 0) +
             4 * (if a = b ∧ c = d then (μ a) ^ 2 * (μ c) ^ 2 else 0) +
             4 * (if a = c ∧ b = d then (μ a) ^ 2 * (μ b) ^ 2 else 0) +
             4 * (if a = d ∧ b = c then (μ a) ^ 2 * (μ b) ^ 2 else 0)) := by
        intro a
        rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
          integrable_finsetSum _ fun d _ => (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
          (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_finsetSum _ fun d _ => (stdGauss_integrable_chiSq_centered_quad a b c d).const_mul _]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [integral_const_mul, stdGauss_quad_chiSq_centered_integral a b c d, hterm a b c d]
      simp_rw [hpull]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have s1 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          if a = b ∧ b = c ∧ c = d then (μ a) ^ 4 else 0) = ∑ r : Fin p, (μ r) ^ 4 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro d _ hda; simp [Ne.symm hda]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro c _ hca
            refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro b _ hba
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have s2 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          if a = b ∧ c = d then (μ a) ^ 2 * (μ c) ^ 2 else 0) = (∑ r : Fin p, (μ r) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro d _ hdc; simp [Ne.symm hdc]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        · intro b _ hba
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have s3 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          if a = c ∧ b = d then (μ a) ^ 2 * (μ b) ^ 2 else 0) = (∑ r : Fin p, (μ r) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro d _ hdb; simp [Ne.symm hdb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro c _ hca
          refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have s4 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          if a = d ∧ b = c then (μ a) ^ 2 * (μ b) ^ 2 else 0) = (∑ r : Fin p, (μ r) ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro d _ hda; simp [Ne.symm hda]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro c _ hcb
          refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [s1, s2, s3, s4]; ring
    rw [hsum_eq]
    have h4le : ∑ r : Fin p, (μ r) ^ 4 ≤ (∑ r : Fin p, (μ r) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]
      calc (μ r) ^ 4 = (μ r) ^ 2 * (μ r) ^ 2 := by ring
        _ ≤ ∑ s : Fin p, (μ r) ^ 2 * (μ s) ^ 2 :=
            Finset.single_le_sum (f := fun s : Fin p => (μ r) ^ 2 * (μ s) ^ 2)
              (fun s _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ r)
    rw [hfrob] at h4le ⊢
    nlinarith
  have hfourth : (∫ d : Fin p → ℝ, (frobInner Ghat (rankOneMat d)) ^ 4 ∂(sphereMeasure p)) < 15 := by
    rw [hrot_pow 4]
    have hb := hQ_bridge 4
    have hprod4 : (∏ k ∈ Finset.range 4, ((p : ℝ) + 2 * (k : ℝ))) =
        (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) * ((p : ℝ) + 6) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      ring
    rw [hprod4] at hb
    have hpos : 0 < (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) * ((p : ℝ) + 6) := by positivity
    have h1 : (p : ℝ) * ((p : ℝ) + 2) < ((p : ℝ) + 4) * ((p : ℝ) + 6) := by nlinarith
    have hle : (p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) * ((p : ℝ) + 6) *
        (∫ d : Fin p → ℝ, (∑ r : Fin p, μ r * (d r) ^ 2) ^ 4 ∂(sphereMeasure p)) ≤
        15 * ((p : ℝ) * ((p : ℝ) + 2)) * ((p : ℝ) * ((p : ℝ) + 2)) := by
      calc _ = ∫ g : Fin p → ℝ, (∑ r : Fin p, μ r * (g r ^ 2 - 1)) ^ 4 ∂(stdGauss p) := hb.symm
        _ ≤ 15 * (p : ℝ) ^ 2 * ((p : ℝ) + 2) ^ 2 := hQ4
        _ = 15 * ((p : ℝ) * ((p : ℝ) + 2)) * ((p : ℝ) * ((p : ℝ) + 2)) := by ring
    have hlt : 15 * ((p : ℝ) * ((p : ℝ) + 2)) * ((p : ℝ) * ((p : ℝ) + 2)) <
        ((p : ℝ) * ((p : ℝ) + 2) * ((p : ℝ) + 4) * ((p : ℝ) + 6)) * 15 := by
      have := mul_lt_mul_of_pos_left h1 (show 0 < 15 * ((p : ℝ) * ((p : ℝ) + 2)) by positivity)
      linarith
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hlt) (le_of_lt hpos)
  exact ⟨hmean, hsecond, hfourth⟩

/-- **C1 (Normalization moments and Program (13) invariance):**
    For `p ≥ 2`, `k ≥ 1`, and any non-scalar symmetric objective `G`, the normalized quadratic form
    `dᵀ Ĝ d` has mean `0` and second moment `1` under `d ~ Unif(S^{p-1})`, replacing `G` by `Ĝ`
    leaves atom recovery unchanged, and recovery fails iff some `B ∈ 𝒦` strictly beats every atom. -/

lemma chebyshev_atoms_avg {p k : ℕ} (hk : 0 < k)
    {X : (Fin p → ℝ) → ℝ} (hX_meas : Measurable X) {M : ℝ} (hM : 0 ≤ M)
    (hX_bd : ∀ᵐ d ∂(sphereMeasure p), |X d| ≤ M)
    {v : ℝ} (hv : (∫ d, (X d - ∫ y, X y ∂(sphereMeasure p)) ^ 2 ∂(sphereMeasure p)) ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := ∫ d, X d ∂(sphereMeasure p)
    atomsMeasure p k {D : Fin k → Fin p → ℝ | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|} ≤
      ENNReal.ofReal (v / (ε ^ 2 * (k : ℝ))) := by
  intro μ
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Y : (Fin p → ℝ) → ℝ := fun d => X d - μ
  have hX_int : Integrable X (sphereMeasure p) := by
    refine (integrable_const M).mono' hX_meas.aestronglyMeasurable ?_
    filter_upwards [hX_bd] with d hd; rw [Real.norm_eq_abs]; exact hd
  have hY_meas : Measurable Y := hX_meas.sub measurable_const
  have hY_bd : ∀ᵐ d ∂(sphereMeasure p), |Y d| ≤ M + |μ| := by
    filter_upwards [hX_bd] with d hd
    dsimp only [Y]; calc |X d - μ| ≤ |X d| + |μ| := abs_sub _ _
      _ ≤ M + |μ| := add_le_add hd le_rfl
  have hY_int : Integrable Y (sphereMeasure p) := hX_int.sub (integrable_const μ)
  have hY_mean : (∫ d, Y d ∂(sphereMeasure p)) = 0 := by
    simp only [Y, integral_sub hX_int (integrable_const μ), integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change μ - μ = 0; ring
  have hY2_int : Integrable (fun d => (Y d) ^ 2) (sphereMeasure p) := by
    refine (integrable_const ((M + |μ|) ^ 2)).mono' (hY_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hY_bd] with d hd
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hpair : ∀ i j : Fin k, i ≠ j →
      (∫ D : Fin k → Fin p → ℝ, Y (D i) * Y (D j) ∂(atomsMeasure p k)) = 0 := by
    intro i j hij
    let g0 : (Fin k → Fin p → ℝ) → (Fin p → ℝ) × (Fin p → ℝ) := fun D => (D i, D j)
    have hmp : MeasurePreserving g0 (atomsMeasure p k) ((sphereMeasure p).prod (sphereMeasure p)) := by
      have hmeas : Measurable g0 := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      refine ⟨hmeas, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
      rw [Measure.map_apply hmeas (hA.prod hB)]
      let t : Fin k → Set (Fin p → ℝ) := fun r =>
        if r = i then A else if r = j then B else Set.univ
      have hpre : g0 ⁻¹' (A ×ˢ B) = Set.univ.pi t := by
        ext D
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, g0, t]
        constructor
        · rintro ⟨hiA, hjB⟩ r
          by_cases hri : r = i
          · subst hri; simpa using hiA
          · by_cases hrj : r = j
            · subst hrj; simp [hri, hjB]
            · simp [hri, hrj]
        · intro hD
          refine ⟨by simpa using hD i, by simpa [hij.symm] using hD j⟩
      rw [hpre, atomsMeasure, Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, ← mul_assoc]
      have hrest : (∏ r ∈ (Finset.univ.erase i).erase j, sphereMeasure p (t r)) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [t, hri, hrj, measure_univ]
      rw [hrest, mul_one]; simp [t, hij.symm]
    have hprod := hY_int.mul_prod hY_int
    have hmap := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hprod.aestronglyMeasurable)
    rw [hmp.map_eq, integral_prod_mul, hY_mean, mul_zero] at hmap
    exact hmap.symm
  have hdiag : ∀ i : Fin k,
      (∫ D : Fin k → Fin p → ℝ, (Y (D i)) ^ 2 ∂(atomsMeasure p k)) =
        ∫ d, (Y d) ^ 2 ∂(sphereMeasure p) := by
    intro i
    have hmp := atomsMeasure_coord_law (p := p) (k := k) i
    have hmap := integral_map (μ := atomsMeasure p k) (f := fun d => (Y d) ^ 2)
      hmp.measurable.aemeasurable (hY_meas.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hY_atoms_bd : ∀ i : Fin k, ∀ᵐ D : Fin k → Fin p → ℝ ∂(atomsMeasure p k),
      |Y (D i)| ≤ M + |μ| := by
    intro i
    have hmp := atomsMeasure_coord_law (p := p) (k := k) i
    exact hmp.quasiMeasurePreserving.ae hY_bd
  have hpair_int : ∀ i j : Fin k,
      Integrable (fun D : Fin k → Fin p → ℝ => Y (D i) * Y (D j)) (atomsMeasure p k) := by
    intro i j
    refine (integrable_const ((M + |μ|) ^ 2)).mono'
      ((hY_meas.comp (measurable_pi_apply i)).mul (hY_meas.comp (measurable_pi_apply j))).aestronglyMeasurable ?_
    filter_upwards [hY_atoms_bd i, hY_atoms_bd j] with D hi hj
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  have hvar_sum :
      (∫ D : Fin k → Fin p → ℝ, (∑ i : Fin k, Y (D i)) ^ 2 ∂(atomsMeasure p k)) ≤ (k : ℝ) * v := by
    have hexp : ∀ D : Fin k → Fin p → ℝ, (∑ i : Fin k, Y (D i)) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, Y (D i) * Y (D j) := fun D => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j]
    have hinner : ∀ i : Fin k,
        (∫ D : Fin k → Fin p → ℝ, ∑ j : Fin k, Y (D i) * Y (D j) ∂(atomsMeasure p k)) =
          ∫ d, (Y d) ^ 2 ∂(sphereMeasure p) := by
      intro i
      rw [integral_finsetSum _ fun j _ => hpair_int i j, Finset.sum_eq_single i]
      · simpa [sq] using hdiag i
      · intro j _ hji; exact hpair i j (Ne.symm hji)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)
  have hint_sq : Integrable (fun D : Fin k → Fin p → ℝ => (∑ i : Fin k, Y (D i)) ^ 2)
      (atomsMeasure p k) := by
    have hexp : (fun D : Fin k → Fin p → ℝ => (∑ i : Fin k, Y (D i)) ^ 2) =
        fun D => ∑ i : Fin k, ∑ j : Fin k, Y (D i) * Y (D j) := by
      funext D; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := atomsMeasure p k)
    (f := fun D : Fin k → Fin p → ℝ => (∑ i : Fin k, Y (D i)) ^ 2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint_sq ((ε * (k : ℝ)) ^ 2)
  have hsub : {D : Fin k → Fin p → ℝ | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|} ⊆
      {D : Fin k → Fin p → ℝ | (ε * (k : ℝ)) ^ 2 ≤ (∑ i : Fin k, Y (D i)) ^ 2} := by
    intro D hD
    have hD' : ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ| := hD
    have hsum : ∑ i : Fin k, Y (D i) = (k : ℝ) * ((∑ i : Fin k, X (D i)) / (k : ℝ) - μ) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hkR]
    change (ε * (k : ℝ)) ^ 2 ≤ (∑ i : Fin k, Y (D i)) ^ 2
    rw [hsum, ← sq_abs ((k : ℝ) * ((∑ i : Fin k, X (D i)) / (k : ℝ) - μ)), abs_mul, abs_of_pos hkR]
    have hlt : ε * (k : ℝ) < (k : ℝ) * |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ| := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (le_of_lt hlt) 2
  have hle : (ε * (k : ℝ)) ^ 2 *
      (atomsMeasure p k {D | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|}).toReal ≤ (k : ℝ) * v := by
    calc (ε * (k : ℝ)) ^ 2 *
            (atomsMeasure p k {D | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|}).toReal
        ≤ (ε * (k : ℝ)) ^ 2 *
            (atomsMeasure p k {D | (ε * (k : ℝ)) ^ 2 ≤ (∑ i : Fin k, Y (D i)) ^ 2}).toReal :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
            (sq_nonneg _)
      _ ≤ ∫ D, (∑ i : Fin k, Y (D i)) ^ 2 ∂(atomsMeasure p k) := hmarkov
      _ ≤ (k : ℝ) * v := hvar_sum
  have htoReal : (atomsMeasure p k {D | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|}).toReal ≤
      v / (ε ^ 2 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hpos : 0 < (ε * (k : ℝ)) ^ 2 := by positivity
    have h1 : (atomsMeasure p k {D | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|}).toReal ≤
        ((k : ℝ) * v) / ((ε * (k : ℝ)) ^ 2) := (le_div_iff₀' hpos).mpr hle
    have h2 : ((k : ℝ) * v) / ((ε * (k : ℝ)) ^ 2) = v / (ε ^ 2 * (k : ℝ)) := by
      field_simp [ne_of_gt hε, ne_of_gt hkR]
    rw [← le_div_iff₀ (by positivity), ← h2]
    exact h1
  calc atomsMeasure p k {D | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|}
      = ENNReal.ofReal (atomsMeasure p k {D | ε < |(∑ i : Fin k, X (D i)) / (k : ℝ) - μ|}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (v / (ε ^ 2 * (k : ℝ))) := ENNReal.ofReal_le_ofReal htoReal

/-- **Lemma 3.2, Part 2 (Empirical Covariance Concentration):**
    With probability at least `1 - 68000 / k`, `|c̄| ≤ 0.005` and
    `Cov̂(w(c), c) = (1/k) ∑ (w_i - w̄) c_i ≥ 0.020`. -/

lemma integral_abs_mul_le_sqrt_mul_sqrt {p : ℕ} {X Y : (Fin p → ℝ) → ℝ}
    (hX2 : Integrable (fun d => (X d) ^ 2) (sphereMeasure p))
    (hY2 : Integrable (fun d => (Y d) ^ 2) (sphereMeasure p))
    (hXY : Integrable (fun d => X d * Y d) (sphereMeasure p)) :
    |∫ d, X d * Y d ∂(sphereMeasure p)| ≤
      Real.sqrt (∫ d, (X d) ^ 2 ∂(sphereMeasure p)) *
      Real.sqrt (∫ d, (Y d) ^ 2 ∂(sphereMeasure p)) := by
  let A := ∫ d, (X d) ^ 2 ∂(sphereMeasure p)
  let B := ∫ d, X d * Y d ∂(sphereMeasure p)
  let C := ∫ d, (Y d) ^ 2 ∂(sphereMeasure p)
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have h1 : 0 ≤ ∫ d, (t * X d + Y d) ^ 2 ∂(sphereMeasure p) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : ∀ d, (t * X d + Y d) ^ 2 = t ^ 2 * (X d) ^ 2 + 2 * t * (X d * Y d) + (Y d) ^ 2 :=
      fun d => by ring
    simp_rw [hexp] at h1
    have h12 : Integrable (fun d => t ^ 2 * (X d) ^ 2 + 2 * t * (X d * Y d)) (sphereMeasure p) :=
      (hX2.const_mul (t ^ 2)).add (hXY.const_mul (2 * t))
    rw [integral_add h12 hY2, integral_add (hX2.const_mul (t ^ 2)) (hXY.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h1
    dsimp only [A, B, C]; linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by
        have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
      have hB0 : B = 0 := by
        by_contra hB
        have hneg := h0 (-(C + 1) / (2 * B))
        have hcalc : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hB]; ring
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (-B / A)
      have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
        field_simp [hA0]; ring
      rw [hcalc] at hmin
      have : B ^ 2 / A ≤ C := by linarith
      exact (div_le_iff₀ hApos).mp this |>.trans_eq (mul_comm C A)
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdisc

/-! ## 1. Auxiliary Measurability, Continuity, and Elementary Analytic Bounds -/

lemma opNorm_of_continuous (p : ℕ) : Continuous (fun G : Fin p → Fin p → ℝ => opNorm (Matrix.of G)) := by
  by_cases hp : p = 0
  · subst hp
    have h0 : (fun G : Fin 0 → Fin 0 → ℝ => opNorm (Matrix.of G)) = fun _ => 0 := by
      funext G; unfold opNorm
      have hempty : {r : ℝ | ∃ v ∈ unitSphere 0, r = euclidNorm ((Matrix.of G).mulVec v)} = ∅ := by
        ext r; simp [unitSphere, euclidNorm, euclidNormSq]
      rw [hempty, Real.sSup_empty]
    rw [h0]; exact continuous_const
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    rw [Metric.continuous_iff]
    intro A ε hε
    let δ : ℝ := ε / (p : ℝ)
    have hδ : 0 < δ := div_pos hε (Nat.cast_pos.mpr hp0)
    refine ⟨δ, hδ, fun B hBA => ?_⟩
    rw [Real.dist_eq]
    have hsub := opNorm_sub_ge_abs_sub hp0 (Matrix.of B) (Matrix.of A)
    have hle := opNorm_le_sqrt_frobNormSq hp0 (Matrix.of B - Matrix.of A)
    have hfrob : frobNormSq (Matrix.of B - Matrix.of A) < ε ^ 2 := by
      rw [frobNormSq_eq_sum]
      have hentry : ∀ r s : Fin p, ((Matrix.of B - Matrix.of A) r s) ^ 2 < δ ^ 2 := by
        intro r s
        have hd1 : dist (B r s) (A r s) < δ :=
          lt_of_le_of_lt ((dist_le_pi_dist (B r) (A r) s).trans (dist_le_pi_dist B A r)) hBA
        rw [Real.dist_eq] at hd1
        have hba : (Matrix.of B - Matrix.of A) r s = B r s - A r s := rfl
        rw [hba, ← sq_abs]
        nlinarith [abs_nonneg (B r s - A r s)]
      calc ∑ r : Fin p, ∑ s : Fin p, ((Matrix.of B - Matrix.of A) r s) ^ 2
          < ∑ _r : Fin p, ∑ _s : Fin p, δ ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp0⟩, Finset.mem_univ _⟩ fun r _ => ?_
            exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp0⟩, Finset.mem_univ _⟩ fun s _ => hentry r s
        _ = (p : ℝ) ^ 2 * δ ^ 2 := by simp [sq]; ring
        _ = ε ^ 2 := by dsimp only [δ]; field_simp [show (p : ℝ) ≠ 0 by positivity]
    have hsqrt : Real.sqrt (frobNormSq (Matrix.of B - Matrix.of A)) < ε := by
      calc Real.sqrt (frobNormSq (Matrix.of B - Matrix.of A)) < Real.sqrt (ε ^ 2) :=
            Real.sqrt_lt_sqrt (frobNormSq_nonneg _) hfrob
        _ = ε := Real.sqrt_sq (le_of_lt hε)
    linarith

lemma opNorm_continuous (p : ℕ) : Continuous (opNorm (p := p)) :=
  opNorm_of_continuous p

lemma lambdaMin_of_continuous (p : ℕ) :
    Continuous (fun G : Fin p → Fin p → ℝ => lambdaMin (Matrix.of G)) := by
  by_cases hp : p = 0
  · subst hp
    have h0 : (fun G : Fin 0 → Fin 0 → ℝ => lambdaMin (Matrix.of G)) = fun _ => 0 := by
      funext G; unfold lambdaMin
      have hempty : {r : ℝ | ∃ v ∈ unitSphere 0, r = v ⬝ᵥ (Matrix.of G).mulVec v} = ∅ := by
        ext r; simp [unitSphere, euclidNorm, euclidNormSq]
      rw [hempty, Real.sInf_empty]
    rw [h0]; exact continuous_const
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    rw [Metric.continuous_iff]
    intro A ε hε
    have hop_cont := Metric.continuous_iff.mp (opNorm_of_continuous p) 0 ε hε
    obtain ⟨δ, hδ, hball⟩ := hop_cont
    refine ⟨δ, hδ, fun B hBA => ?_⟩
    rw [Real.dist_eq]
    have hdiff_lt : opNorm (Matrix.of B - Matrix.of A) < ε := by
      have hd : dist (B - A) 0 < δ := by rwa [dist_zero_right, ← dist_eq_norm]
      have h := hball (B - A) hd
      have hop0 : opNorm (Matrix.of (0 : Fin p → Fin p → ℝ)) = 0 := by
        unfold opNorm
        have h0M : Matrix.of (0 : Fin p → Fin p → ℝ) = 0 := rfl
        rw [h0M]
        have hset : {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm ((0 : Matrix (Fin p) (Fin p) ℝ).mulVec v)} = {0} := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.zero_mulVec]
          have h0 : euclidNorm (0 : Fin p → ℝ) = 0 := euclidNorm_eq_zero.mpr rfl
          rw [h0]
          exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨Pi.single ⟨0, hp0⟩ 1, piSingle_one_mem_unitSphere _, hr⟩⟩
        rw [hset, csSup_singleton]
      rw [Real.dist_eq, hop0, sub_zero, abs_of_nonneg (opNorm_nonneg _)] at h
      exact h
    have h1 := lambdaMin_sub_opNorm_ge hp0 (Matrix.of B) (Matrix.of A)
    have h2 := lambdaMin_sub_opNorm_ge hp0 (Matrix.of A) (Matrix.of B)
    have hsym : opNorm (Matrix.of A - Matrix.of B) = opNorm (Matrix.of B - Matrix.of A) := by
      rw [show Matrix.of A - Matrix.of B = -(Matrix.of B - Matrix.of A) by abel, opNorm_neg hp0]
    rw [hsym] at h2
    rw [abs_lt]; constructor <;> linarith

lemma lambdaMin_continuous (p : ℕ) : Continuous (lambdaMin (p := p)) :=
  lambdaMin_of_continuous p

lemma sigmaG_of_continuous (p : ℕ) :
    Continuous (fun G : Fin p → Fin p → ℝ => sigmaG (Matrix.of G)) := by
  have hsym : Continuous (fun G : Fin p → Fin p → ℝ => fun r s : Fin p => (symPart (Matrix.of G)) r s) :=
    continuous_pi fun r => continuous_pi fun s => by
      have heq : (fun G : Fin p → Fin p → ℝ => (symPart (Matrix.of G)) r s) =
          fun G => ((1 : ℝ) / 2) * (G r s + G s r) := funext fun G => by
        simp [symPart]
      rw [heq]
      have h1 : Continuous (fun G : Fin p → Fin p → ℝ => G r s) :=
        (continuous_apply s).comp (continuous_apply r)
      have h2 : Continuous (fun G : Fin p → Fin p → ℝ => G s r) :=
        (continuous_apply r).comp (continuous_apply s)
      exact continuous_const.mul (h1.add h2)
  have htr : Continuous (fun G : Fin p → Fin p → ℝ => (Matrix.of G).trace) := by
    have heq : (fun G : Fin p → Fin p → ℝ => (Matrix.of G).trace) =
        fun G => ∑ r : Fin p, G r r := rfl
    rw [heq]
    exact continuous_finsetSum _ fun r _ => (continuous_apply r).comp (continuous_apply r)
  have htf_ent : ∀ r s : Fin p, Continuous (fun G : Fin p → Fin p → ℝ => traceFreePart (Matrix.of G) r s) := by
    intro r s
    have heq : (fun G : Fin p → Fin p → ℝ => traceFreePart (Matrix.of G) r s) =
        fun G => symPart (Matrix.of G) r s - ((Matrix.of G).trace / (p : ℝ)) * (1 : Matrix (Fin p) (Fin p) ℝ) r s :=
      funext fun G => by simp [traceFreePart]
    rw [heq]
    exact ((continuous_apply s).comp ((continuous_apply r).comp hsym)).sub
      ((htr.div_const (p : ℝ)).mul continuous_const)
  have hfrob : Continuous (fun G : Fin p → Fin p → ℝ => frobNormSq (traceFreePart (Matrix.of G))) := by
    have heq : (fun G : Fin p → Fin p → ℝ => frobNormSq (traceFreePart (Matrix.of G))) =
        fun G => ∑ r : Fin p, ∑ s : Fin p, (traceFreePart (Matrix.of G) r s) ^ 2 :=
      funext fun G => frobNormSq_eq_sum _
    rw [heq]
    exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => (htf_ent r s).pow 2
  unfold sigmaG
  exact Real.continuous_sqrt.comp (continuous_const.mul hfrob)

lemma normG_of_measurable (p : ℕ) :
    Measurable (fun G : Fin p → Fin p → ℝ => Matrix.of.symm (normG (Matrix.of G))) := by
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun s => ?_
  have heq : (fun G : Fin p → Fin p → ℝ => Matrix.of.symm (normG (Matrix.of G)) r s) =
      fun G => (sigmaG (Matrix.of G))⁻¹ *
        (((1 : ℝ) / 2) * (G r s + G s r) -
          ((∑ t : Fin p, G t t) / (p : ℝ)) * (1 : Matrix (Fin p) (Fin p) ℝ) r s) :=
    funext fun G => by simp [normG, traceFreePart, symPart, Matrix.trace, Matrix.diag]; left; ring
  rw [heq]
  have htr : Continuous (fun G : Fin p → Fin p → ℝ => ∑ t : Fin p, G t t) :=
    continuous_finsetSum _ fun t _ => (continuous_apply t).comp (continuous_apply t)
  have h1 : Continuous (fun G : Fin p → Fin p → ℝ => G r s) :=
    (continuous_apply s).comp (continuous_apply r)
  have h2 : Continuous (fun G : Fin p → Fin p → ℝ => G s r) :=
    (continuous_apply r).comp (continuous_apply s)
  have hsym : Continuous (fun G : Fin p → Fin p → ℝ => ((1 : ℝ) / 2) * (G r s + G s r)) :=
    continuous_const.mul (h1.add h2)
  exact ((sigmaG_of_continuous p).measurable.inv).mul
    (hsym.sub ((htr.div_const (p : ℝ)).mul continuous_const)).measurable

/-- Reusable measurability lemma for the witness-strict joint good set over any measurable
    matrix-valued map `Gfun : β → (Fin p → Fin p → ℝ)`. -/


lemma measure_prod_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν]
    {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  have hmp : MeasurePreserving (Prod.map id g) (μ.prod ν) (μ.prod (ν.map g)) :=
    (MeasurePreserving.id μ).prod ⟨hg, rfl⟩
  exact hmp.map_eq.symm

/-- Elementary linear upper bound on `Real.log`: for `a > 0` and `x > 0`,
    `log x ≤ log a + x / a - 1`. -/
lemma log_le_log_add_div_sub_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ Real.log a + x / a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt ha)] at h
  linarith

/-- Elementary polynomial lower bound on `Real.exp`: for `x ≥ 0` and `n : ℕ`,
    `x^n / n! ≤ exp x`. -/
lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hle : x ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact hle.trans h

lemma inv_add_ge_half_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (a⁻¹ / 2) (b⁻¹ / 2) ≤ (a + b)⁻¹ := by
  rcases le_total a b with hab | hba
  · have hmin : min (a⁻¹ / 2) (b⁻¹ / 2) ≤ b⁻¹ / 2 := min_le_right _ _
    have hle : b⁻¹ / 2 ≤ (a + b)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    exact hmin.trans hle
  · have hmin : min (a⁻¹ / 2) (b⁻¹ / 2) ≤ a⁻¹ / 2 := min_le_left _ _
    have hle : a⁻¹ / 2 ≤ (a + b)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    exact hmin.trans hle


/-- Row projection `H ↦ H a` is measure-preserving from `gaussMatMeasure p` to `stdGauss p`. -/
lemma gaussMatMeasure_row_law {p : ℕ} (a : Fin p) :
    MeasurePreserving (fun H : Fin p → Fin p → ℝ => H a) (gaussMatMeasure p) (stdGauss p) :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin p => stdGauss p) a

/-- Distinct rows `(H a, H b)` (`a ≠ b`) under `gaussMatMeasure p` have product law
    `(stdGauss p).prod (stdGauss p)`. -/
lemma gaussMatMeasure_pair_row_law {p : ℕ} {a b : Fin p} (hab : a ≠ b) :
    MeasurePreserving (fun H : Fin p → Fin p → ℝ => (H a, H b))
      (gaussMatMeasure p) ((stdGauss p).prod (stdGauss p)) := by
  have hmeas : Measurable (fun H : Fin p → Fin p → ℝ => (H a, H b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  refine ⟨hmeas, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
  rw [Measure.map_apply hmeas (hA.prod hB)]
  let t : Fin p → Set (Fin p → ℝ) := fun r => if r = a then A else if r = b then B else Set.univ
  have hpre : (fun H : Fin p → Fin p → ℝ => (H a, H b)) ⁻¹' (A ×ˢ B) = Set.univ.pi t := by
    ext H
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, t]
    constructor
    · rintro ⟨haA, hbB⟩ r
      by_cases hra : r = a
      · subst hra; simpa using haA
      · by_cases hrb : r = b
        · subst hrb; simp [hra, hbB]
        · simp [hra, hrb]
    · intro hH
      exact ⟨by simpa using hH a, by simpa [hab.symm] using hH b⟩
  rw [hpre, gaussMatMeasure, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem, ← mul_assoc]
  have hrest : (∏ r ∈ (Finset.univ.erase a).erase b, stdGauss p (t r)) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
    have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [t, hra, hrb, measure_univ]
  rw [hrest, mul_one]; simp [t, hab.symm]

/-- Integrating out a single row `a` under `gaussMatMeasure p` via `piFinSuccAbove` Fubini. -/
lemma gaussMatMeasure_integrate_row {p : ℕ} (a : Fin p)
    {F : (Fin p → Fin p → ℝ) → ℝ} (hF : Integrable F (gaussMatMeasure p)) :
    (∫ H : Fin p → Fin p → ℝ, F H ∂(gaussMatMeasure p)) =
      ∫ H : Fin p → Fin p → ℝ,
        (∫ g : Fin p → ℝ, F (Function.update H a g) ∂(stdGauss p)) ∂(gaussMatMeasure p) := by
  cases p with
  | zero => exact Fin.elim0 a
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) a
    have hmp : MeasurePreserving e.symm
        ((stdGauss (n + 1)).prod (Measure.pi fun _ : Fin n => stdGauss (n + 1)))
        (gaussMatMeasure (n + 1)) := by
      unfold gaussMatMeasure
      exact (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => stdGauss (n + 1)) a).symm
    have hF' : Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) =>
        F (e.symm q)) ((stdGauss (n + 1)).prod (Measure.pi fun _ : Fin n => stdGauss (n + 1))) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
    have hupd : ∀ (x g : Fin (n + 1) → ℝ) (y : Fin n → Fin (n + 1) → ℝ),
        Function.update (e.symm (x, y)) a g = e.symm (g, y) := by
      intro x g y
      ext i j
      by_cases hia : i = a
      · subst hia; simp [e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hia
        simp [e, hia]
    rw [← hmp.integral_comp e.symm.measurableEmbedding, integral_prod_symm _ hF']
    symm
    rw [← hmp.integral_comp e.symm.measurableEmbedding]
    have hinner : (fun q : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) =>
        ∫ g : Fin (n + 1) → ℝ, F (Function.update (e.symm q) a g) ∂(stdGauss (n + 1))) =
        fun q => (1 : ℝ) * ∫ g : Fin (n + 1) → ℝ, F (e.symm (g, q.2)) ∂(stdGauss (n + 1)) := by
      funext ⟨x, y⟩
      rw [one_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only; rw [hupd x g y]
    rw [hinner, integral_prod_mul (f := fun _ : Fin (n + 1) → ℝ => (1 : ℝ))
      (g := fun y : Fin n → Fin (n + 1) → ℝ =>
        ∫ g : Fin (n + 1) → ℝ, F (e.symm (g, y)) ∂(stdGauss (n + 1)))]
    simp [Measure.real, measure_univ]

/-- For any fixed `u : Fin p → ℝ`, `u ⬝ᵥ g` under `g ~ stdGauss p` has second moment `‖u‖₂²`,
    fourth moment `3 ‖u‖₂⁴`, and exponential MGF `exp((1/4) (u ⬝ᵥ g)²)` = `√2` when `‖u‖₂ = 1`. -/
lemma stdGauss_dotProduct_moments {p : ℕ} (u : Fin p → ℝ) :
    (∫ g : Fin p → ℝ, (u ⬝ᵥ g) ^ 2 ∂(stdGauss p)) = euclidNormSq u ∧
    (∫ g : Fin p → ℝ, (u ⬝ᵥ g) ^ 4 ∂(stdGauss p)) = 3 * (euclidNormSq u) ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp [euclidNormSq]
  · have hp0 : 0 < p := by
      by_contra h0
      have hpz : p = 0 := by omega
      subst hpz
      exact hu (funext fun i => Fin.elim0 i)
    let v := unitNormalize u
    have hv : v ∈ unitSphere p := unitNormalize_mem_unitSphere hp0 u
    obtain ⟨O, hO1, hOv⟩ := exists_orth_mulVec_piSingle hp0 hv
    have hu_eq : u = euclidNorm u • v := by
      dsimp only [v]
      rw [unitNormalize_of_ne_zero hu, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (euclidNorm_pos_of_ne_zero hu)), one_smul]
    have hrot : ∀ m : ℕ, (∫ g : Fin p → ℝ, (u ⬝ᵥ g) ^ (2 * m) ∂(stdGauss p)) =
        (euclidNormSq u) ^ m * (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) := by
      intro m
      rw [← stdGauss_integral_comp_orth hO1]
      have hdot : ∀ g : Fin p → ℝ, u ⬝ᵥ O.mulVec g = euclidNorm u * g ⟨0, hp0⟩ := by
        intro g
        conv_lhs => rw [hu_eq]
        rw [smul_dotProduct, smul_eq_mul]
        congr 1
        calc v ⬝ᵥ O.mulVec g = (v ᵥ* O) ⬝ᵥ g := Matrix.dotProduct_mulVec _ _ _
          _ = Oᵀ.mulVec v ⬝ᵥ g := by rw [Matrix.mulVec_transpose]
          _ = Pi.single ⟨0, hp0⟩ (1 : ℝ) ⬝ᵥ g := by
              have hOv' : Oᵀ.mulVec v = Pi.single ⟨0, hp0⟩ 1 := by
                rw [← hOv, Matrix.mulVec_mulVec, hO1, Matrix.one_mulVec]
              rw [hOv']
          _ = g ⟨0, hp0⟩ := by
              simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hdot, mul_pow, integral_const_mul]
      rw [pow_mul, euclidNorm_sq]
      congr 1
      have hmp := stdGauss_coord_law (p := p) ⟨0, hp0⟩
      rw [← hmp.map_eq]
      symm
      exact integral_map (measurable_pi_apply (⟨0, hp0⟩ : Fin p)).aemeasurable
        (continuous_pow (2 * m)).aestronglyMeasurable
    have h2 := hrot 1
    have h4 := hrot 2
    have hm2 := gaussianReal_even_moment 1
    have hm4 := gaussianReal_even_moment 2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one] at hm2 hm4
    norm_num at hm2 hm4
    rw [hm2, pow_one, mul_one] at h2
    rw [hm4] at h4
    exact ⟨by simpa using h2, by simpa [mul_comm] using h4⟩

lemma stdGauss_integrable_euclidNormSq_pow {p : ℕ} (m : ℕ) :
    Integrable (fun g : Fin p → ℝ => (euclidNormSq g) ^ m) (stdGauss p) := by
  have h1 : Integrable (fun g : Fin p → ℝ => (euclidNormSq g) ^ m *
      Real.exp (-(1 / 2 : ℝ) * euclidNormSq g)) volume :=
    integrable_euclidNormSq_pow_mul_exp m (by norm_num)
  rw [stdGauss_eq_withDensity,
    integrable_withDensity_iff (stdGaussPDF_continuous p).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun g : Fin p → ℝ => (euclidNormSq g) ^ m * (ENNReal.ofReal (stdGaussPDF p g)).toReal) =
      fun g => (Real.sqrt (2 * Real.pi))⁻¹ ^ p * ((euclidNormSq g) ^ m *
        Real.exp (-(1 / 2 : ℝ) * euclidNormSq g)) := by
    funext g
    rw [ENNReal.toReal_ofReal (stdGaussPDF_nonneg p g), stdGaussPDF_eq_exp,
      show -euclidNormSq g / 2 = -(1 / 2 : ℝ) * euclidNormSq g by ring]
    ring
  rw [hrew]
  exact h1.const_mul _

lemma stdGauss_integrable_dotProduct_pow {p : ℕ} (u : Fin p → ℝ) (m : ℕ) :
    Integrable (fun g : Fin p → ℝ => (u ⬝ᵥ g) ^ (2 * m)) (stdGauss p) := by
  refine ((stdGauss_integrable_euclidNormSq_pow (p := p) m).const_mul ((euclidNormSq u) ^ m)).mono'
    ((continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).pow (2 * m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity)]
  have hcs := abs_dotProduct_le_euclidNorm_mul u g
  have hsq : (u ⬝ᵥ g) ^ 2 ≤ euclidNormSq u * euclidNormSq g := by
    rw [← sq_abs, ← euclidNorm_sq u, ← euclidNorm_sq g, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hsq m

/-! ## 1. Gaussian Matrix Tails (`gaussMatMeasure`) -/

/-- One-sided Gaussian tail for linear functionals `⟨A, G⟩` under `G ~ gaussMatMeasure p`. -/
lemma gaussMatMeasure_linear_upper_tail {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {s : ℝ} (hs : 0 < s) (hA : frobNormSq A = s ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    gaussMatMeasure p {G : Fin p → Fin p → ℝ | t * s ≤ frobInner A (Matrix.of G)} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [prob_le_one]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let lam : ℝ := t / s
    have hlam_pos : 0 < lam := div_pos ht_pos hs
    have hmgf :
        (∫⁻ G : Fin p → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (lam * frobInner A (Matrix.of G))) ∂(gaussMatMeasure p)) =
        ENNReal.ofReal (Real.exp (lam ^ 2 * s ^ 2 / 2)) := by
      have hrew : ∀ G : Fin p → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (lam * frobInner A (Matrix.of G))) =
          ∏ a : Fin p, ∏ b : Fin p, ENNReal.ofReal (Real.exp ((lam * A a b) * G a b)) := by
        intro G
        rw [frobInner_eq_sum, Finset.mul_sum]
        simp only [Matrix.of_apply]
        have h1 : ∀ a : Fin p, lam * ∑ b : Fin p, A a b * G a b =
            ∑ b : Fin p, (lam * A a b) * G a b := fun a => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        have h1' : (∑ a : Fin p, lam * ∑ b : Fin p, A a b * G a b) =
            ∑ a : Fin p, ∑ b : Fin p, (lam * A a b) * G a b :=
          Finset.sum_congr rfl fun a _ => h1 a
        rw [h1', Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      simp_rw [hrew]
      unfold gaussMatMeasure
      rw [lintegral_fin_prod_eq_prod
        (f := fun (a : Fin p) (g : Fin p → ℝ) => ∏ b : Fin p, ENNReal.ofReal (Real.exp ((lam * A a b) * g b)))
        (fun a => Finset.measurable_prod _ fun b _ => by
          have hc : Continuous (fun g : Fin p → ℝ => (lam * A a b) * g b) :=
            continuous_const.mul (continuous_apply b)
          exact (Real.continuous_exp.comp hc).measurable.ennreal_ofReal)]
      have hrow : ∀ a : Fin p,
          (∫⁻ g : Fin p → ℝ, ∏ b : Fin p, ENNReal.ofReal (Real.exp ((lam * A a b) * g b)) ∂(stdGauss p)) =
          ∏ b : Fin p, ENNReal.ofReal (Real.exp ((lam * A a b) ^ 2 / 2)) := by
        intro a
        unfold stdGauss
        rw [lintegral_fin_prod_eq_prod
          (f := fun b x => ENNReal.ofReal (Real.exp ((lam * A a b) * x)))
          (fun b => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal)]
        refine Finset.prod_congr rfl fun b _ => ?_
        have hint : Integrable (fun x : ℝ => Real.exp ((lam * A a b) * x)) (gaussianReal 0 1) := by
          refine integrable_gaussianReal_of_volume
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable ?_
          have hvol := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
          let c := lam * A a b
          have hshift : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (x - c) ^ 2)) volume :=
            hvol.comp_sub_right c
          have heq : (fun x : ℝ => stdGaussPDF1 x * Real.exp (c * x)) =
              fun x => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (c ^ 2 / 2)) *
                Real.exp (-(1 / 2 : ℝ) * (x - c) ^ 2) := by
            funext x; unfold stdGaussPDF1
            rw [mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add,
              mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add]
            congr 2; dsimp only [c]; ring
          dsimp only [c] at heq hshift
          rw [heq]; exact hshift.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
          gaussianReal_exp_linear_integral]
      simp_rw [hrow, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
      congr 1; congr 1
      have hsum_eq : ∑ a : Fin p, ∑ b : Fin p, (lam * A a b) ^ 2 / 2 =
          lam ^ 2 * (∑ a : Fin p, ∑ b : Fin p, (A a b) ^ 2) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum_eq, ← frobNormSq_eq_sum, hA]
    have hmeas : Measurable (fun G : Fin p → Fin p → ℝ =>
        ENNReal.ofReal (Real.exp (lam * frobInner A (Matrix.of G)))) := by
      have hc : Continuous (fun G : Fin p → Fin p → ℝ => frobInner A (Matrix.of G)) := by
        have heq : (fun G : Fin p → Fin p → ℝ => frobInner A (Matrix.of G)) =
            fun G => ∑ a : Fin p, ∑ b : Fin p, A a b * G a b :=
          funext fun G => frobInner_eq_sum A (Matrix.of G)
        rw [heq]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul ((continuous_apply b).comp (continuous_apply a))
      exact (Real.continuous_exp.comp (continuous_const.mul hc)).measurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussMatMeasure p) hmeas.aemeasurable
      (ENNReal.ofReal (Real.exp (t ^ 2)))
    have hsub : {G : Fin p → Fin p → ℝ | t * s ≤ frobInner A (Matrix.of G)} ⊆
        {G : Fin p → Fin p → ℝ | ENNReal.ofReal (Real.exp (t ^ 2)) ≤
          ENNReal.ofReal (Real.exp (lam * frobInner A (Matrix.of G)))} := by
      intro G hG
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1 : lam * (t * s) = t ^ 2 := by dsimp only [lam]; field_simp [ne_of_gt hs]
      have h2 := mul_le_mul_of_nonneg_left hG (le_of_lt hlam_pos)
      linarith
    have hle : ENNReal.ofReal (Real.exp (t ^ 2)) *
        gaussMatMeasure p {G | t * s ≤ frobInner A (Matrix.of G)} ≤
        ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
      have heq : lam ^ 2 * s ^ 2 / 2 = t ^ 2 / 2 := by dsimp only [lam]; field_simp [ne_of_gt hs]
      rw [heq] at hmgf
      exact (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans_eq hmgf)
    have hmul := mul_le_mul_right hle (ENNReal.ofReal (Real.exp (-(t ^ 2))))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add] at hmul
    have hsub_t : -(t ^ 2) + t ^ 2 / 2 = -(t ^ 2 / 2) := by ring
    rwa [hsub_t] at hmul

/-- Two-sided Gaussian tail for linear functionals `|⟨A, G⟩|` under `G ~ gaussMatMeasure p`. -/
lemma gaussMatMeasure_linear_abs_tail {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {s : ℝ} (hs : 0 < s) (hA : frobNormSq A = s ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    gaussMatMeasure p {G : Fin p → Fin p → ℝ | t * s ≤ |frobInner A (Matrix.of G)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
  have hneg_norm : frobNormSq (-A) = s ^ 2 := by
    rw [← hA, frobNormSq_eq_sum, frobNormSq_eq_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
  have h1 := gaussMatMeasure_linear_upper_tail A hs hA ht
  have h2 := gaussMatMeasure_linear_upper_tail (-A) hs hneg_norm ht
  have hsub : {G : Fin p → Fin p → ℝ | t * s ≤ |frobInner A (Matrix.of G)|} ⊆
      {G | t * s ≤ frobInner A (Matrix.of G)} ∪ {G | t * s ≤ frobInner (-A) (Matrix.of G)} := by
    intro G hG
    have hfneg : frobInner (-A) (Matrix.of G) = -frobInner A (Matrix.of G) := by
      rw [frobInner_eq_sum, frobInner_eq_sum]
      simp [Finset.sum_neg_distrib]
    rcases le_or_gt 0 (frobInner A (Matrix.of G)) with hnn | hlt
    · left; simpa [abs_of_nonneg hnn] using hG
    · right; rw [Set.mem_ofPred_eq, hfneg]; simpa [abs_of_neg hlt] using hG
  calc gaussMatMeasure p {G | t * s ≤ |frobInner A (Matrix.of G)|}
      ≤ gaussMatMeasure p ({G | t * s ≤ frobInner A (Matrix.of G)} ∪
          {G | t * s ≤ frobInner (-A) (Matrix.of G)}) := measure_mono hsub
    _ ≤ gaussMatMeasure p {G | t * s ≤ frobInner A (Matrix.of G)} +
          gaussMatMeasure p {G | t * s ≤ frobInner (-A) (Matrix.of G)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; congr 1; ring

/-- Trace tail for i.i.d. Gaussian `G`: `Pr(|Tr(G) / p| ≥ √(2 log p / p)) ≤ 2 / p`. -/
lemma gaussMatMeasure_trace_tail {p : ℕ} (hp : 2 ≤ p) :
    gaussMatMeasure p {G : Fin p → Fin p → ℝ |
      Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ |(Matrix.of G).trace / (p : ℝ)|} ≤
      ENNReal.ofReal (2 / (p : ℝ)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hfrob1 : frobNormSq (1 : Matrix (Fin p) (Fin p) ℝ) = (Real.sqrt (p : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hp_pos), frobNormSq_eq_sum]
    have hrow : ∀ a : Fin p, (∑ b : Fin p, ((1 : Matrix (Fin p) (Fin p) ℝ) a b) ^ 2) = 1 := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htail := gaussMatMeasure_linear_abs_tail (1 : Matrix (Fin p) (Fin p) ℝ)
    (Real.sqrt_pos.mpr hp_pos) hfrob1 (Real.sqrt_nonneg (2 * Real.log (p : ℝ)))
  have hsub : {G : Fin p → Fin p → ℝ |
        Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ |(Matrix.of G).trace / (p : ℝ)|} ⊆
      {G : Fin p → Fin p → ℝ |
        Real.sqrt (2 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) ≤
          |frobInner (1 : Matrix (Fin p) (Fin p) ℝ) (Matrix.of G)|} := by
    intro G hG
    rw [Set.mem_ofPred_eq, frobInner_one_left]
    have hG' : Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ |(Matrix.of G).trace| / (p : ℝ) := by
      simpa [abs_div, abs_of_pos hp_pos] using hG
    have hmul := (le_div_iff₀ hp_pos).mp hG'
    have hcalc : Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) =
        Real.sqrt (2 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_div (by positivity)]
      have hsq := Real.sq_sqrt (le_of_lt hp_pos)
      have hne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
      field_simp [hne]; rw [hsq]
    linarith
  refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [Real.sq_sqrt (by positivity), show -(2 * Real.log (p : ℝ) / 2) = -Real.log (p : ℝ) by ring,
    Real.exp_neg, Real.exp_log hp_pos, div_eq_mul_inv]

/-- Operator-norm tail for `symPart G` under `G ~ gaussMatMeasure p`:
    `Pr(‖G_sym‖_op ≥ 6 √p) ≤ 2 exp(-2.3 p)`. -/
lemma gaussMatMeasure_symPart_opNorm_tail {p : ℕ} (hp : 0 < p) :
    gaussMatMeasure p {G : Fin p → Fin p → ℝ | 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G))} ≤
      ENNReal.ofReal (2 * Real.exp (-2.3 * (p : ℝ))) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  obtain ⟨𝒩, h𝒩_sph, h𝒩_card, h𝒩_cov⟩ := exists_quarter_net hp
  have h1d : ∀ v ∈ unitSphere p,
      gaussMatMeasure p {G : Fin p → Fin p → ℝ |
        3 * Real.sqrt (p : ℝ) ≤ |v ⬝ᵥ (symPart (Matrix.of G)).mulVec v|} ≤
      ENNReal.ofReal (2 * Real.exp (-4.5 * (p : ℝ))) := by
    intro v hv
    have hfrob : frobNormSq (rankOneMat v) = (1 : ℝ) ^ 2 := by
      rw [frobNormSq_eq_sum, one_pow]
      have hcalc : ∑ a : Fin p, ∑ b : Fin p, (rankOneMat v a b) ^ 2 = (euclidNormSq v) ^ 2 := by
        unfold rankOneMat euclidNormSq
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by simp; ring
      rw [hcalc, mem_unitSphere_iff.mp hv, one_pow]
    have htail := gaussMatMeasure_linear_abs_tail (rankOneMat v) (by norm_num) hfrob
      (t := 3 * Real.sqrt (p : ℝ)) (by positivity)
    have hquad_eq : ∀ G : Fin p → Fin p → ℝ,
        v ⬝ᵥ (symPart (Matrix.of G)).mulVec v = frobInner (rankOneMat v) (Matrix.of G) := by
      intro G
      rw [← frobInner_rankOneMat, frobInner_symPart_left _ _ (rankOneMat_isHermitian v), frobInner_comm]
    simp_rw [hquad_eq, mul_one] at htail ⊢
    refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : -((3 * Real.sqrt (p : ℝ)) ^ 2 / 2) = -4.5 * (p : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hpR)]; ring
    rw [hexp]
  have hsub_net : {G : Fin p → Fin p → ℝ | 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G))} ⊆
      ⋃ v ∈ 𝒩, {G : Fin p → Fin p → ℝ | 3 * Real.sqrt (p : ℝ) ≤ |v ⬝ᵥ (symPart (Matrix.of G)).mulVec v|} := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hnot
    have hherm := symPart_isHermitian (Matrix.of G)
    obtain ⟨x, hx, hxeq⟩ := opNorm_isHermitian_attained hp hherm
    obtain ⟨v, hv, hxv⟩ := h𝒩_cov x hx
    have hEt : (symPart (Matrix.of G))ᵀ = symPart (Matrix.of G) := by
      simpa [Matrix.IsHermitian] using hherm
    have hdiff : x ⬝ᵥ (symPart (Matrix.of G)).mulVec x - v ⬝ᵥ (symPart (Matrix.of G)).mulVec v =
        (x - v) ⬝ᵥ (symPart (Matrix.of G)).mulVec (x + v) := by
      have hsym : x ⬝ᵥ (symPart (Matrix.of G)).mulVec v = v ⬝ᵥ (symPart (Matrix.of G)).mulVec x := by
        calc x ⬝ᵥ (symPart (Matrix.of G)).mulVec v
            = (x ᵥ* symPart (Matrix.of G)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
          _ = (symPart (Matrix.of G))ᵀ.mulVec x ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
          _ = (symPart (Matrix.of G)).mulVec x ⬝ᵥ v := by rw [hEt]
          _ = v ⬝ᵥ (symPart (Matrix.of G)).mulVec x := dotProduct_comm _ _
      rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct, hsym]; ring
    have hbd : |x ⬝ᵥ (symPart (Matrix.of G)).mulVec x - v ⬝ᵥ (symPart (Matrix.of G)).mulVec v| ≤
        (1 / 2 : ℝ) * opNorm (symPart (Matrix.of G)) := by
      rw [hdiff]
      have hcs := abs_dotProduct_le_euclidNorm_mul (x - v) ((symPart (Matrix.of G)).mulVec (x + v))
      have hop := euclidNorm_mulVec_le_opNorm (symPart (Matrix.of G)) (x + v)
      have hsum : euclidNorm (x + v) ≤ 2 := by
        calc euclidNorm (x + v) ≤ euclidNorm x + euclidNorm v := euclidNorm_add_le x v
          _ = 1 + 1 := by rw [hx, h𝒩_sph v hv]
          _ = 2 := by norm_num
      have hmul := le_trans hop (mul_le_mul_of_nonneg_left hsum (opNorm_nonneg _))
      calc |(x - v) ⬝ᵥ (symPart (Matrix.of G)).mulVec (x + v)|
          ≤ euclidNorm (x - v) * euclidNorm ((symPart (Matrix.of G)).mulVec (x + v)) := hcs
        _ ≤ (1 / 4 : ℝ) * (opNorm (symPart (Matrix.of G)) * 2) :=
            mul_le_mul hxv hmul (euclidNorm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) * opNorm (symPart (Matrix.of G)) := by ring
    have htri := abs_sub_abs_le_abs_sub (x ⬝ᵥ (symPart (Matrix.of G)).mulVec x)
      (v ⬝ᵥ (symPart (Matrix.of G)).mulVec v)
    have hlt := hnot v hv
    have hG' : 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G)) := hG
    linarith
  calc gaussMatMeasure p {G | 6 * Real.sqrt (p : ℝ) ≤ opNorm (symPart (Matrix.of G))}
      ≤ gaussMatMeasure p (⋃ v ∈ 𝒩, {G | 3 * Real.sqrt (p : ℝ) ≤ |v ⬝ᵥ (symPart (Matrix.of G)).mulVec v|}) :=
        measure_mono hsub_net
    _ ≤ ∑ v ∈ 𝒩, gaussMatMeasure p {G | 3 * Real.sqrt (p : ℝ) ≤ |v ⬝ᵥ (symPart (Matrix.of G)).mulVec v|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ 𝒩, ENNReal.ofReal (2 * Real.exp (-4.5 * (p : ℝ))) :=
        Finset.sum_le_sum fun v hv => h1d v (h𝒩_sph v hv)
    _ = (𝒩.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-4.5 * (p : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((9 : ℝ) ^ p) * ENNReal.ofReal (2 * Real.exp (-4.5 * (p : ℝ))) := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h𝒩_card)
    _ = ENNReal.ofReal ((9 : ℝ) ^ p * (2 * Real.exp (-4.5 * (p : ℝ)))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2.3 * (p : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (9 : ℝ) ^ p * (2 * Real.exp (-4.5 * (p : ℝ)))
            ≤ Real.exp (2.2 * (p : ℝ)) * (2 * Real.exp (-4.5 * (p : ℝ))) :=
              mul_le_mul_of_nonneg_right (nine_pow_le_exp_two_point_two p) (by positivity)
          _ = 2 * Real.exp (-2.3 * (p : ℝ)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Exact Chebyshev tail for `‖G_sym‖_F²` under `G ~ gaussMatMeasure p`:
    for `m = p(p + 1) / 2`, `Pr(|‖G_sym‖_F² - m| ≥ m / 4) ≤ 64 / (p(p + 1))`. -/
lemma gaussMatMeasure_symPart_frobNormSq_tail {p : ℕ} (hp : 1 ≤ p) :
    let m : ℝ := (p : ℝ) * ((p : ℝ) + 1) / 2
    gaussMatMeasure p {G : Fin p → Fin p → ℝ |
      m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|} ≤
      ENNReal.ofReal (64 / ((p : ℝ) * ((p : ℝ) + 1))) := by
  intro m
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  -- Helper: isolate one entry `(a, b)` cleanly without ae-measurability of `Integrable`:
  -- for continuous polynomially-bounded `F`, `∫ G, f (G a b) * h G = (∫ x, f x) * (∫ G, h G)` whenever `h` doesn't depend on `(a, b)`!
  have hentry_indep : ∀ (a b : Fin p) (f : ℝ → ℝ) (h : (Fin p → Fin p → ℝ) → ℝ),
      Integrable f (gaussianReal 0 1) →
      (∀ G x, h (Function.update G a (Function.update (G a) b x)) = h G) →
      Integrable (fun G => f (G a b) * h G) (gaussMatMeasure p) →
      Integrable h (gaussMatMeasure p) →
      (∫ G : Fin p → Fin p → ℝ, f (G a b) * h G ∂(gaussMatMeasure p)) =
        (∫ x : ℝ, f x ∂(gaussianReal 0 1)) * (∫ G : Fin p → Fin p → ℝ, h G ∂(gaussMatMeasure p)) := by
    intro a b f h hf hh_indep hfh hh
    -- Simply factor `Fin p → Fin p → ℝ` at row `a`, and inside `stdGauss p` at column `b`!
    cases p with
    | zero => exact Fin.elim0 a
    | succ n =>
      let eRow := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) a
      let eCol := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) b
      have hmpR : MeasurePreserving eRow.symm
          ((stdGauss (n + 1)).prod (Measure.pi fun _ : Fin n => stdGauss (n + 1)))
          (gaussMatMeasure (n + 1)) := by
        unfold gaussMatMeasure
        exact (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => stdGauss (n + 1)) a).symm
      have hmpC : MeasurePreserving eCol.symm
          ((gaussianReal 0 1).prod (stdGauss n)) (stdGauss (n + 1)) := by
        unfold stdGauss
        exact (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => gaussianReal 0 1) b).symm
      have hupd_eq : ∀ (x : ℝ) (y : Fin n → ℝ) (R : Fin n → Fin (n + 1) → ℝ),
          h (eRow.symm (eCol.symm (x, y), R)) = h (eRow.symm (eCol.symm (0, y), R)) := by
        intro x y R
        have hupd : eRow.symm (eCol.symm (0, y), R) =
            Function.update (eRow.symm (eCol.symm (x, y), R)) a
              (Function.update (eRow.symm (eCol.symm (x, y), R) a) b 0) := by
          ext i j
          by_cases hia : i = a
          · subst hia
            by_cases hjb : j = b
            · subst hjb; simp [eRow, eCol]
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjb
              simp [eRow, eCol, hjb]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hia
            simp [eRow, hia]
        rw [hupd, hh_indep]
      have hfh_row : Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) =>
          f (eRow.symm q a b) * h (eRow.symm q))
          ((stdGauss (n + 1)).prod (Measure.pi fun _ : Fin n => stdGauss (n + 1))) :=
        (hmpR.integrable_comp_emb eRow.symm.measurableEmbedding).mpr hfh
      have hh_row : Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) => h (eRow.symm q))
          ((stdGauss (n + 1)).prod (Measure.pi fun _ : Fin n => stdGauss (n + 1))) :=
        (hmpR.integrable_comp_emb eRow.symm.measurableEmbedding).mpr hh
      rw [← hmpR.integral_comp eRow.symm.measurableEmbedding,
        ← hmpR.integral_comp eRow.symm.measurableEmbedding,
        MeasureTheory.integral_prod_symm _ hfh_row, MeasureTheory.integral_prod_symm _ hh_row]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun R => ?_)
      dsimp only
      rw [← hmpC.integral_comp eCol.symm.measurableEmbedding,
        ← hmpC.integral_comp eCol.symm.measurableEmbedding]
      have hlhs : (fun p : ℝ × (Fin n → ℝ) => f (eRow.symm (eCol.symm p, R) a b) *
          h (eRow.symm (eCol.symm p, R))) =
          fun p => f p.1 * h (eRow.symm (eCol.symm (0, p.2), R)) := by
        funext ⟨x, y⟩
        have hab : eRow.symm (eCol.symm (x, y), R) a b = x := by dsimp only [eRow, eCol]; simp
        rw [hab, hupd_eq]
      have hrhs : (fun p : ℝ × (Fin n → ℝ) => h (eRow.symm (eCol.symm p, R))) =
          fun p => (1 : ℝ) * h (eRow.symm (eCol.symm (0, p.2), R)) := by
        funext ⟨x, y⟩; rw [one_mul, hupd_eq]
      rw [hlhs, hrhs,
        integral_prod_mul (f := f) (g := fun y => h (eRow.symm (eCol.symm (0, y), R))),
        integral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := fun y => h (eRow.symm (eCol.symm (0, y), R)))]
      simp [Measure.real, measure_univ]
  -- Express `frobNormSq (symPart G) - m = ∑_{a ≤ b} X_{a,b}(G)`
  let X : Fin p → Fin p → (Fin p → Fin p → ℝ) → ℝ := fun a b G =>
    if a = b then (G a a) ^ 2 - 1
    else if a < b then (G a b + G b a) ^ 2 / 2 - 1
    else 0
  have hsum_eq : ∀ G : Fin p → Fin p → ℝ,
      frobNormSq (symPart (Matrix.of G)) - m = ∑ a : Fin p, ∑ b : Fin p, X a b G := by
    intro G
    have hfrob_split : frobNormSq (symPart (Matrix.of G)) =
        ∑ a : Fin p, ∑ b : Fin p,
          (if a = b then (G a a) ^ 2 else if a < b then (G a b + G b a) ^ 2 / 2 else 0) := by
      rw [frobNormSq_eq_sum]
      have hsym : ∀ a b : Fin p, (symPart (Matrix.of G) a b) ^ 2 = (G a b + G b a) ^ 2 / 4 := fun a b => by
        simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.of_apply, smul_eq_mul]; ring
      simp_rw [hsym]
      have hsplit3 : ∀ a b : Fin p, (G a b + G b a) ^ 2 / 4 =
          (if a = b then (G a a) ^ 2 else 0) +
          (if a < b then (G a b + G b a) ^ 2 / 4 else 0) +
          (if b < a then (G a b + G b a) ^ 2 / 4 else 0) := by
        intro a b
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hne : a ≠ b := ne_of_lt hlt
          have hngt : ¬ b < a := not_lt.mpr (le_of_lt hlt)
          simp only [hne, hlt, hngt, ↓reduceIte]; ring
        · simp only [lt_self_iff_false, ite_true, ite_false]; ring
        · have hne : a ≠ b := ne_of_gt hgt
          have hnlt : ¬ a < b := not_lt.mpr (le_of_lt hgt)
          simp only [hne, hnlt, hgt, ↓reduceIte]; ring
      have hsplit_sum : (∑ a : Fin p, ∑ b : Fin p, (G a b + G b a) ^ 2 / 4) =
          ∑ a : Fin p, ∑ b : Fin p,
            ((if a = b then (G a a) ^ 2 else 0) +
             (if a < b then (G a b + G b a) ^ 2 / 4 else 0) +
             (if b < a then (G a b + G b a) ^ 2 / 4 else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit3 a b
      rw [hsplit_sum]
      simp only [Finset.sum_add_distrib]
      have hswap : (∑ a : Fin p, ∑ b : Fin p, if b < a then (G a b + G b a) ^ 2 / 4 else 0) =
          ∑ a : Fin p, ∑ b : Fin p, if a < b then (G a b + G b a) ^ 2 / 4 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : a < b <;> simp [h, add_comm]
      rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hlt : a < b
        · simp [hab, hlt]; ring
        · simp [hab, hlt]
    have hm_sum : m = ∑ a : Fin p, ∑ b : Fin p,
        (if a = b then (1 : ℝ) else if a < b then 1 else 0) := by
      have h2m : 2 * (∑ a : Fin p, ∑ b : Fin p, if a = b then (1 : ℝ) else if a < b then 1 else 0) =
          (p : ℝ) * ((p : ℝ) + 1) := by
        have hswap : (∑ a : Fin p, ∑ b : Fin p, if a < b then (1 : ℝ) else 0) =
            ∑ a : Fin p, ∑ b : Fin p, if b < a then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
        have htri : ∀ a b : Fin p,
            (if a = b then (1 : ℝ) else 0) + (if a < b then 1 else 0) + (if b < a then 1 else 0) = 1 := by
          intro a b
          rcases lt_trichotomy a b with h | rfl | h
          · simp [ne_of_lt h, h, not_lt.mpr (le_of_lt h)]
          · simp
          · simp [ne_of_gt h, not_lt.mpr (le_of_lt h), h]
        have hsplit : ∀ a b : Fin p, (if a = b then (1 : ℝ) else if a < b then 1 else 0) =
            (if a = b then (1 : ℝ) else 0) + (if a < b then 1 else 0) := by
          intro a b; by_cases h : a = b <;> simp [h]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hdiag : (∑ a : Fin p, ∑ b : Fin p, if a = b then (1 : ℝ) else 0) = (p : ℝ) := by
          have : ∀ a : Fin p, (∑ b : Fin p, if a = b then (1 : ℝ) else 0) = 1 := fun a => by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Ne.symm hba]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have htot : (∑ a : Fin p, ∑ b : Fin p, (1 : ℝ)) = (p : ℝ) ^ 2 := by
          simp [sq]
        have hsum_tri : (∑ a : Fin p, ∑ b : Fin p, if a = b then (1 : ℝ) else 0) +
            (∑ a : Fin p, ∑ b : Fin p, if a < b then (1 : ℝ) else 0) +
            (∑ a : Fin p, ∑ b : Fin p, if b < a then (1 : ℝ) else 0) = (p : ℝ) ^ 2 := by
          rw [← htot]; simp_rw [← Finset.sum_add_distrib, htri]
        linarith
      dsimp only [m]; linarith
    rw [hfrob_split, hm_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [X]; split_ifs <;> ring
  -- Integrability of every entry polynomial under `gaussMatMeasure p`
  have hentry_pow_int : ∀ (a b : Fin p) (n : ℕ),
      Integrable (fun G : Fin p → Fin p → ℝ => (G a b) ^ n) (gaussMatMeasure p) := by
    intro a b n
    have hmp1 := gaussMatMeasure_row_law (p := p) a
    have hmp2 := stdGauss_coord_law (p := p) b
    have hmp : MeasurePreserving (fun G : Fin p → Fin p → ℝ => G a b) (gaussMatMeasure p) (gaussianReal 0 1) :=
      hmp2.comp hmp1
    have h := integrable_gaussianReal_pow n
    rw [← hmp.map_eq] at h
    exact (integrable_map_measure h.aestronglyMeasurable hmp.measurable.aemeasurable).mp h
  have hcont_ent : ∀ a b : Fin p, Continuous (fun G : Fin p → Fin p → ℝ => G a b) :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  have hX2_int : ∀ a b : Fin p, Integrable (fun G => (X a b G) ^ 2) (gaussMatMeasure p) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have heq : (fun G : Fin p → Fin p → ℝ => (X a a G) ^ 2) =
          fun G => (G a a) ^ 4 - 2 * (G a a) ^ 2 + 1 := by funext G; simp [X]; ring
      rw [heq]
      exact ((hentry_pow_int a a 4).sub ((hentry_pow_int a a 2).const_mul 2)).add (integrable_const 1)
    · by_cases hlt : a < b
      · have hdom := (((hentry_pow_int a b 4).add (hentry_pow_int b a 4)).const_mul 4).add
          (integrable_const 2)
        have hXab_eq : (fun G : Fin p → Fin p → ℝ => (X a b G) ^ 2) =
            fun G => ((G a b + G b a) ^ 2 / 2 - 1) ^ 2 := by funext G; simp [X, hab, hlt]
        rw [hXab_eq]
        refine hdom.mono'
          (((((hcont_ent a b).add (hcont_ent b a)).pow 2 |>.div_const 2 |>.sub continuous_const).pow 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun G => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        set x := G a b; set y := G b a
        have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
        have h2 : ((x + y) ^ 2 / 2 - 1) ^ 2 ≤ 2 * ((x + y) ^ 2 / 2) ^ 2 + 2 := by
          nlinarith [sq_nonneg ((x + y) ^ 2 / 2 + 1)]
        have h3 : ((x + y) ^ 2 / 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
          have ha : ((x + y) ^ 2 / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
            have : (x + y) ^ 2 / 2 ≤ x ^ 2 + y ^ 2 := by linarith
            exact pow_le_pow_left₀ (by positivity) this 2
          nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
        change ((x + y) ^ 2 / 2 - 1) ^ 2 ≤ 4 * (x ^ 4 + y ^ 4) + 2
        linarith
      · have : (fun G : Fin p → Fin p → ℝ => (X a b G) ^ 2) = fun _ => 0 := by
          funext G; simp [X, hab, hlt]
        rw [this]; exact integrable_const 0
  have hX_cont : ∀ a b : Fin p, Continuous (X a b) := fun a b => by
    dsimp only [X]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      exact ((hcont_ent a a).pow 2).sub continuous_const
    · by_cases hlt : a < b
      · simp only [hab, hlt, ↓reduceIte]
        exact ((((hcont_ent a b).add (hcont_ent b a)).pow 2).div_const 2).sub continuous_const
      · simp only [hab, hlt, ↓reduceIte]; exact continuous_const
  have hXprod_int : ∀ a b c d : Fin p,
      Integrable (fun G => X a b G * X c d G) (gaussMatMeasure p) := by
    intro a b c d
    refine ((hX2_int a b).add (hX2_int c d)).mono' ((hX_cont a b).mul (hX_cont c d)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |X a b G| * |X c d G| ≤ (X a b G) ^ 2 + (X c d G) ^ 2
    nlinarith [sq_nonneg (|X a b G| - |X c d G|), sq_abs (X a b G), sq_abs (X c d G)]
  -- Helper: `∫ G, G a b * h G = 0` and `∫ G, (G a b ^ 2 - 1) * h G = 0` when `h` doesn't depend on `(a, b)`
  have hmean_odd : (∫ x : ℝ, x ∂(gaussianReal 0 1)) = 0 := by
    have := gaussianReal_odd_moment 0
    simpa only [mul_zero, zero_add, pow_one] using this
  have hmean_chi : (∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1)) = 0 :=
    gaussianReal_chiSq_centered_moments.1
  have hvar_chi : (∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) = 2 :=
    gaussianReal_chiSq_centered_moments.2.1
  have hchi_int : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) := by
    simpa using integrable_gaussianReal_chiSq_centered_pow 1
  have hx_int : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using integrable_gaussianReal_pow 1
  -- Evaluate `∫ X a b * X c d` for all `a, b, c, d`!
  have hcov : ∀ a b c d : Fin p,
      (∫ G, X a b G * X c d G ∂(gaussMatMeasure p)) =
      if (a = b ∨ a < b) ∧ a = c ∧ b = d then 2 else 0 := by
    intro a b c d
    have hX_int : ∀ r s : Fin p, Integrable (X r s) (gaussMatMeasure p) := fun r s => by
      refine ((hX2_int r s).add (integrable_const 1)).mono' (hX_cont r s).aestronglyMeasurable
        (Filter.Eventually.of_forall fun G => ?_)
      rw [Real.norm_eq_abs]
      change |X r s G| ≤ (X r s G) ^ 2 + 1
      nlinarith [sq_nonneg (|X r s G| - 1), sq_abs (X r s G)]
    by_cases hvalid : ¬ (a = b ∨ a < b)
    · have h1 : a ≠ b := fun h => hvalid (Or.inl h)
      have h2 : ¬ a < b := fun h => hvalid (Or.inr h)
      simp [X, h1, h2]
    · push Not at hvalid
      by_cases hvalid2 : ¬ (c = d ∨ c < d)
      · have h1 : c ≠ d := fun h => hvalid2 (Or.inl h)
        have h2 : ¬ c < d := fun h => hvalid2 (Or.inr h)
        have hneq : ¬ (a = c ∧ b = d) := fun ⟨h1', h2'⟩ => by subst h1'; subst h2'; exact hvalid2 hvalid
        simp [X, h1, h2, hneq]
      · push Not at hvalid2
        by_cases hsame : a = c ∧ b = d
        · rcases hsame with ⟨rfl, rfl⟩
          simp only [hvalid, and_self, ↓reduceIte]
          rcases hvalid with rfl | hlt
          · have hmp : MeasurePreserving (fun G : Fin p → Fin p → ℝ => G a a)
                (gaussMatMeasure p) (gaussianReal 0 1) :=
              (stdGauss_coord_law (p := p) a).comp (gaussMatMeasure_row_law (p := p) a)
            have hrew : (fun G : Fin p → Fin p → ℝ => X a a G * X a a G) =
                fun G => ((G a a) ^ 2 - 1) ^ 2 := by funext G; simp [X]; ring
            rw [hrew]
            have hmap := integral_map (μ := gaussMatMeasure p) (f := fun x : ℝ => (x ^ 2 - 1) ^ 2)
              hmp.measurable.aemeasurable (((continuous_pow 2).sub continuous_const).pow 2).aestronglyMeasurable
            rw [hmp.map_eq, hvar_chi] at hmap
            exact hmap.symm
          · -- `a < b`: expand `((G a b + G b a)² / 2 - 1)²` into separable terms in `(G a b, G b a)`!
            have hab : a ≠ b := ne_of_lt hlt
            have hrew : ∀ G : Fin p → Fin p → ℝ, X a b G * X a b G =
                (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * (G b a) +
                (3 / 2 : ℝ) * (G a b) ^ 2 * (G b a) ^ 2 + (G a b) * (G b a) ^ 3 +
                (1 / 4 : ℝ) * (G b a) ^ 4 - (G a b) ^ 2 - 2 * ((G a b) * (G b a)) -
                (G b a) ^ 2 + 1 := fun G => by
              simp only [X, hab, hlt, ↓reduceIte]; ring
            simp_rw [hrew]
            -- Pairwise product integrals of `(G a b)^r * (G b a)^s` factor by `hentry_indep`!
            have hfactor : ∀ r s : ℕ,
                (∫ G : Fin p → Fin p → ℝ, (G a b) ^ r * (G b a) ^ s ∂(gaussMatMeasure p)) =
                (∫ x : ℝ, x ^ r ∂(gaussianReal 0 1)) * (∫ y : ℝ, y ^ s ∂(gaussianReal 0 1)) := by
              intro r s
              have hint_rs : Integrable (fun G : Fin p → Fin p → ℝ => (G a b) ^ r * (G b a) ^ s)
                  (gaussMatMeasure p) := by
                refine ((hentry_pow_int a b (2 * r)).add (hentry_pow_int b a (2 * s))).mono'
                  (((hcont_ent a b).pow r).mul ((hcont_ent b a).pow s)).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun G => ?_)
                rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
                have h1 : |G a b| ^ r * |G b a| ^ s ≤ (|G a b| ^ r) ^ 2 + (|G b a| ^ s) ^ 2 := by
                  nlinarith [sq_nonneg (|G a b| ^ r - |G b a| ^ s)]
                have h2 : (|G a b| ^ r) ^ 2 = (G a b) ^ (2 * r) := by
                  rw [← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul]
                have h3 : (|G b a| ^ s) ^ 2 = (G b a) ^ (2 * s) := by
                  rw [← pow_mul, mul_comm s 2, pow_mul, sq_abs, ← pow_mul]
                change |G a b| ^ r * |G b a| ^ s ≤ (G a b) ^ (2 * r) + (G b a) ^ (2 * s)
                linarith
              rw [hentry_indep a b (fun x => x ^ r) (fun G => (G b a) ^ s)
                (integrable_gaussianReal_pow r)
                (fun G x => by simp [Function.update_of_ne hab.symm])
                hint_rs (hentry_pow_int b a s)]
              congr 1
              have hmp : MeasurePreserving (fun G : Fin p → Fin p → ℝ => G b a)
                  (gaussMatMeasure p) (gaussianReal 0 1) :=
                (stdGauss_coord_law (p := p) a).comp (gaussMatMeasure_row_law (p := p) b)
              have hmap := integral_map (μ := gaussMatMeasure p) (f := fun y : ℝ => y ^ s)
                hmp.measurable.aemeasurable (continuous_pow s).aestronglyMeasurable
              rw [hmp.map_eq] at hmap; exact hmap.symm
            have hsingle : ∀ (r : Fin p) (s : Fin p) (n : ℕ),
                (∫ G : Fin p → Fin p → ℝ, (G r s) ^ n ∂(gaussMatMeasure p)) =
                ∫ x : ℝ, x ^ n ∂(gaussianReal 0 1) := by
              intro r s n
              have hmp : MeasurePreserving (fun G : Fin p → Fin p → ℝ => G r s)
                  (gaussMatMeasure p) (gaussianReal 0 1) :=
                (stdGauss_coord_law (p := p) s).comp (gaussMatMeasure_row_law (p := p) r)
              have hmap := integral_map (μ := gaussMatMeasure p) (f := fun x : ℝ => x ^ n)
                hmp.measurable.aemeasurable (continuous_pow n).aestronglyMeasurable
              rw [hmp.map_eq] at hmap; exact hmap.symm
            have hint_prod : ∀ r s : ℕ,
                Integrable (fun G : Fin p → Fin p → ℝ => (G a b) ^ r * (G b a) ^ s)
                  (gaussMatMeasure p) := by
              intro r s
              refine ((hentry_pow_int a b (2 * r)).add (hentry_pow_int b a (2 * s))).mono'
                (((hcont_ent a b).pow r).mul ((hcont_ent b a).pow s)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun G => ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
              have h1 : |G a b| ^ r * |G b a| ^ s ≤ (|G a b| ^ r) ^ 2 + (|G b a| ^ s) ^ 2 := by
                nlinarith [sq_nonneg (|G a b| ^ r - |G b a| ^ s)]
              have h2 : (|G a b| ^ r) ^ 2 = (G a b) ^ (2 * r) := by
                rw [← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul]
              have h3 : (|G b a| ^ s) ^ 2 = (G b a) ^ (2 * s) := by
                rw [← pow_mul, mul_comm s 2, pow_mul, sq_abs, ← pow_mul]
              change |G a b| ^ r * |G b a| ^ s ≤ (G a b) ^ (2 * r) + (G b a) ^ (2 * s)
              linarith
            have i1 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4) (gaussMatMeasure p) :=
              (hentry_pow_int a b 4).const_mul (1 / 4 : ℝ)
            have i2 : Integrable (fun G : Fin p → Fin p → ℝ => (G a b) ^ 3 * G b a) (gaussMatMeasure p) :=
              (hint_prod 3 1).congr (Filter.Eventually.of_forall fun G => by simp)
            have i3 : Integrable (fun G : Fin p → Fin p → ℝ => 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2) (gaussMatMeasure p) :=
              ((hint_prod 2 2).const_mul (3 / 2 : ℝ)).congr (Filter.Eventually.of_forall fun G => by ring)
            have i4 : Integrable (fun G : Fin p → Fin p → ℝ => G a b * (G b a) ^ 3) (gaussMatMeasure p) :=
              (hint_prod 1 3).congr (Filter.Eventually.of_forall fun G => by simp)
            have i5 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G b a) ^ 4) (gaussMatMeasure p) :=
              (hentry_pow_int b a 4).const_mul (1 / 4 : ℝ)
            have i6 := hentry_pow_int a b 2
            have i7 : Integrable (fun G : Fin p → Fin p → ℝ => 2 * (G a b * G b a)) (gaussMatMeasure p) :=
              ((hint_prod 1 1).const_mul (2 : ℝ)).congr (Filter.Eventually.of_forall fun G => by simp)
            have i8 := hentry_pow_int b a 2
            have i9 := integrable_const (μ := gaussMatMeasure p) (1 : ℝ)
            have s12 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a) (gaussMatMeasure p) := i1.add i2
            have s123 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a + 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2) (gaussMatMeasure p) := s12.add i3
            have s1234 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a + 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2 + G a b * (G b a) ^ 3) (gaussMatMeasure p) := s123.add i4
            have s12345 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a + 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2 + G a b * (G b a) ^ 3 + 1 / 4 * (G b a) ^ 4) (gaussMatMeasure p) := s1234.add i5
            have s123456 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a + 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2 + G a b * (G b a) ^ 3 + 1 / 4 * (G b a) ^ 4 - (G a b) ^ 2) (gaussMatMeasure p) := s12345.sub i6
            have s1234567 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a + 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2 + G a b * (G b a) ^ 3 + 1 / 4 * (G b a) ^ 4 - (G a b) ^ 2 - 2 * (G a b * G b a)) (gaussMatMeasure p) := s123456.sub i7
            have s12345678 : Integrable (fun G : Fin p → Fin p → ℝ => (1 / 4 : ℝ) * (G a b) ^ 4 + (G a b) ^ 3 * G b a + 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2 + G a b * (G b a) ^ 3 + 1 / 4 * (G b a) ^ 4 - (G a b) ^ 2 - 2 * (G a b * G b a) - (G b a) ^ 2) (gaussMatMeasure p) := s1234567.sub i8
            rw [integral_add s12345678 i9, integral_sub s1234567 i8, integral_sub s123456 i7,
              integral_sub s12345 i6, integral_add s1234 i5, integral_add s123 i4,
              integral_add s12 i3, integral_add i1 i2,
              integral_const_mul, integral_const_mul, integral_const_mul]
            have h32 : (fun G : Fin p → Fin p → ℝ => 3 / 2 * (G a b) ^ 2 * (G b a) ^ 2) =
                fun G => (3 / 2 : ℝ) * ((G a b) ^ 2 * (G b a) ^ 2) := by funext G; ring
            rw [h32, integral_const_mul]
            have hm1 : (∫ x : ℝ, x ^ 1 ∂(gaussianReal 0 1)) = 0 := by
              have := gaussianReal_odd_moment 0; simpa only [mul_zero, zero_add] using this
            have hm3 : (∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1)) = 0 := by simpa using gaussianReal_odd_moment 1
            have hm2 : (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) = 1 := by
              have h := gaussianReal_even_moment 1
              simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero] at h
              norm_num at h; exact h
            have hm4 : (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)) = 3 := by
              have h := gaussianReal_even_moment 2
              simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one] at h
              norm_num at h; exact h
            have hf31 : (∫ G : Fin p → Fin p → ℝ, (G a b) ^ 3 * G b a ∂(gaussMatMeasure p)) = 0 := by
              simpa [pow_one, hm3, hm1] using hfactor 3 1
            have hf13 : (∫ G : Fin p → Fin p → ℝ, G a b * (G b a) ^ 3 ∂(gaussMatMeasure p)) = 0 := by
              simpa [pow_one, hm3, hm1] using hfactor 1 3
            have hf11 : (∫ G : Fin p → Fin p → ℝ, G a b * G b a ∂(gaussMatMeasure p)) = 0 := by
              simpa [pow_one, hm1] using hfactor 1 1
            have hf22 : (∫ G : Fin p → Fin p → ℝ, (G a b) ^ 2 * (G b a) ^ 2 ∂(gaussMatMeasure p)) = 1 := by
              simpa [hm2] using hfactor 2 2
            rw [hsingle a b 4, hsingle b a 4, hsingle a b 2, hsingle b a 2,
              hf31, hf22, hf13, hf11, hm4, hm2, integral_const, Measure.real, measure_univ,
              ENNReal.toReal_one, smul_eq_mul, one_mul]
            norm_num
        · -- Disjoint unordered pairs `(a, b) ≠ (c, d)` with `a ≤ b` and `c ≤ d`: integral is `0`!
          have hcond_false : ¬ ((a = b ∨ a < b) ∧ a = c ∧ b = d) := fun h => hsame h.2
          simp only [hcond_false, ↓reduceIte]
          -- Neither `(a, b)` nor `(b, a)` lies in `{(c, d), (d, c)}`!
          have hdisj1 : ¬ (a = c ∧ b = d) := hsame
          have hdisj2 : ¬ (a = d ∧ b = c) := by
            rintro ⟨rfl, rfl⟩
            rcases hvalid with rfl | hlt1
            · exact hsame ⟨rfl, rfl⟩
            · rcases hvalid2 with rfl | hlt2
              · exact (ne_of_lt hlt1) rfl
              · exact lt_asymm hlt1 hlt2
          have hXcd_indep_ab : ∀ G x, X c d (Function.update G a (Function.update (G a) b x)) = X c d G := by
            intro G x
            dsimp only [X]
            by_cases hcd : c = d
            · subst hcd
              have hne : c ≠ a ∨ c ≠ b := by
                by_contra h; push Not at h; exact hdisj1 ⟨h.1.symm, h.2.symm⟩
              simp only [↓reduceIte]
              by_cases hca : c = a
              · subst hca
                have hcb : c ≠ b := hne.resolve_left (not_not.mpr rfl)
                simp [Function.update_self, Function.update_of_ne hcb]
              · simp [Function.update_of_ne hca]
            · by_cases hlt : c < d
              · simp only [hcd, hlt, ↓reduceIte]
                have h1 : Function.update G a (Function.update (G a) b x) c d = G c d := by
                  by_cases hca : c = a
                  · subst hca
                    have hdb : d ≠ b := fun h => hdisj1 ⟨rfl, h.symm⟩
                    simp [Function.update_self, Function.update_of_ne hdb]
                  · simp [Function.update_of_ne hca]
                have h2 : Function.update G a (Function.update (G a) b x) d c = G d c := by
                  by_cases hda : d = a
                  · subst hda
                    have hcb : c ≠ b := fun h => hdisj2 ⟨rfl, h.symm⟩
                    simp [Function.update_self, Function.update_of_ne hcb]
                  · simp [Function.update_of_ne hda]
                rw [h1, h2]
              · simp [hcd, hlt]
          have hXcd_indep_ba : ∀ G x, X c d (Function.update G b (Function.update (G b) a x)) = X c d G := by
            intro G x
            dsimp only [X]
            by_cases hcd : c = d
            · subst hcd
              have hne : c ≠ b ∨ c ≠ a := by
                by_contra h; push Not at h; exact hdisj1 ⟨h.2.symm, h.1.symm⟩
              simp only [↓reduceIte]
              by_cases hcb : c = b
              · subst hcb
                have hca : c ≠ a := hne.resolve_left (not_not.mpr rfl)
                simp [Function.update_self, Function.update_of_ne hca]
              · simp [Function.update_of_ne hcb]
            · by_cases hlt : c < d
              · simp only [hcd, hlt, ↓reduceIte]
                have h1 : Function.update G b (Function.update (G b) a x) c d = G c d := by
                  by_cases hcb : c = b
                  · subst hcb
                    have hda : d ≠ a := fun h => hdisj2 ⟨h.symm, rfl⟩
                    simp [Function.update_self, Function.update_of_ne hda]
                  · simp [Function.update_of_ne hcb]
                have h2 : Function.update G b (Function.update (G b) a x) d c = G d c := by
                  by_cases hdb : d = b
                  · subst hdb
                    have hca : c ≠ a := fun h => hdisj1 ⟨h.symm, rfl⟩
                    simp [Function.update_self, Function.update_of_ne hca]
                  · simp [Function.update_of_ne hdb]
                rw [h1, h2]
              · simp [hcd, hlt]
          rcases hvalid with rfl | hlt
          · have hrew : (fun G => X a a G * X c d G) = fun G => ((G a a) ^ 2 - 1) * X c d G := by
              funext G; simp [X]
            rw [hrew, hentry_indep a a (fun x => x ^ 2 - 1) (X c d) hchi_int hXcd_indep_ab
              (by rw [← hrew]; exact hXprod_int a a c d)
              (hX_int c d), hmean_chi, zero_mul]
          · -- `a < b`: split `X a b G = ((G a b)² - 1)/2 + G a b * G b a + ((G b a)² - 1)/2`!
            have hab : a ≠ b := ne_of_lt hlt
            have hsplit : ∀ G : Fin p → Fin p → ℝ, X a b G * X c d G =
                (1 / 2 : ℝ) * (((G a b) ^ 2 - 1) * X c d G) +
                G a b * (G b a * X c d G) +
                (1 / 2 : ℝ) * (((G b a) ^ 2 - 1) * X c d G) := fun G => by
              simp only [X, hab, hlt, ↓reduceIte]; ring
            simp_rw [hsplit]
            have i_chi_ab : Integrable (fun G : Fin p → Fin p → ℝ => ((G a b) ^ 2 - 1) * X c d G) (gaussMatMeasure p) := by
              refine ((((hentry_pow_int a b 4).add (integrable_const 1)).const_mul 2).add (hX2_int c d)).mono'
                ((((hcont_ent a b).pow 2).sub continuous_const).mul (hX_cont c d)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun G => ?_)
              rw [Real.norm_eq_abs, abs_mul]
              change |(G a b) ^ 2 - 1| * |X c d G| ≤ 2 * ((G a b) ^ 4 + 1) + (X c d G) ^ 2
              nlinarith [sq_nonneg (|(G a b) ^ 2 - 1| - |X c d G|), sq_abs ((G a b) ^ 2 - 1),
                sq_abs (X c d G), sq_nonneg ((G a b) ^ 2 + 1)]
            have i_chi_ba : Integrable (fun G : Fin p → Fin p → ℝ => ((G b a) ^ 2 - 1) * X c d G) (gaussMatMeasure p) := by
              refine ((((hentry_pow_int b a 4).add (integrable_const 1)).const_mul 2).add (hX2_int c d)).mono'
                ((((hcont_ent b a).pow 2).sub continuous_const).mul (hX_cont c d)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun G => ?_)
              rw [Real.norm_eq_abs, abs_mul]
              change |(G b a) ^ 2 - 1| * |X c d G| ≤ 2 * ((G b a) ^ 4 + 1) + (X c d G) ^ 2
              nlinarith [sq_nonneg (|(G b a) ^ 2 - 1| - |X c d G|), sq_abs ((G b a) ^ 2 - 1),
                sq_abs (X c d G), sq_nonneg ((G b a) ^ 2 + 1)]
            have i_ba_X : Integrable (fun G : Fin p → Fin p → ℝ => G b a * X c d G) (gaussMatMeasure p) := by
              refine ((hentry_pow_int b a 2).add (hX2_int c d)).mono'
                ((hcont_ent b a).mul (hX_cont c d)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun G => ?_)
              rw [Real.norm_eq_abs, abs_mul]
              change |G b a| * |X c d G| ≤ (G b a) ^ 2 + (X c d G) ^ 2
              nlinarith [sq_nonneg (|G b a| - |X c d G|), sq_abs (G b a), sq_abs (X c d G)]
            have i_mix : Integrable (fun G : Fin p → Fin p → ℝ => G a b * (G b a * X c d G)) (gaussMatMeasure p) := by
              refine (((hentry_pow_int a b 4).add (hentry_pow_int b a 4)).add (hX2_int c d)).mono'
                ((hcont_ent a b).mul ((hcont_ent b a).mul (hX_cont c d))).aestronglyMeasurable
                (Filter.Eventually.of_forall fun G => ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              change |G a b| * (|G b a| * |X c d G|) ≤ (G a b) ^ 4 + (G b a) ^ 4 + (X c d G) ^ 2
              have h1 : |G a b| * |G b a| * |X c d G| ≤ (|G a b| * |G b a|) ^ 2 + |X c d G| ^ 2 := by
                nlinarith [sq_nonneg (|G a b| * |G b a| - |X c d G|)]
              have h2 : (|G a b| * |G b a|) ^ 2 ≤ (G a b) ^ 4 + (G b a) ^ 4 := by
                rw [mul_pow, sq_abs, sq_abs]
                nlinarith [sq_nonneg ((G a b) ^ 2 - (G b a) ^ 2)]
              rw [sq_abs] at h1
              linarith
            have i12 : Integrable (fun G : Fin p → Fin p → ℝ =>
                (1 / 2 : ℝ) * (((G a b) ^ 2 - 1) * X c d G) + G a b * (G b a * X c d G)) (gaussMatMeasure p) :=
              (i_chi_ab.const_mul _).add i_mix
            rw [integral_add i12 (i_chi_ba.const_mul _), integral_add (i_chi_ab.const_mul _) i_mix,
              integral_const_mul, integral_const_mul,
              hentry_indep a b (fun x => x ^ 2 - 1) (X c d) hchi_int hXcd_indep_ab i_chi_ab (hX_int c d),
              hentry_indep b a (fun x => x ^ 2 - 1) (X c d) hchi_int hXcd_indep_ba i_chi_ba (hX_int c d),
              hentry_indep a b (fun x => x) (fun G => G b a * X c d G) hx_int
                (fun G x => by
                  rw [hXcd_indep_ab G x, Function.update_of_ne hab.symm])
                i_mix i_ba_X,
              hmean_chi, hmean_odd]
            ring
  -- Sum the variances: `𝔼[(‖G_sym‖_F² - m)²] = 2 m = p (p + 1)`
  have hvar : (∫ G : Fin p → Fin p → ℝ, (frobNormSq (symPart (Matrix.of G)) - m) ^ 2 ∂(gaussMatMeasure p)) =
      2 * m := by
    simp_rw [hsum_eq]
    have hexp : ∀ G : Fin p → Fin p → ℝ, (∑ a : Fin p, ∑ b : Fin p, X a b G) ^ 2 =
        ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, X a b G * X c d G := fun G => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hXprod_int a b c d]
    have hpull : ∀ a : Fin p,
        (∫ G, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, X a b G * X c d G ∂(gaussMatMeasure p)) =
        ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∫ G, X a b G * X c d G ∂(gaussMatMeasure p) := by
      intro a
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => hXprod_int a b c d]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hXprod_int a b c d]
      refine Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun d _ => hXprod_int a b c d
    simp_rw [hpull, hcov]
    have hcol : ∀ a b : Fin p,
        (∑ c : Fin p, ∑ d : Fin p, if (a = b ∨ a < b) ∧ a = c ∧ b = d then (2 : ℝ) else 0) =
        2 * (if a = b then (1 : ℝ) else if a < b then 1 else 0) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · by_cases hab : a = b
          · subst hab; simp
          · by_cases hlt : a < b <;> simp [hab, hlt]
        · intro d _ hdb; simp [Ne.symm hdb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hca; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hcol, ← Finset.mul_sum]
    have hm_sum : (∑ a : Fin p, ∑ b : Fin p, if a = b then (1 : ℝ) else if a < b then 1 else 0) = m := by
      have h0 := hsum_eq 0
      have hsym0 : frobNormSq (symPart (Matrix.of (0 : Fin p → Fin p → ℝ))) = 0 := by
        rw [frobNormSq_eq_sum]; simp [symPart]
      have hX0 : ∀ a b : Fin p, X a b 0 = -(if a = b then (1 : ℝ) else if a < b then 1 else 0) := by
        intro a b; dsimp only [X]; split_ifs <;> simp
      simp_rw [hsym0, zero_sub, hX0, Finset.sum_neg_distrib] at h0
      linarith
    rw [hm_sum]
  -- Apply Markov's inequality at `(m / 4)²`
  have hint_sq : Integrable (fun G : Fin p → Fin p → ℝ => (frobNormSq (symPart (Matrix.of G)) - m) ^ 2)
      (gaussMatMeasure p) := by
    simp_rw [hsum_eq]
    have hexp : (fun G : Fin p → Fin p → ℝ => (∑ a : Fin p, ∑ b : Fin p, X a b G) ^ 2) =
        fun G => ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, X a b G * X c d G := by
      funext G
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
    rw [hexp]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hXprod_int a b c d
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussMatMeasure p)
    (f := fun G => (frobNormSq (symPart (Matrix.of G)) - m) ^ 2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint_sq ((m / 4) ^ 2)
  have hsub : {G : Fin p → Fin p → ℝ | m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|} ⊆
      {G | (m / 4) ^ 2 ≤ (frobNormSq (symPart (Matrix.of G)) - m) ^ 2} := by
    intro G hG
    rw [Set.mem_ofPred_eq, ← sq_abs (frobNormSq (symPart (Matrix.of G)) - m)]
    exact pow_le_pow_left₀ (by positivity) hG 2
  have hle : (m / 4) ^ 2 *
      (gaussMatMeasure p {G | m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|}).toReal ≤ 2 * m := by
    calc (m / 4) ^ 2 * (gaussMatMeasure p _).toReal
        ≤ (m / 4) ^ 2 * (gaussMatMeasure p {G | (m / 4) ^ 2 ≤
            (frobNormSq (symPart (Matrix.of G)) - m) ^ 2}).toReal :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (by positivity)
      _ ≤ ∫ G, (frobNormSq (symPart (Matrix.of G)) - m) ^ 2 ∂(gaussMatMeasure p) := hmarkov
      _ = 2 * m := hvar
  have htoReal : (gaussMatMeasure p {G | m / 4 ≤ |frobNormSq (symPart (Matrix.of G)) - m|}).toReal ≤
      64 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    have h1 := (le_div_iff₀' (show 0 < (m / 4) ^ 2 by positivity)).mpr hle
    have h2 : 2 * m / (m / 4) ^ 2 = 64 / ((p : ℝ) * ((p : ℝ) + 1)) := by
      dsimp only [m]
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      have hp1ne : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpne, hp1ne]; ring
    rwa [h2] at h1
  calc gaussMatMeasure p _
      = ENNReal.ofReal (gaussMatMeasure p _).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (64 / ((p : ℝ) * ((p : ℝ) + 1))) := ENNReal.ofReal_le_ofReal htoReal

/-- Eventually `C * p * (log p)² ≤ ⌊α * p²⌋` and `C * p * log p ≤ ⌊α * p²⌋`. -/
lemma eventually_log_sq_le_floor_alpha_sq {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∀ᶠ p : ℕ in Filter.atTop,
      C * (p : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤ (⌊α * (p : ℝ) ^ 2⌋₊ : ℝ) ∧
      C * (p : ℝ) * Real.log (p : ℝ) ≤ (⌊α * (p : ℝ) ^ 2⌋₊ : ℝ) := by
  let P0 : ℕ := Nat.ceil (((16 * C + 2) / α) ^ 2) + 10
  filter_upwards [Filter.eventually_ge_atTop P0] with p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge10 : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 10 ≤ p)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp_pos]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hp_ge10
  -- `log p = 4 log(p^{1/4}) ≤ 4 p^{1/4}` → `(log p)² ≤ 16 √p`
  have hlog_le : Real.log (p : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (p : ℝ)) := by
    have hq : Real.sqrt (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) := by
      have h1 := Real.sq_sqrt (Real.sqrt_nonneg (p : ℝ))
      have h2 := Real.sq_sqrt (le_of_lt hp_pos)
      calc Real.sqrt (Real.sqrt (p : ℝ)) ^ 4
          = (Real.sqrt (Real.sqrt (p : ℝ)) ^ 2) ^ 2 := by ring
        _ = Real.sqrt (p : ℝ) ^ 2 := by rw [h1]
        _ = (p : ℝ) := h2
    have hpos4 : 0 < Real.sqrt (Real.sqrt (p : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
    have h1 : Real.log (p : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (p : ℝ))) := by
      conv_lhs => rw [← hq]
      rw [Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt (Real.sqrt (p : ℝ))) ≤ Real.sqrt (Real.sqrt (p : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hpos4
    linarith
  have hlog2_le : (Real.log (p : ℝ)) ^ 2 ≤ 16 * Real.sqrt (p : ℝ) := by
    have hsq := pow_le_pow_left₀ (by linarith) hlog_le 2
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg (p : ℝ))] at hsq
    linarith
  have hsqrt_p_ge : (16 * C + 2) / α ≤ Real.sqrt (p : ℝ) := by
    have h1 : ((16 * C + 2) / α) ^ 2 ≤ (p : ℝ) := by
      have hceil : ((16 * C + 2) / α) ^ 2 ≤ (Nat.ceil (((16 * C + 2) / α) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have hp_ge : (Nat.ceil (((16 * C + 2) / α) ^ 2) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (((16 * C + 2) / α) ^ 2) ≤ p)
      linarith
    calc (16 * C + 2) / α = Real.sqrt (((16 * C + 2) / α) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h1
  have hfloor : α * (p : ℝ) ^ 2 - 1 ≤ (⌊α * (p : ℝ) ^ 2⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one (α * (p : ℝ) ^ 2)
    linarith
  have hmain : C * (p : ℝ) * (Real.log (p : ℝ)) ^ 2 + 1 ≤ α * (p : ℝ) ^ 2 := by
    have h1 : (16 * C + 2) ≤ α * Real.sqrt (p : ℝ) := by
      have := (div_le_iff₀ hα).mp hsqrt_p_ge; linarith
    have h2 : (16 * C + 2) * ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        (α * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (α * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) = α * (p : ℝ) ^ 2 := by
      have hsq := Real.mul_self_sqrt (le_of_lt hp_pos)
      calc (α * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ))
          = α * (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        _ = α * (p : ℝ) * (p : ℝ) := by rw [hsq]
        _ = α * (p : ℝ) ^ 2 := by ring
    have h4 : 1 ≤ 2 * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have h5 : C * (p : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤ 16 * C * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog2_le (show 0 ≤ C * (p : ℝ) by positivity)
      linarith
    linarith
  have hlog_le_sq : Real.log (p : ℝ) ≤ (Real.log (p : ℝ)) ^ 2 := by nlinarith
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left hlog_le_sq (show 0 ≤ C * (p : ℝ) by positivity)]⟩

/-- For a real PSD matrix `X`, `vᵀ X v = 0` implies `X v = 0`. -/
lemma posSemidef_mulVec_eq_zero_of_quadForm_eq_zero {p : ℕ}
    {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.PosSemidef) {v : Fin p → ℝ}
    (hv : v ⬝ᵥ X.mulVec v = 0) : X.mulVec v = 0 := by
  by_contra hne
  let w : Fin p → ℝ := X.mulVec v
  have hw_pos : 0 < euclidNormSq w := by
    have h0 := euclidNormSq_nonneg w
    rcases lt_or_eq_of_le h0 with hlt | heq
    · exact hlt
    · exact absurd (euclidNormSq_eq_zero.mp heq.symm) hne
  have hsym : Xᵀ = X := by simpa [Matrix.IsHermitian] using hX.isHermitian
  have hvw : v ⬝ᵥ X.mulVec w = euclidNormSq w := by
    calc v ⬝ᵥ X.mulVec w = (v ᵥ* X) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = Xᵀ.mulVec v ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
      _ = w ⬝ᵥ w := by rw [hsym]
      _ = euclidNormSq w := (euclidNormSq_eq_dotProduct w).symm
  have hden : 0 < |w ⬝ᵥ X.mulVec w| + 1 := by positivity
  let t : ℝ := -euclidNormSq w / (|w ⬝ᵥ X.mulVec w| + 1)
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hden
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 (v + t • w)
  simp only [star_trivial] at hq
  have hexp : (v + t • w) ⬝ᵥ X.mulVec (v + t • w) =
      2 * t * euclidNormSq w + t ^ 2 * (w ⬝ᵥ X.mulVec w) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hv, hvw, ← euclidNormSq_eq_dotProduct]
    ring
  rw [hexp] at hq
  have hbound : t ^ 2 * (w ⬝ᵥ X.mulVec w) ≤ t ^ 2 * (|w ⬝ᵥ X.mulVec w| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (w ⬝ᵥ X.mulVec w)]) (sq_nonneg t)
  have hsimp : t ^ 2 * (|w ⬝ᵥ X.mulVec w| + 1) = -t * euclidNormSq w := by
    dsimp only [t]; field_simp [ne_of_gt hden]
  nlinarith

end OverICARecoveryThreshold
