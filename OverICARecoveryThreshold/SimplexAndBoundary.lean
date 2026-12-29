/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OverICARecoveryThreshold.Program
public import OverICARecoveryThreshold.GaussianMoments
public import OverICARecoveryThreshold.PolyNull
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Instances.Matrix

/-!
# Linear independence of atoms (C1), finite simplex regime (C4), and `k = p + 1` boundary (C5)

Proves:
- **C1** (`atoms_linearIndependent_ae`): for `p ≥ 2` and `1 ≤ k ≤ p(p+1)/2` independent uniform unit
  directions, the rank-one atoms `d_i d_iᵀ` are linearly independent almost surely.
- **C4** (`finite_simplex_case`, Lemma 2.1): for `p ≥ 2` and `1 ≤ k ≤ p` independent uniform
  unit directions, almost surely the atoms are affinely independent, `𝒦 = conv{d_i d_iᵀ}`, and
  `U_a(p, k) = 1` under either independent objective law.
- **C5** (`boundary_k_eq_p_add_one`): for `p ≥ 2` at `k = p + 1`,
  `R_a(p, p + 1) < 1` under either objective law.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

private lemma atomsMeasure_eq_map_pi_stdGauss (p k : ℕ) :
    atomsMeasure p k =
      (Measure.pi fun _ : Fin k => stdGauss p).map (fun X i => unitNormalize (X i)) := by
  unfold atomsMeasure sphereMeasure
  exact (MeasureTheory.Measure.pi_map_pi fun _ => (unitNormalize_measurable p).aemeasurable).symm

private lemma measurable_normalize_rows (k p : ℕ) :
    Measurable (fun X : Fin k → Fin p → ℝ => fun i => unitNormalize (X i)) :=
  measurable_pi_iff.mpr fun i => (unitNormalize_measurable p).comp (measurable_pi_apply i)

private lemma ae_pi_stdGauss_rows_ne_zero {p k : ℕ} (hp0 : 0 < p) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p), ∀ i : Fin k, X i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hmp_i : MeasurePreserving (fun X : Fin k → Fin p → ℝ => X i)
      (Measure.pi fun _ : Fin k => stdGauss p) (stdGauss p) :=
    measurePreserving_eval (fun _ : Fin k => stdGauss p) i
  rw [ae_iff]
  have hpre : {X : Fin k → Fin p → ℝ | ¬ X i ≠ 0} = (fun X => X i) ⁻¹' {(0 : Fin p → ℝ)} := by
    ext X; simp
  rw [hpre, hmp_i.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact stdGauss_singleton_zero hp0

private lemma dotProduct_rankOneMat_mulVec {p : ℕ} (a b : Fin p → ℝ) :
    a ⬝ᵥ (rankOneMat b).mulVec a = (a ⬝ᵥ b) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma ae_prod_fst_row_ne_zero {p k : ℕ} (hp0 : 0 < p) {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (m : Fin k) :
    ∀ᵐ x ∂((Measure.pi fun _ : Fin k => stdGauss p).prod ν), x.1 m ≠ 0 :=
  (measurePreserving_fst (μ := Measure.pi fun _ : Fin k => stdGauss p)
    (ν := ν)).quasiMeasurePreserving.ae ((ae_pi_stdGauss_rows_ne_zero hp0).mono fun _ h => h m)

/-! ## C1: Almost sure linear independence of `k ≤ p(p+1)/2` rank-one atoms -/

private def symBasisVec {p : ℕ} (ab : Fin p × Fin p) : Fin p → ℝ :=
  if ab.1 = ab.2 then Pi.single ab.1 1 else Pi.single ab.1 1 + Pi.single ab.2 1

private lemma symBasisVec_rankOne_linearIndependent (p : ℕ) :
    LinearIndependent ℝ
      (fun ab : {ab : Fin p × Fin p // ab.1 ≤ ab.2} => rankOneMat (symBasisVec ab.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hoff : ∀ ab : {ab : Fin p × Fin p // ab.1 ≤ ab.2}, ab.1.1 < ab.1.2 → c ab = 0 := by
    intro ⟨⟨a, b⟩, hab⟩ hlt
    have hne : a ≠ b := ne_of_lt hlt
    have h := congr_fun (congr_fun hc a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      rankOneMat, Matrix.of_apply] at h
    have hterm : ∀ x : {ab : Fin p × Fin p // ab.1 ≤ ab.2},
        c x * (symBasisVec x.1 a * symBasisVec x.1 b) =
          if x = ⟨(a, b), hab⟩ then c ⟨(a, b), hab⟩ else 0 := by
      intro ⟨⟨i, j⟩, hij⟩
      split_ifs with heq
      · cases heq
        simp [symBasisVec, hne, Pi.single_apply, hne.symm]
      · simp only [symBasisVec]
        split_ifs with hij_eq
        · subst hij_eq
          by_cases hia : a = i
          · subst hia; simp [Pi.single_apply, hne.symm]
          · simp [Pi.single_apply, hia]
        · have hnot : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => heq (Subtype.ext (Prod.ext h1.symm h2.symm))
          have hnot2 : ¬ (a = j ∧ b = i) := fun ⟨h1, h2⟩ =>
            not_lt_of_ge hij (h1 ▸ h2 ▸ hlt)
          simp only [Pi.add_apply, Pi.single_apply]
          by_cases ha1 : a = i <;> by_cases ha2 : a = j <;>
            by_cases hb1 : b = i <;> by_cases hb2 : b = j <;>
            simp_all
    simp_rw [hterm] at h
    simpa using h
  intro ⟨⟨a, b⟩, hab⟩
  rcases lt_or_eq_of_le (show a ≤ b from hab) with hlt | hab_eq
  · exact hoff ⟨(a, b), hab⟩ hlt
  · subst hab_eq
    have h := congr_fun (congr_fun hc a) a
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      rankOneMat, Matrix.of_apply] at h
    have hterm : ∀ x : {ab : Fin p × Fin p // ab.1 ≤ ab.2},
        c x * (symBasisVec x.1 a * symBasisVec x.1 a) =
          if x = ⟨(a, a), le_rfl⟩ then c ⟨(a, a), le_rfl⟩ else 0 := by
      intro ⟨⟨i, j⟩, hij⟩
      rcases lt_or_eq_of_le (show i ≤ j from hij) with hlt | hij_eq
      · have hc0 := hoff ⟨(i, j), hij⟩ hlt
        have hne : (⟨(i, j), hij⟩ : {ab : Fin p × Fin p // ab.1 ≤ ab.2}) ≠ ⟨(a, a), le_rfl⟩ := by
          intro heq
          have : i = j := by
            have := congr_arg (fun z => (z.1.1, z.1.2)) heq
            simp only [Prod.mk.injEq] at this
            exact this.1.trans this.2.symm
          exact ne_of_lt hlt this
        simp [hc0, hne]
      · subst hij_eq
        split_ifs with heq
        · cases heq; simp [symBasisVec, Pi.single_apply]
        · have hai : a ≠ i := fun h1 => heq (Subtype.ext (Prod.ext h1.symm h1.symm))
          simp [symBasisVec, Pi.single_apply, hai]
    simp_rw [hterm] at h
    simpa using h

private lemma card_upper_pairs (p : ℕ) :
    2 * Fintype.card {ab : Fin p × Fin p // ab.1 ≤ ab.2} = p * (p + 1) := by
  have hfilter : Fintype.card {ab : Fin p × Fin p // ab.1 ≤ ab.2} =
      (Finset.univ.filter (fun ab : Fin p × Fin p => ab.1 ≤ ab.2)).card := by
    rw [Fintype.card_subtype]
  rw [hfilter]
  have hsum : (Finset.univ.filter (fun ab : Fin p × Fin p => ab.1 ≤ ab.2)).card =
      ∑ j : Fin p, ((j : ℕ) + 1) := by
    have hcard_prod : (Finset.univ.filter (fun ab : Fin p × Fin p => ab.1 ≤ ab.2)).card =
        ∑ j : Fin p, (Finset.univ.filter (fun i : Fin p => i ≤ j)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter]
    rw [hcard_prod]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (Finset.univ.filter (fun i : Fin p => i ≤ j)).card = (j : ℕ) + 1 := by
      have : Finset.univ.filter (fun i : Fin p => i ≤ j) = Finset.Iic j := by
        ext i; simp
      rw [this, Fin.card_Iic]
    exact heq
  rw [hsum]
  have hnat : ∑ j : Fin p, ((j : ℕ) + 1) = ∑ r ∈ Finset.range p, (r + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => r + 1) p]
  rw [hnat]
  clear hfilter hsum hnat
  induction p with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma exists_rankOne_linearIndependent {p k : ℕ} (hkp : 2 * k ≤ p * (p + 1)) :
    ∃ X : Fin k → Fin p → ℝ, LinearIndependent ℝ (fun i : Fin k => rankOneMat (X i)) := by
  have hcard : k ≤ Fintype.card {ab : Fin p × Fin p // ab.1 ≤ ab.2} := by
    have h := card_upper_pairs p
    omega
  let e : Fin (Fintype.card {ab : Fin p × Fin p // ab.1 ≤ ab.2}) ≃
      {ab : Fin p × Fin p // ab.1 ≤ ab.2} := (Fintype.equivFin _).symm
  let f : Fin k → {ab : Fin p × Fin p // ab.1 ≤ ab.2} := fun i => e (Fin.castLE hcard i)
  have hf_inj : Function.Injective f := e.injective.comp (Fin.castLE_injective hcard)
  refine ⟨fun i => symBasisVec (f i).1, ?_⟩
  exact (symBasisVec_rankOne_linearIndependent p).comp f hf_inj

private lemma gramDet_ne_zero_of_rankOne_linearIndependent {p k : ℕ}
    {X : Fin k → Fin p → ℝ}
    (hli : LinearIndependent ℝ (fun i : Fin k => rankOneMat (X i))) :
    Matrix.det (Matrix.of fun i j : Fin k => (X i ⬝ᵥ X j) ^ 2) ≠ 0 := by
  let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (X i ⬝ᵥ X j) ^ 2
  have hker : ∀ c : Fin k → ℝ, G.mulVec c = 0 → c = 0 := by
    intro c hc
    have hnorm : frobNormSq (∑ i : Fin k, c i • rankOneMat (X i)) = 0 := by
      unfold frobNormSq
      rw [frobInner_sum_right]
      have hlin_left : ∀ B : Matrix (Fin p) (Fin p) ℝ,
          frobInner (∑ i : Fin k, c i • rankOneMat (X i)) B =
            ∑ i : Fin k, c i * frobInner (rankOneMat (X i)) B := by
        intro B
        rw [frobInner_comm, frobInner_sum_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobInner_smul_right, frobInner_comm]
      have hterm : ∀ j : Fin k,
          frobInner (∑ i : Fin k, c i • rankOneMat (X i)) (c j • rankOneMat (X j)) =
            c j * (G.mulVec c j) := by
        intro j
        rw [frobInner_smul_right, hlin_left]
        congr 1
        simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrm : frobInner (rankOneMat (X i)) (rankOneMat (X j)) = (X j ⬝ᵥ X i) ^ 2 := by
          rw [frobInner_eq_sum]
          simp only [rankOneMat, Matrix.of_apply, dotProduct, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
        rw [hrm, mul_comm]
        rfl
      simp_rw [hterm, hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hsum0 : ∑ i : Fin k, c i • rankOneMat (X i) = 0 := frobNormSq_eq_zero.mp hnorm
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum0)
  intro hdet0
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hc_ne (hker c hc0)

private lemma rankOne_linearIndependent_of_gramDet_ne_zero {p k : ℕ}
    {X : Fin k → Fin p → ℝ}
    (hdet : Matrix.det (Matrix.of fun i j : Fin k => (X i ⬝ᵥ X j) ^ 2) ≠ 0) :
    LinearIndependent ℝ (fun i : Fin k => rankOneMat (X i)) := by
  let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (X i ⬝ᵥ X j) ^ 2
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hGc : G.mulVec c = 0 := by
    ext j
    have h0 : frobInner (rankOneMat (X j)) (∑ i : Fin k, c i • rankOneMat (X i)) = 0 := by
      rw [hc]; simp [frobInner]
    rw [frobInner_sum_right] at h0
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_smul_right]
    have hrm : frobInner (rankOneMat (X j)) (rankOneMat (X i)) = (X j ⬝ᵥ X i) ^ 2 := by
      rw [frobInner_eq_sum]
      simp only [rankOneMat, Matrix.of_apply, dotProduct, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hrm, mul_comm]
    rfl
  have h0 : c = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hGc⟩)
  exact congr_fun h0

/-- **C1** (formal setting). For `p ≥ 2` and `1 ≤ k ≤ p(p+1)/2`, the atoms `A_i = d_i d_iᵀ` of
    `k` i.i.d. uniform unit vectors are linearly independent almost surely. -/
theorem atoms_linearIndependent_ae {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hkp : 2 * k ≤ p * (p + 1)) :
    ∀ᵐ D ∂(atomsMeasure p k), LinearIndependent ℝ (fun i : Fin k => rankOneMat (D i)) := by
  have hp0 : 0 < p := by omega
  let P : MvPolynomial (Fin k × Fin p) ℝ :=
    Matrix.det (Matrix.of fun i j : Fin k =>
      (∑ r : Fin p, MvPolynomial.X (i, r) * MvPolynomial.X (j, r)) ^ 2)
  have heval_P : ∀ X : Fin k → Fin p → ℝ,
      MvPolynomial.eval (fun ab : Fin k × Fin p => X ab.1 ab.2) P =
        Matrix.det (Matrix.of fun i j : Fin k => (X i ⬝ᵥ X j) ^ 2) := by
    intro X
    simp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, dotProduct]
  have hP_ne : P ≠ 0 := by
    intro h0
    obtain ⟨X0, hX0⟩ := exists_rankOne_linearIndependent hkp
    have hdet := gramDet_ne_zero_of_rankOne_linearIndependent hX0
    have h1 := heval_P X0
    rw [h0, map_zero] at h1
    exact hdet h1.symm
  have hgauss_det : ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p),
      Matrix.det (Matrix.of fun i j : Fin k => (X i ⬝ᵥ X j) ^ 2) ≠ 0 := by
    filter_upwards [ae_eval_ne_zero (measurePreserving_uncurry_stdGauss k p) P hP_ne] with X hX
    rw [← heval_P X]
    exact hX
  have hgauss_nz : ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p), ∀ i : Fin k, X i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have hmp_i : MeasurePreserving (fun X : Fin k → Fin p → ℝ => X i)
        (Measure.pi fun _ : Fin k => stdGauss p) (stdGauss p) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin k => stdGauss p) i
    rw [ae_iff]
    have hpre : {X : Fin k → Fin p → ℝ | ¬ X i ≠ 0} = (fun X => X i) ⁻¹' {(0 : Fin p → ℝ)} := by
      ext X; simp
    rw [hpre, hmp_i.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact stdGauss_singleton_zero hp0
  have hgood : ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p),
      LinearIndependent ℝ (fun i : Fin k => rankOneMat (unitNormalize (X i))) := by
    filter_upwards [hgauss_det, hgauss_nz] with X hdet hnz
    have hliX := rankOne_linearIndependent_of_gramDet_ne_zero hdet
    rw [Fintype.linearIndependent_iff] at hliX ⊢
    intro c hc
    have hc' : ∑ i : Fin k, (c i * (euclidNorm (X i))⁻¹ ^ 2) • rankOneMat (X i) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [unitNormalize_of_ne_zero (hnz i)]
      ext a b
      simp only [Matrix.smul_apply, rankOneMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      ring
    intro i
    have hci := hliX (fun j => c j * (euclidNorm (X j))⁻¹ ^ 2) hc' i
    have hinv_ne : (euclidNorm (X i))⁻¹ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (ne_of_gt (euclidNorm_pos_of_ne_zero (hnz i))))
    exact (mul_eq_zero.mp hci).resolve_right hinv_ne
  have hnorm_meas : Measurable (fun X : Fin k → Fin p → ℝ => fun i => unitNormalize (X i)) :=
    measurable_pi_iff.mpr fun i => (unitNormalize_measurable p).comp (measurable_pi_apply i)
  have hflat_meas : Measurable (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2) :=
    measurable_pi_iff.mpr fun ab => (measurable_pi_apply ab.2).comp (measurable_pi_apply ab.1)
  have hmeas_LI : MeasurableSet
      {D : Fin k → Fin p → ℝ | LinearIndependent ℝ (fun i : Fin k => rankOneMat (D i))} := by
    have hset : {D : Fin k → Fin p → ℝ | LinearIndependent ℝ (fun i : Fin k => rankOneMat (D i))} =
        (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2) ⁻¹'
          {z | MvPolynomial.eval z P = 0}ᶜ := by
      ext D
      change _ ↔ ¬ MvPolynomial.eval (fun ab : Fin k × Fin p => D ab.1 ab.2) P = 0
      rw [heval_P D]
      exact ⟨gramDet_ne_zero_of_rankOne_linearIndependent,
        rankOne_linearIndependent_of_gramDet_ne_zero⟩
    rw [hset]
    exact hflat_meas (measurableSet_mvPolynomial_zero_set P).compl
  rw [atomsMeasure_eq_map_pi_stdGauss, ae_map_iff hnorm_meas.aemeasurable hmeas_LI]
  exact hgood

/-! ## C4: Finite simplex case (Lemma 2.1) -/

private lemma spectrahedron_convex {p k : ℕ} (D : Fin k → Fin p → ℝ) :
    Convex ℝ (spectrahedron D) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ a hB₁.1) (Submodule.smul_mem _ b hB₂.1), ?_, ?_⟩
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hB₁.2.1, hB₂.2.1]
    simp [hab]
  · exact (hB₁.2.2.smul ha).add (hB₂.2.2.smul hb)

private lemma exists_dual_vectors_of_linearIndependent {p k : ℕ} {D : Fin k → Fin p → ℝ}
    (hli : LinearIndependent ℝ D) :
    ∃ v : Fin k → Fin p → ℝ, ∀ i j : Fin k, v j ⬝ᵥ D i = if i = j then 1 else 0 := by
  -- Apply `L.exists_leftInverse_of_injective` to the linear combination map `L`.
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin p → ℝ) := Fintype.linearCombination ℝ D
  have hker : LinearMap.ker L = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
  obtain ⟨R, hRL⟩ := L.exists_leftInverse_of_injective hker
  refine ⟨fun j r => R (Pi.single r 1) j, fun i j => ?_⟩
  have h1 : R (D i) j = if i = j then 1 else 0 := by
    have hDi : D i = L (Pi.single i 1) := by
      simp [L, Fintype.linearCombination_apply]
    rw [hDi]
    have hcomp := LinearMap.congr_fun hRL (Pi.single i (1 : ℝ))
    have hj := congr_fun hcomp j
    simpa [Pi.single_apply, eq_comm] using hj
  rw [← h1]
  have hDe : D i = ∑ r : Fin p, D i r • Pi.single r (1 : ℝ) := by
    ext s; simp [Pi.single_apply]
  conv_rhs => rw [hDe]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma simplex_of_linearIndependent {p k : ℕ} {D : Fin k → Fin p → ℝ}
    (hD : ∀ i, D i ∈ unitSphere p) (hli : LinearIndependent ℝ D) :
    AffineIndependent ℝ (fun i : Fin k => rankOneMat (D i)) ∧
    spectrahedron D = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (D i)) := by
  obtain ⟨v, hv⟩ := exists_dual_vectors_of_linearIndependent hli
  have hquad_atom : ∀ (j i : Fin k),
      v j ⬝ᵥ (rankOneMat (D i)).mulVec (v j) = if i = j then 1 else 0 := by
    intro j i
    have hrm : v j ⬝ᵥ (rankOneMat (D i)).mulVec (v j) = (v j ⬝ᵥ D i) ^ 2 :=
      dotProduct_rankOneMat_mulVec _ _
    rw [hrm, hv i j]
    split_ifs <;> norm_num
  have hli_A : LinearIndependent ℝ (fun i : Fin k => rankOneMat (D i)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have h0 : v j ⬝ᵥ (∑ i : Fin k, α i • rankOneMat (D i)).mulVec (v j) = 0 := by
      rw [hα, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.sum_mulVec, dotProduct_sum] at h0
    have hsimp : ∑ i : Fin k, v j ⬝ᵥ (α i • rankOneMat (D i)).mulVec (v j) = α j := by
      calc ∑ i : Fin k, v j ⬝ᵥ (α i • rankOneMat (D i)).mulVec (v j)
          = ∑ i : Fin k, α i * (v j ⬝ᵥ (rankOneMat (D i)).mulVec (v j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = ∑ i : Fin k, α i * (if i = j then 1 else 0) :=
              Finset.sum_congr rfl fun i _ => by rw [hquad_atom j i]
        _ = α j := by simp
    linarith
  refine ⟨hli_A.affineIndependent, Set.Subset.antisymm ?_ ?_⟩
  · intro B hB
    obtain ⟨hBspan, htr, hpsd⟩ := hB
    obtain ⟨α, hα_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hBspan
    have hα_nn : ∀ j : Fin k, 0 ≤ α j := by
      intro j
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (v j)
      simp only [star_trivial] at hq
      rw [← hα_eq, Matrix.sum_mulVec, dotProduct_sum] at hq
      have hsimp : ∑ i : Fin k, v j ⬝ᵥ (α i • rankOneMat (D i)).mulVec (v j) = α j := by
        calc ∑ i : Fin k, v j ⬝ᵥ (α i • rankOneMat (D i)).mulVec (v j)
            = ∑ i : Fin k, α i * (v j ⬝ᵥ (rankOneMat (D i)).mulVec (v j)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          _ = ∑ i : Fin k, α i * (if i = j then 1 else 0) :=
                Finset.sum_congr rfl fun i _ => by rw [hquad_atom j i]
          _ = α j := by simp
      linarith
    have hα_sum : ∑ i : Fin k, α i = 1 := by
      rw [← hα_eq, Matrix.trace_sum] at htr
      have htr' : ∑ i : Fin k, (α i • rankOneMat (D i)).trace = ∑ i : Fin k, α i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.trace_smul, rankOneMat_trace, mem_unitSphere_iff.mp (hD i), smul_eq_mul, mul_one]
      linarith
    have hcm : Finset.univ.centerMass α (fun i : Fin k => rankOneMat (D i)) = B := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum]
      exact hα_eq
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hα_nn i) (by linarith)
      (fun i _ => Set.mem_range_self i)
  · refine convexHull_min ?_ (spectrahedron_convex D)
    rintro _ ⟨i, rfl⟩
    exact rankOneMat_mem_spectrahedron hD i

private lemma uniquelyRecoversTop_of_simplex_distinct {p k : ℕ} (hk : 1 ≤ k)
    {D : Fin k → Fin p → ℝ} (hD : ∀ i, D i ∈ unitSphere p)
    (hsimp : spectrahedron D = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (D i)))
    {G : Matrix (Fin p) (Fin p) ℝ}
    (hdist : ∀ i j : Fin k, i ≠ j → atomScore D G i ≠ atomScore D G j) :
    UniquelyRecoversTop D G := by
  obtain ⟨iStar, hiStar⟩ := sMax_exists_attained hk D G
  have hstrict : ∀ j : Fin k, j ≠ iStar → atomScore D G j < atomScore D G iStar := by
    intro j hj
    have hle : atomScore D G j ≤ atomScore D G iStar := by
      rw [hiStar]; exact atomScore_le_sMax D G j
    exact lt_of_le_of_ne hle (hdist j iStar hj)
  refine ⟨iStar, hiStar, fun j hj => by_contra fun hne => by linarith [hstrict j hne],
    rankOneMat_mem_spectrahedron hD iStar, fun B hB hBne => ?_⟩
  rw [hsimp, mem_convexHull_iff_exists_fintype] at hB
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hB_eq⟩ := hB
  have hscore_le : ∀ x : ι, frobInner G (z x) ≤ atomScore D G iStar := by
    intro x
    obtain ⟨j, hj⟩ := hz_mem x
    rw [← hj, frobInner_rankOneMat]
    change atomScore D G j ≤ atomScore D G iStar
    rw [hiStar]; exact atomScore_le_sMax D G j
  have hex_strict : ∃ x : ι, 0 < w x ∧ frobInner G (z x) < atomScore D G iStar := by
    by_contra hall
    push_neg at hall
    have hB_eq_top : B = rankOneMat (D iStar) := by
      rw [← hB_eq]
      have hzx : ∀ x : ι, w x • z x = w x • rankOneMat (D iStar) := by
        intro x
        rcases eq_or_lt_of_le (hw_nn x) with h0 | hpos
        · rw [← h0, zero_smul, zero_smul]
        · have hge := hall x hpos
          obtain ⟨j, hj⟩ := hz_mem x
          rw [← hj, frobInner_rankOneMat] at hge
          change atomScore D G iStar ≤ atomScore D G j at hge
          have hjeq : j = iStar := by
            by_contra hne
            linarith [hstrict j hne]
          rw [← hj, hjeq]
      calc ∑ x : ι, w x • z x = ∑ x : ι, w x • rankOneMat (D iStar) :=
            Finset.sum_congr rfl fun x _ => hzx x
        _ = (∑ x : ι, w x) • rankOneMat (D iStar) := Finset.sum_smul.symm
        _ = rankOneMat (D iStar) := by rw [hw_sum, one_smul]
    exact hBne hB_eq_top
  rw [← hB_eq, frobInner_sum_right, frobInner_rankOneMat]
  change ∑ x : ι, frobInner G (w x • z x) < atomScore D G iStar
  have hsum_eq : ∑ x : ι, frobInner G (w x • z x) = ∑ x : ι, w x * frobInner G (z x) :=
    Finset.sum_congr rfl fun x _ => frobInner_smul_right _ _ _
  rw [hsum_eq]
  have htop_sum : atomScore D G iStar = ∑ x : ι, w x * atomScore D G iStar := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  rw [htop_sum]
  obtain ⟨x0, hx0_pos, hx0_lt⟩ := hex_strict
  refine Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hscore_le x) (hw_nn x))
    ⟨x0, Finset.mem_univ x0, mul_lt_mul_of_pos_left hx0_lt hx0_pos⟩

private lemma vectors_linearIndependent_ae {p k : ℕ} (hp : 2 ≤ p) (hkp : k ≤ p) :
    ∀ᵐ D ∂(atomsMeasure p k), LinearIndependent ℝ D := by
  have hp0 : 0 < p := by omega
  let P : MvPolynomial (Fin k × Fin p) ℝ :=
    Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (i, Fin.castLE hkp j))
  have heval_P : ∀ X : Fin k → Fin p → ℝ,
      MvPolynomial.eval (fun ab : Fin k × Fin p => X ab.1 ab.2) P =
        Matrix.det (Matrix.of fun i j : Fin k => X i (Fin.castLE hkp j)) := by
    intro X
    simp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hP_ne : P ≠ 0 := by
    intro h0
    let X0 : Fin k → Fin p → ℝ := fun i => Pi.single (Fin.castLE hkp i) 1
    have h1 := heval_P X0
    rw [h0, map_zero] at h1
    have hmat : (Matrix.of fun i j : Fin k => X0 i (Fin.castLE hkp j)) = 1 := by
      ext i j
      simp only [X0, Matrix.of_apply, Pi.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castLE hkp j ≠ Fin.castLE hkp i :=
          fun h => hij ((Fin.castLE_injective hkp h).symm)
        simp [hij, hne]
    rw [hmat, Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  have hgauss_det : ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p),
      Matrix.det (Matrix.of fun i j : Fin k => X i (Fin.castLE hkp j)) ≠ 0 := by
    filter_upwards [ae_eval_ne_zero (measurePreserving_uncurry_stdGauss k p) P hP_ne] with X hX
    rw [← heval_P X]
    exact hX
  have hgauss_nz : ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p), ∀ i : Fin k, X i ≠ 0 :=
    ae_pi_stdGauss_rows_ne_zero hp0
  have hli_of_det : ∀ D : Fin k → Fin p → ℝ,
      Matrix.det (Matrix.of fun i j : Fin k => D i (Fin.castLE hkp j)) ≠ 0 →
      LinearIndependent ℝ D := by
    intro D hdet
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => D j (Fin.castLE hkp i)
    have hMdet : M.det ≠ 0 := by
      have hMt : Mᵀ = Matrix.of fun i j => D i (Fin.castLE hkp j) := by ext i j; rfl
      rwa [← Matrix.det_transpose, hMt]
    have hMc : M.mulVec c = 0 := by
      ext i
      have hi := congr_fun hc (Fin.castLE hkp i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hc0 : c = 0 := by
      by_contra hne
      exact hMdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hMc⟩)
    exact congr_fun hc0
  have hflat_meas : Measurable
      (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2) :=
    (measurePreserving_uncurry_stdGauss k p).measurable
  have hmeas_det : MeasurableSet {D : Fin k → Fin p → ℝ |
      Matrix.det (Matrix.of fun i j : Fin k => D i (Fin.castLE hkp j)) ≠ 0} := by
    have hset : {D : Fin k → Fin p → ℝ |
        Matrix.det (Matrix.of fun i j : Fin k => D i (Fin.castLE hkp j)) ≠ 0} =
        (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2) ⁻¹'
          {z | MvPolynomial.eval z P = 0}ᶜ := by
      ext D
      change _ ↔ ¬ MvPolynomial.eval (fun ab : Fin k × Fin p => D ab.1 ab.2) P = 0
      rw [heval_P D]
      exact Iff.rfl
    rw [hset]
    exact hflat_meas (measurableSet_mvPolynomial_zero_set P).compl
  have hgood : ∀ᵐ X ∂(Measure.pi fun _ : Fin k => stdGauss p),
      Matrix.det (Matrix.of fun i j : Fin k => unitNormalize (X i) (Fin.castLE hkp j)) ≠ 0 := by
    filter_upwards [hgauss_det, hgauss_nz] with X hdet hnz
    have hmat : (Matrix.of fun i j : Fin k => unitNormalize (X i) (Fin.castLE hkp j)) =
        Matrix.diagonal (fun i => (euclidNorm (X i))⁻¹) *
          Matrix.of (fun i j => X i (Fin.castLE hkp j)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_mul]
      rw [unitNormalize_of_ne_zero (hnz i), Pi.smul_apply, smul_eq_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ hdet
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      inv_ne_zero (ne_of_gt (euclidNorm_pos_of_ne_zero (hnz i)))
  have hdet_ae : ∀ᵐ D ∂(atomsMeasure p k),
      Matrix.det (Matrix.of fun i j : Fin k => D i (Fin.castLE hkp j)) ≠ 0 := by
    rw [atomsMeasure_eq_map_pi_stdGauss,
      ae_map_iff (measurable_normalize_rows k p).aemeasurable hmeas_det]
    exact hgood
  filter_upwards [hdet_ae] with D hdet
  exact hli_of_det D hdet

lemma distinct_scores_ae_gaussian {p k : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ x ∂(jointGaussMeasure p k),
      ∀ i j : Fin k, i ≠ j → atomScore x.1 (Matrix.of x.2) i ≠ atomScore x.1 (Matrix.of x.2) j := by
  have hp0 : 0 < p := by omega
  suffices h : ∀ i j : Fin k, i ≠ j → ∀ᵐ x ∂(jointGaussMeasure p k),
      atomScore x.1 (Matrix.of x.2) i ≠ atomScore x.1 (Matrix.of x.2) j by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [h i j hij] with x hx _ using hx
  intro i j hij
  let μ0 : Measure ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
    (Measure.pi fun _ : Fin k => stdGauss p).prod (gaussMatMeasure p)
  let f : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) →
      (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) :=
    fun x => (fun m => unitNormalize (x.1 m), x.2)
  have hf_meas : Measurable f :=
    ((measurable_normalize_rows k p).comp measurable_fst).prodMk measurable_snd
  have hjoint_eq : jointGaussMeasure p k = μ0.map f := by
    unfold jointGaussMeasure
    rw [atomsMeasure_eq_map_pi_stdGauss]
    have h1 := Measure.map_prod_map (Measure.pi fun _ : Fin k => stdGauss p) (gaussMatMeasure p)
      (measurable_normalize_rows k p) measurable_id
    rw [Measure.map_id] at h1
    exact h1
  have hcont : ∀ m : Fin k,
      Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) =>
        atomScore x.1 (Matrix.of x.2) m) := by
    intro m
    unfold atomScore
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    fun_prop
  have hS_meas : MeasurableSet {x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ) |
      atomScore x.1 (Matrix.of x.2) i ≠ atomScore x.1 (Matrix.of x.2) j} :=
    (isClosed_eq (hcont i) (hcont j)).measurableSet.compl
  let qPoly (m : Fin k) : MvPolynomial ((Fin k × Fin p) ⊕ (Fin p × Fin p)) ℝ :=
    ∑ a : Fin p, ∑ b : Fin p,
      MvPolynomial.X (Sum.inl (m, a)) * MvPolynomial.X (Sum.inr (a, b)) *
        MvPolynomial.X (Sum.inl (m, b))
  let nPoly (m : Fin k) : MvPolynomial ((Fin k × Fin p) ⊕ (Fin p × Fin p)) ℝ :=
    ∑ r : Fin p, MvPolynomial.X (Sum.inl (m, r)) ^ 2
  let P : MvPolynomial ((Fin k × Fin p) ⊕ (Fin p × Fin p)) ℝ :=
    qPoly i * nPoly j - qPoly j * nPoly i
  have hq : ∀ (X : Fin k → Fin p → ℝ) (G : Fin p → Fin p → ℝ) (m : Fin k),
      MvPolynomial.eval (flatAG k p (X, G)) (qPoly m) = atomScore X (Matrix.of G) m := by
    intro X G m
    simp only [qPoly, map_sum, map_mul, MvPolynomial.eval_X, flatAG, Sum.elim_inl,
      Sum.elim_inr, atomScore, dotProduct, Matrix.mulVec, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hn : ∀ (X : Fin k → Fin p → ℝ) (G : Fin p → Fin p → ℝ) (m : Fin k),
      MvPolynomial.eval (flatAG k p (X, G)) (nPoly m) = euclidNormSq (X m) := by
    intro X G m
    simp only [nPoly, map_sum, map_pow, MvPolynomial.eval_X, flatAG, Sum.elim_inl, euclidNormSq]
  have heval_P : ∀ (X : Fin k → Fin p → ℝ) (G : Fin p → Fin p → ℝ),
      MvPolynomial.eval (flatAG k p (X, G)) P =
        atomScore X (Matrix.of G) i * euclidNormSq (X j) -
          atomScore X (Matrix.of G) j * euclidNormSq (X i) := by
    intro X G
    simp only [P, map_sub, map_mul, hq, hn]
  have hP_ne : P ≠ 0 := by
    intro h0
    let X0 : Fin k → Fin p → ℝ :=
      fun m => if m = i then Pi.single ⟨0, hp0⟩ 1 else Pi.single ⟨1, hp⟩ 1
    let G0 : Fin p → Fin p → ℝ := fun a b => if a = ⟨0, hp0⟩ ∧ b = ⟨0, hp0⟩ then 1 else 0
    have h1 := heval_P X0 G0
    rw [h0, map_zero] at h1
    have h01 : (⟨0, hp0⟩ : Fin p) ≠ ⟨1, hp⟩ := by intro h; simp [Fin.ext_iff] at h
    have hXi : X0 i = Pi.single ⟨0, hp0⟩ 1 := by simp [X0]
    have hXj : X0 j = Pi.single ⟨1, hp⟩ 1 := by simp [X0, hij.symm]
    have hni : euclidNormSq (X0 i) = 1 := by rw [hXi, euclidNormSq_piSingle_one]
    have hnj : euclidNormSq (X0 j) = 1 := by rw [hXj, euclidNormSq_piSingle_one]
    have hqi : atomScore X0 (Matrix.of G0) i = 1 := by
      unfold atomScore
      rw [hXi]
      simp [G0, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hqj : atomScore X0 (Matrix.of G0) j = 0 := by
      unfold atomScore
      rw [hXj]
      simp [G0, dotProduct, Matrix.mulVec, Pi.single_apply, h01.symm]
    rw [hqi, hqj, hni, hnj] at h1
    norm_num at h1
  rw [hjoint_eq, ae_map_iff hf_meas.aemeasurable hS_meas]
  filter_upwards [ae_eval_ne_zero (measurePreserving_flatAG k p) P hP_ne,
    ae_prod_fst_row_ne_zero hp0 (gaussMatMeasure p) i,
    ae_prod_fst_row_ne_zero hp0 (gaussMatMeasure p) j] with x hPx hi0 hj0
  obtain ⟨X, G⟩ := x
  change X i ≠ 0 at hi0
  change X j ≠ 0 at hj0
  change atomScore (fun m => unitNormalize (X m)) (Matrix.of G) i ≠
    atomScore (fun m => unitNormalize (X m)) (Matrix.of G) j
  have hsc : ∀ m : Fin k, X m ≠ 0 →
      atomScore (fun r => unitNormalize (X r)) (Matrix.of G) m =
        atomScore X (Matrix.of G) m / euclidNormSq (X m) := by
    intro m hm
    show unitNormalize (X m) ⬝ᵥ (Matrix.of G).mulVec (unitNormalize (X m)) =
      (X m ⬝ᵥ (Matrix.of G).mulVec (X m)) / euclidNormSq (X m)
    rw [unitNormalize_of_ne_zero hm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← euclidNorm_sq, div_eq_mul_inv]
    ring
  have hni_ne : euclidNormSq (X i) ≠ 0 := fun h => hi0 (euclidNormSq_eq_zero.mp h)
  have hnj_ne : euclidNormSq (X j) ≠ 0 := fun h => hj0 (euclidNormSq_eq_zero.mp h)
  intro heq
  rw [hsc i hi0, hsc j hj0, div_eq_div_iff hni_ne hnj_ne] at heq
  apply hPx
  rw [heval_P X G]
  linarith

lemma distinct_scores_ae_rankOne {p k : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ x ∂(jointRankOneMeasure p k),
      ∀ i j : Fin k, i ≠ j →
        atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j := by
  have hp0 : 0 < p := by omega
  suffices h : ∀ i j : Fin k, i ≠ j → ∀ᵐ x ∂(jointRankOneMeasure p k),
      atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [h i j hij] with x hx _ using hx
  intro i j hij
  let μ0 : Measure ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) :=
    (Measure.pi fun _ : Fin k => stdGauss p).prod (stdGauss p)
  let f : (Fin k → Fin p → ℝ) × (Fin p → ℝ) → (Fin k → Fin p → ℝ) × (Fin p → ℝ) :=
    fun x => (fun m => unitNormalize (x.1 m), unitNormalize x.2)
  have hf_meas : Measurable f :=
    ((measurable_normalize_rows k p).comp measurable_fst).prodMk
      ((unitNormalize_measurable p).comp measurable_snd)
  have hjoint_eq : jointRankOneMeasure p k = μ0.map f := by
    unfold jointRankOneMeasure sphereMeasure
    rw [atomsMeasure_eq_map_pi_stdGauss]
    exact Measure.map_prod_map (Measure.pi fun _ : Fin k => stdGauss p) (stdGauss p)
      (measurable_normalize_rows k p) (unitNormalize_measurable p)
  have hcont : ∀ m : Fin k,
      Continuous (fun x : (Fin k → Fin p → ℝ) × (Fin p → ℝ) =>
        atomScore x.1 (rankOneMat x.2) m) := by
    intro m
    unfold atomScore
    simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply]
    fun_prop
  have hS_meas : MeasurableSet {x : (Fin k → Fin p → ℝ) × (Fin p → ℝ) |
      atomScore x.1 (rankOneMat x.2) i ≠ atomScore x.1 (rankOneMat x.2) j} :=
    (isClosed_eq (hcont i) (hcont j)).measurableSet.compl
  let dPoly (m : Fin k) : MvPolynomial ((Fin k × Fin p) ⊕ Fin p) ℝ :=
    (∑ r : Fin p, MvPolynomial.X (Sum.inl (m, r)) * MvPolynomial.X (Sum.inr r)) ^ 2
  let nPoly (m : Fin k) : MvPolynomial ((Fin k × Fin p) ⊕ Fin p) ℝ :=
    ∑ r : Fin p, MvPolynomial.X (Sum.inl (m, r)) ^ 2
  let P : MvPolynomial ((Fin k × Fin p) ⊕ Fin p) ℝ := dPoly i * nPoly j - dPoly j * nPoly i
  have hd : ∀ (X : Fin k → Fin p → ℝ) (u : Fin p → ℝ) (m : Fin k),
      MvPolynomial.eval (flatAR k p (X, u)) (dPoly m) = (X m ⬝ᵥ u) ^ 2 := by
    intro X u m
    simp only [dPoly, map_pow, map_sum, map_mul, MvPolynomial.eval_X, flatAR, Sum.elim_inl,
      Sum.elim_inr, dotProduct]
  have hn : ∀ (X : Fin k → Fin p → ℝ) (u : Fin p → ℝ) (m : Fin k),
      MvPolynomial.eval (flatAR k p (X, u)) (nPoly m) = euclidNormSq (X m) := by
    intro X u m
    simp only [nPoly, map_sum, map_pow, MvPolynomial.eval_X, flatAR, Sum.elim_inl, euclidNormSq]
  have heval_P : ∀ (X : Fin k → Fin p → ℝ) (u : Fin p → ℝ),
      MvPolynomial.eval (flatAR k p (X, u)) P =
        (X i ⬝ᵥ u) ^ 2 * euclidNormSq (X j) - (X j ⬝ᵥ u) ^ 2 * euclidNormSq (X i) := by
    intro X u
    simp only [P, map_sub, map_mul, hd, hn]
  have hP_ne : P ≠ 0 := by
    intro h0
    let X0 : Fin k → Fin p → ℝ :=
      fun m => if m = i then Pi.single ⟨0, hp0⟩ 1 else Pi.single ⟨1, hp⟩ 1
    let u0 : Fin p → ℝ := Pi.single ⟨0, hp0⟩ 1
    have h1 := heval_P X0 u0
    rw [h0, map_zero] at h1
    have h01 : (⟨0, hp0⟩ : Fin p) ≠ ⟨1, hp⟩ := by intro h; simp [Fin.ext_iff] at h
    have hXi : X0 i = Pi.single ⟨0, hp0⟩ 1 := by simp [X0]
    have hXj : X0 j = Pi.single ⟨1, hp⟩ 1 := by simp [X0, hij.symm]
    have hni : euclidNormSq (X0 i) = 1 := by rw [hXi, euclidNormSq_piSingle_one]
    have hnj : euclidNormSq (X0 j) = 1 := by rw [hXj, euclidNormSq_piSingle_one]
    have hdi : X0 i ⬝ᵥ u0 = 1 := by rw [hXi]; simp [u0, dotProduct, Pi.single_apply]
    have hdj : X0 j ⬝ᵥ u0 = 0 := by
      rw [hXj]; simp [u0, dotProduct, Pi.single_apply, h01]
    rw [hdi, hdj, hni, hnj] at h1
    norm_num at h1
  have hnz_u : ∀ᵐ x ∂μ0, x.2 ≠ 0 := by
    rw [ae_iff]
    have hpre : {x : (Fin k → Fin p → ℝ) × (Fin p → ℝ) | ¬ x.2 ≠ 0} =
        Prod.snd ⁻¹' {(0 : Fin p → ℝ)} := by ext x; simp
    rw [hpre, (measurePreserving_snd (μ := Measure.pi fun _ : Fin k => stdGauss p)
      (ν := stdGauss p)).measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact stdGauss_singleton_zero hp0
  rw [hjoint_eq, ae_map_iff hf_meas.aemeasurable hS_meas]
  filter_upwards [ae_eval_ne_zero (measurePreserving_flatAR k p) P hP_ne,
    ae_prod_fst_row_ne_zero hp0 (stdGauss p) i,
    ae_prod_fst_row_ne_zero hp0 (stdGauss p) j, hnz_u] with x hPx hi0 hj0 hu0
  obtain ⟨X, u⟩ := x
  change X i ≠ 0 at hi0
  change X j ≠ 0 at hj0
  change u ≠ 0 at hu0
  change atomScore (fun m => unitNormalize (X m)) (rankOneMat (unitNormalize u)) i ≠
    atomScore (fun m => unitNormalize (X m)) (rankOneMat (unitNormalize u)) j
  have hquad : ∀ a b : Fin p → ℝ, a ⬝ᵥ (rankOneMat b).mulVec a = (a ⬝ᵥ b) ^ 2 :=
    dotProduct_rankOneMat_mulVec
  have hsc : ∀ m : Fin k, X m ≠ 0 →
      atomScore (fun r => unitNormalize (X r)) (rankOneMat (unitNormalize u)) m =
        (X m ⬝ᵥ u) ^ 2 / (euclidNormSq (X m) * euclidNormSq u) := by
    intro m hm
    show unitNormalize (X m) ⬝ᵥ (rankOneMat (unitNormalize u)).mulVec (unitNormalize (X m)) = _
    rw [hquad, unitNormalize_of_ne_zero hm, unitNormalize_of_ne_zero hu0, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← euclidNorm_sq, ← euclidNorm_sq,
      div_eq_mul_inv]
    ring
  have hni_ne : euclidNormSq (X i) ≠ 0 := fun h => hi0 (euclidNormSq_eq_zero.mp h)
  have hnj_ne : euclidNormSq (X j) ≠ 0 := fun h => hj0 (euclidNormSq_eq_zero.mp h)
  have hnu_ne : euclidNormSq u ≠ 0 := fun h => hu0 (euclidNormSq_eq_zero.mp h)
  intro heq
  rw [hsc i hi0, hsc j hj0,
    div_eq_div_iff (mul_ne_zero hni_ne hnu_ne) (mul_ne_zero hnj_ne hnu_ne)] at heq
  have h2 : ((X i ⬝ᵥ u) ^ 2 * euclidNormSq (X j) - (X j ⬝ᵥ u) ^ 2 * euclidNormSq (X i)) *
      euclidNormSq u = 0 := by linear_combination heq
  apply hPx
  rw [heval_P X u]
  exact (mul_eq_zero.mp h2).resolve_right hnu_ne

private lemma prob_eq_one_of_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : ∀ᵐ x ∂μ, x ∈ E) : (μ E).toReal = 1 := by
  have hcompl : μ Eᶜ = 0 := ae_iff.mp hE
  have hle : μ Set.univ ≤ μ E + μ Eᶜ := by
    have : Set.univ ⊆ E ∪ Eᶜ := by intro x _; exact em _
    exact (measure_mono this).trans (measure_union_le E Eᶜ)
  rw [hcompl, add_zero, measure_univ] at hle
  have heq : μ E = 1 := le_antisymm (prob_le_one) hle
  rw [heq]; simp

/-- **C4** (Finite simplex case). For every `p ≥ 2` and `1 ≤ k ≤ p`, almost surely the atoms
    are affinely independent and `𝒦` is their convex hull (the atom simplex), and
    `U_a(p,k) = 1` under either law. -/
theorem finite_simplex_case {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    (∀ᵐ D ∂(atomsMeasure p k),
      AffineIndependent ℝ (fun i : Fin k => rankOneMat (D i)) ∧
      spectrahedron D = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (D i))) ∧
    ∀ law : ObjectiveLaw, probU law p k = 1 := by
  have hp0 : 0 < p := by omega
  have hae_simp : ∀ᵐ D ∂(atomsMeasure p k),
      AffineIndependent ℝ (fun i : Fin k => rankOneMat (D i)) ∧
      spectrahedron D = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (D i)) := by
    filter_upwards [atomsMeasure_ae_mem_unitSphere hp0, vectors_linearIndependent_ae hp hkp] with D hD hli
    exact simplex_of_linearIndependent hD hli
  refine ⟨hae_simp, fun law => ?_⟩
  cases law with
  | gaussian =>
    unfold probU lawProb
    refine prob_eq_one_of_ae (jointGaussMeasure p k) ?_
    have hae_unit : ∀ᵐ x ∂(jointGaussMeasure p k), ∀ i : Fin k, x.1 i ∈ unitSphere p :=
      Measure.quasiMeasurePreserving_fst.ae (atomsMeasure_ae_mem_unitSphere hp0)
    have hae_s : ∀ᵐ x ∂(jointGaussMeasure p k),
        spectrahedron x.1 = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (x.1 i)) :=
      Measure.quasiMeasurePreserving_fst.ae (hae_simp.mono fun _ h => h.2)
    filter_upwards [hae_unit, hae_s, distinct_scores_ae_gaussian hp] with x hunit hs hdist
    exact uniquelyRecoversTop_of_simplex_distinct hk hunit hs hdist
  | rankOne =>
    unfold probU lawProb
    refine prob_eq_one_of_ae (jointRankOneMeasure p k) ?_
    have hae_unit : ∀ᵐ x ∂(jointRankOneMeasure p k), ∀ i : Fin k, x.1 i ∈ unitSphere p :=
      Measure.quasiMeasurePreserving_fst.ae (atomsMeasure_ae_mem_unitSphere hp0)
    have hae_s : ∀ᵐ x ∂(jointRankOneMeasure p k),
        spectrahedron x.1 = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (x.1 i)) :=
      Measure.quasiMeasurePreserving_fst.ae (hae_simp.mono fun _ h => h.2)
    filter_upwards [hae_unit, hae_s, distinct_scores_ae_rankOne hp] with x hunit hs hdist
    exact uniquelyRecoversTop_of_simplex_distinct hk hunit hs hdist

/-! ## C5: Finite simplex boundary at `k = p + 1` -/

private noncomputable def bdryAtoms (p : ℕ) : Fin (p + 1) → Fin p → ℝ :=
  fun i r =>
    if h : (i : ℕ) < p then (if (r : ℕ) = (i : ℕ) then 1 else 0) else 1 / Real.sqrt (p : ℝ)

private noncomputable def bdryU (p : ℕ) : Fin p → ℝ :=
  fun r => (if (r : ℕ) < p / 2 then (-1 : ℝ) else 1) / Real.sqrt (p : ℝ)

private noncomputable def bdryWitnessMat {p : ℕ} (D : Fin (p + 1) → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (((p : ℝ) + 1) / (p : ℝ) ^ 2) • (∑ i : Fin p, rankOneMat (D i.castSucc)) -
    (1 / (p : ℝ)) • rankOneMat (D (Fin.last p))

private lemma bdryAtoms_mem_unitSphere {p : ℕ} (hp : 2 ≤ p) (i : Fin (p + 1)) :
    bdryAtoms p i ∈ unitSphere p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [mem_unitSphere_iff]
  unfold euclidNormSq bdryAtoms
  by_cases hi : (i : ℕ) < p
  · simp only [hi, ↓reduceDIte]
    have hsum : ∑ r : Fin p, (if (r : ℕ) = (i : ℕ) then (1 : ℝ) else 0) ^ 2 =
        ∑ r : Fin p, if r = ⟨i.1, hi⟩ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = ⟨i.1, hi⟩
      · subst hr; simp
      · have hne : (r : ℕ) ≠ (i : ℕ) := fun h => hr (Fin.ext h)
        simp [hr, hne]
    rw [hsum]; simp
  · simp only [hi, ↓reduceDIte, div_pow, one_pow, Real.sq_sqrt (le_of_lt hp_pos)]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp [ne_of_gt hp_pos]

private lemma bdryU_mem_unitSphere {p : ℕ} (hp : 2 ≤ p) : bdryU p ∈ unitSphere p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [mem_unitSphere_iff]
  unfold euclidNormSq bdryU
  have hterm : ∀ r : Fin p,
      ((if (r : ℕ) < p / 2 then (-1 : ℝ) else 1) / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by
    intro r
    split_ifs <;> rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)] <;> norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [ne_of_gt hp_pos]

private lemma bdryU_sum_sq_le {p : ℕ} (hp : 2 ≤ p) :
    (∑ r : Fin p, bdryU p r) ^ 2 ≤ 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsum_sign : ∑ r : Fin p, (if (r : ℕ) < p / 2 then (-1 : ℝ) else 1) =
      (p : ℝ) - 2 * ((p / 2 : ℕ) : ℝ) := by
    have hsplit : ∑ r : Fin p, (if (r : ℕ) < p / 2 then (-1 : ℝ) else 1) =
        ∑ r : Fin p, ((1 : ℝ) - if (r : ℕ) < p / 2 then 2 else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun r : Fin p => (r : ℕ) < p / 2)).card = p / 2 := by
      have hsub : (Finset.univ.filter (fun r : Fin p => (r : ℕ) < p / 2)).card =
          (Finset.range (p / 2)).card := by
        refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro n hn
          have hnp : n < p := lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.div_le_self p 2)
          exact ⟨⟨n, hnp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
      rw [hsub, Finset.card_range]
    rw [hcard]; ring
  have hdiff : |(p : ℝ) - 2 * ((p / 2 : ℕ) : ℝ)| ≤ 1 := by
    have h1 : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
    have h2 : p ≤ 2 * (p / 2) + 1 := by omega
    have h1R : (2 : ℝ) * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    have h2R : (p : ℝ) ≤ 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  have hsum : ∑ r : Fin p, bdryU p r =
      ((p : ℝ) - 2 * ((p / 2 : ℕ) : ℝ)) / Real.sqrt (p : ℝ) := by
    unfold bdryU
    rw [← Finset.sum_div, hsum_sign]
  rw [hsum, div_pow, Real.sq_sqrt (le_of_lt hp_pos)]
  have hsq : ((p : ℝ) - 2 * ((p / 2 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ((p : ℝ) - 2 * ((p / 2 : ℕ) : ℝ))]
  exact div_le_div_of_nonneg_right hsq (le_of_lt hp_pos)

private lemma bdryWitnessMat_mem_atomSpan_and_trace {p : ℕ} (hp : 2 ≤ p)
    {D : Fin (p + 1) → Fin p → ℝ} (hD : ∀ i, D i ∈ unitSphere p) :
    bdryWitnessMat D ∈ atomSpan D ∧ (bdryWitnessMat D).trace = 1 ∧
    (bdryWitnessMat D).IsHermitian := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  refine ⟨?_, ?_, ?_⟩
  · unfold bdryWitnessMat
    refine Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.subset_span ⟨i.castSucc, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last p, rfl⟩))
  · unfold bdryWitnessMat
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum]
    have hsum : ∑ i : Fin p, (rankOneMat (D i.castSucc)).trace = (p : ℝ) := by
      have : ∀ i : Fin p, (rankOneMat (D i.castSucc)).trace = 1 := fun i => by
        rw [rankOneMat_trace, mem_unitSphere_iff.mp (hD i.castSucc)]
      simp [this]
    rw [hsum, rankOneMat_trace, mem_unitSphere_iff.mp (hD (Fin.last p)), smul_eq_mul, smul_eq_mul]
    field_simp [ne_of_gt hp_pos]
    ring
  · unfold bdryWitnessMat
    have hsum : (∑ i : Fin p, rankOneMat (D i.castSucc)).IsHermitian :=
      Finset.sum_induction _ (fun M : Matrix (Fin p) (Fin p) ℝ => M.IsHermitian) (fun _ _ hx hy => hx.add hy)
        Matrix.isHermitian_zero (fun i _ => rankOneMat_isHermitian _)
    exact (hsum.smul (IsSelfAdjoint.all _)).sub
      ((rankOneMat_isHermitian _).smul (IsSelfAdjoint.all _))

private lemma bdryAtoms_castSucc {p : ℕ} (i r : Fin p) :
    bdryAtoms p i.castSucc r = if r = i then 1 else 0 := by
  simp [bdryAtoms, Fin.ext_iff]

private lemma bdryAtoms_last {p : ℕ} (r : Fin p) :
    bdryAtoms p (Fin.last p) r = (Real.sqrt (p : ℝ))⁻¹ := by
  simp [bdryAtoms]

private lemma bdryWitnessMat_at_center {p : ℕ} (hp : 2 ≤ p) :
    0 < lambdaMin (bdryWitnessMat (bdryAtoms p)) ∧
    sMax (bdryAtoms p) (rankOneMat (bdryU p)) <
      frobInner (rankOneMat (bdryU p)) (bdryWitnessMat (bdryAtoms p)) := by
  have hp0 : 0 < p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hs : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp_pos.le]
  have hB_eq : bdryWitnessMat (bdryAtoms p) =
      (((p : ℝ) + 1) / (p : ℝ) ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) -
        (1 / (p : ℝ) ^ 2) • Matrix.of (fun _ _ : Fin p => (1 : ℝ)) := by
    ext a b
    have hsum : ∑ i : Fin p, (if a = i then (1 : ℝ) else 0) * (if b = i then (1 : ℝ) else 0) =
        if a = b then 1 else 0 := by
      rw [Finset.sum_eq_single a (fun i _ hia => by simp [Ne.symm hia])
        (fun h => absurd (Finset.mem_univ a) h)]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    simp only [bdryWitnessMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.one_apply, Matrix.of_apply, rankOneMat, smul_eq_mul, bdryAtoms_castSucc,
      bdryAtoms_last, hs, hsum]
    ring
  have hquad : ∀ v : Fin p → ℝ,
      v ⬝ᵥ (bdryWitnessMat (bdryAtoms p)).mulVec v =
        (((p : ℝ) + 1) / (p : ℝ) ^ 2) * euclidNormSq v -
          (1 / (p : ℝ) ^ 2) * (∑ r : Fin p, v r) ^ 2 := by
    intro v
    rw [hB_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← euclidNormSq_eq_dotProduct]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
    rw [sq, Finset.sum_mul]
  constructor
  · have hge : 1 / (p : ℝ) ^ 2 ≤ lambdaMin (bdryWitnessMat (bdryAtoms p)) := by
      rw [le_lambdaMin_iff hp0]
      intro v hv
      rw [hquad v, mem_unitSphere_iff.mp hv]
      have hcs : (∑ r : Fin p, v r) ^ 2 ≤ (p : ℝ) * ∑ r : Fin p, (v r) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p))) (f := v)
      have hsum1 : ∑ r : Fin p, (v r) ^ 2 = 1 := mem_unitSphere_iff.mp hv
      rw [hsum1, mul_one] at hcs
      have hdiv : (1 / (p : ℝ) ^ 2) * (∑ r : Fin p, v r) ^ 2 ≤ (1 / (p : ℝ) ^ 2) * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have hring : (((p : ℝ) + 1) / (p : ℝ) ^ 2) * 1 - (1 / (p : ℝ) ^ 2) * (p : ℝ) =
          1 / (p : ℝ) ^ 2 := by field_simp [ne_of_gt hp_pos]; ring
      linarith
    exact lt_of_lt_of_le (by positivity) hge
  · have hsmax_le : sMax (bdryAtoms p) (rankOneMat (bdryU p)) ≤ 1 / (p : ℝ) := by
      unfold sMax
      refine ciSup_le fun i => ?_
      have hsc : atomScore (bdryAtoms p) (rankOneMat (bdryU p)) i =
          (bdryAtoms p i ⬝ᵥ bdryU p) ^ 2 := dotProduct_rankOneMat_mulVec _ _
      rw [hsc]
      by_cases hi : (i : ℕ) < p
      · have hdot : bdryAtoms p i ⬝ᵥ bdryU p = bdryU p ⟨i.1, hi⟩ := by
          simp only [dotProduct, bdryAtoms, hi, ↓reduceDIte]
          have hterm : ∀ r : Fin p,
              (if (r : ℕ) = (i : ℕ) then (1 : ℝ) else 0) * bdryU p r =
                if r = ⟨i.1, hi⟩ then bdryU p r else 0 := by
            intro r
            by_cases hr : r = ⟨i.1, hi⟩
            · subst hr; simp
            · have hne : (r : ℕ) ≠ (i : ℕ) := fun h => hr (Fin.ext h)
              simp [hr, hne]
          simp_rw [hterm]; simp
        rw [hdot]
        unfold bdryU
        split_ifs <;> rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)] <;> norm_num
      · have hdot : bdryAtoms p i ⬝ᵥ bdryU p =
            (1 / Real.sqrt (p : ℝ)) * ∑ r : Fin p, bdryU p r := by
          simp only [dotProduct, bdryAtoms, hi, ↓reduceDIte, Finset.mul_sum]
        rw [hdot, mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hp_pos)]
        have hle := mul_le_mul_of_nonneg_left (bdryU_sum_sq_le hp) (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
        have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 := by
          have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
          exact div_le_one_of_le₀ this (le_of_lt hp_pos)
        calc (1 / (p : ℝ)) * (∑ r : Fin p, bdryU p r) ^ 2
            ≤ (1 / (p : ℝ)) * (1 / (p : ℝ)) := hle
          _ ≤ 1 * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right h1p (by positivity)
          _ = 1 / (p : ℝ) := one_mul _
    have hval : 1 / (p : ℝ) < frobInner (rankOneMat (bdryU p)) (bdryWitnessMat (bdryAtoms p)) := by
      rw [frobInner_comm, frobInner_rankOneMat, hquad (bdryU p),
        mem_unitSphere_iff.mp (bdryU_mem_unitSphere hp), mul_one]
      have hle := mul_le_mul_of_nonneg_left (bdryU_sum_sq_le hp) (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hstrict : 1 / (p : ℝ) < ((p : ℝ) + 1) / (p : ℝ) ^ 2 - (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) := by
        have hdiff : ((p : ℝ) + 1) / (p : ℝ) ^ 2 - (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) - 1 / (p : ℝ) =
            ((p : ℝ) - 1) / (p : ℝ) ^ 3 := by
          field_simp [ne_of_gt hp_pos]; ring
        have hpos : 0 < ((p : ℝ) - 1) / (p : ℝ) ^ 3 := div_pos (by linarith) (by positivity)
        linarith
      linarith
    exact lt_of_le_of_lt hsmax_le hval

private lemma continuousAt_unitNormalize {p : ℕ} {x : Fin p → ℝ} (hx : x ≠ 0) :
    ContinuousAt (unitNormalize (p := p)) x := by
  have hnorm_pos : 0 < euclidNorm x := euclidNorm_pos_of_ne_zero hx
  have hcont_fn : ContinuousAt (fun g : Fin p → ℝ => (euclidNorm g)⁻¹ • g) x :=
    ((euclidNorm_continuous p).continuousAt.inv₀ (ne_of_gt hnorm_pos)).smul continuousAt_id
  refine hcont_fn.congr ?_
  have hopen : IsOpen {g : Fin p → ℝ | euclidNorm g ≠ 0} :=
    isOpen_ne.preimage (euclidNorm_continuous p)
  filter_upwards [hopen.mem_nhds (ne_of_gt hnorm_pos)] with g hg
  have hne : g ≠ 0 := fun h0 => hg (by simp [h0, euclidNorm, euclidNormSq])
  exact (unitNormalize_of_ne_zero hne).symm

private lemma continuous_rankOneMat (p : ℕ) :
    Continuous (fun d : Fin p → ℝ => rankOneMat d) :=
  continuous_matrix fun a b => by
    simp only [rankOneMat, Matrix.of_apply]
    exact (continuous_apply a).mul (continuous_apply b)

private lemma continuous_bdryWitnessMat (p : ℕ) :
    Continuous (fun D : Fin (p + 1) → Fin p → ℝ => bdryWitnessMat D) := by
  have hr := continuous_rankOneMat p
  have h1 : Continuous (fun D : Fin (p + 1) → Fin p → ℝ =>
      ∑ i : Fin p, rankOneMat (D (Fin.castSucc i))) :=
    continuous_finsetSum _ fun i _ => hr.comp (continuous_apply (Fin.castSucc i))
  have h2 : Continuous (fun D : Fin (p + 1) → Fin p → ℝ => rankOneMat (D (Fin.last p))) :=
    hr.comp (continuous_apply (Fin.last p))
  unfold bdryWitnessMat
  exact ((continuous_const : Continuous fun _ : Fin (p + 1) → Fin p → ℝ => (_ : ℝ)).smul h1).sub
    ((continuous_const : Continuous fun _ : Fin (p + 1) → Fin p → ℝ => (_ : ℝ)).smul h2)

private lemma continuous_frobInner_pair (p : ℕ) :
    Continuous (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      frobInner z.1 z.2) := by
  simp only [frobInner_eq_sum]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_fst.matrix_elem a b).mul (continuous_snd.matrix_elem a b)

private lemma continuous_atomScore {k p : ℕ} (i : Fin k) :
    Continuous (fun z : (Fin k → Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ =>
      atomScore z.1 z.2 i) := by
  unfold atomScore
  simp only [dotProduct, Matrix.mulVec]
  have hi : ∀ r : Fin p,
      Continuous (fun z : (Fin k → Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ => z.1 i r) :=
    fun r => (continuous_apply r).comp ((continuous_apply i).comp continuous_fst)
  have hm : ∀ a b : Fin p,
      Continuous (fun z : (Fin k → Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ => z.2 a b) :=
    fun a b => continuous_snd.matrix_elem a b
  exact continuous_finsetSum _ fun a _ =>
    (hi a).mul (continuous_finsetSum _ fun b _ => (hm a b).mul (hi b))

/-- Points `(D, Y)` at which the boundary witness `bdryWitnessMat D` is strictly positive
definite and beats every atom score of the objective `Gm Y`. -/
private noncomputable def bdryGood {p : ℕ} {Y₂ : Type*} (Gm : Y₂ → Matrix (Fin p) (Fin p) ℝ) :
    Set ((Fin (p + 1) → Fin p → ℝ) × Y₂) :=
  {y | 0 < lambdaMin (bdryWitnessMat y.1)} ∩
    ⋂ i, {y | atomScore y.1 (Gm y.2) i < frobInner (Gm y.2) (bdryWitnessMat y.1)}

/-- Points whose `p + 1` atoms are all unit vectors. -/
private def bdryUnit (p : ℕ) (Y₂ : Type*) : Set ((Fin (p + 1) → Fin p → ℝ) × Y₂) :=
  {y | ∀ i, y.1 i ∈ unitSphere p}

private lemma isOpen_bdryGood {p : ℕ} {Y₂ : Type*} [TopologicalSpace Y₂]
    {Gm : Y₂ → Matrix (Fin p) (Fin p) ℝ} (hGm : Continuous Gm) :
    IsOpen (bdryGood (p := p) Gm) := by
  have hB : Continuous (fun y : (Fin (p + 1) → Fin p → ℝ) × Y₂ => bdryWitnessMat y.1) :=
    (continuous_bdryWitnessMat p).comp continuous_fst
  have hG : Continuous (fun y : (Fin (p + 1) → Fin p → ℝ) × Y₂ => Gm y.2) :=
    hGm.comp continuous_snd
  unfold bdryGood
  refine (isOpen_lt continuous_const ((lambdaMin_continuous p).comp hB)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ?_ ?_)
  · exact (continuous_atomScore (p := p) i).comp (continuous_fst.prodMk hG)
  · exact (continuous_frobInner_pair p).comp (hG.prodMk hB)

private lemma isClosed_bdryUnit (p : ℕ) (Y₂ : Type*) [TopologicalSpace Y₂] :
    IsClosed (bdryUnit p Y₂) := by
  have h : bdryUnit p Y₂ =
      ⋂ i, (fun y : (Fin (p + 1) → Fin p → ℝ) × Y₂ => y.1 i) ⁻¹' unitSphere p := by
    ext y
    simp [bdryUnit]
  rw [h]
  exact isClosed_iInter fun i =>
    (isClosed_eq (euclidNorm_continuous p) continuous_const).preimage
      ((continuous_apply i).comp continuous_fst)

private lemma not_recovers_of_bdryGood {p : ℕ} (hp : 2 ≤ p) {D : Fin (p + 1) → Fin p → ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hD : ∀ i, D i ∈ unitSphere p)
    (hlam : 0 < lambdaMin (bdryWitnessMat D))
    (hsc : ∀ i, atomScore D G i < frobInner G (bdryWitnessMat D)) :
    ¬ RecoversAnAtom D G := by
  rintro ⟨j, hj⟩
  obtain ⟨hspan, htr, hherm⟩ := bdryWitnessMat_mem_atomSpan_and_trace hp hD
  have hpsd : (bdryWitnessMat D).PosSemidef :=
    (posSemidef_iff_lambdaMin_nonneg (by omega) hherm).mpr hlam.le
  have hle := hj _ ⟨hspan, htr, hpsd⟩
  rw [frobInner_rankOneMat] at hle
  exact (not_lt.mpr hle) (hsc j)

/-- The boundary argument for a law pushed forward from a measure charging every open set:
if the pushforward map is continuous at a point sent to the boundary configuration
`(bdryAtoms p, rankOneMat (bdryU p))`, then recovery fails with positive probability. -/
private lemma bdry_prob_lt_one {p : ℕ} (hp : 2 ≤ p) {X Y₂ : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y₂] [MeasurableSpace Y₂]
    [OpensMeasurableSpace Y₂] [SecondCountableTopology Y₂]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → (Fin (p + 1) → Fin p → ℝ) × Y₂} (hf : Measurable f)
    (hsph : ∀ x i, (f x).1 i ∈ unitSphere p)
    {Gm : Y₂ → Matrix (Fin p) (Fin p) ℝ} (hGm : Continuous Gm)
    {x0 : X} (hf0 : ContinuousAt f x0) (hx0 : (f x0).1 = bdryAtoms p)
    (hG0 : Gm (f x0).2 = rankOneMat (bdryU p)) :
    ((μ.map f) {y | RecoversAnAtom y.1 (Gm y.2)}).toReal < 1 := by
  have hcenter := bdryWitnessMat_at_center hp
  have hWo : IsOpen (bdryGood (p := p) Gm) := isOpen_bdryGood hGm
  have hm : MeasurableSet (bdryUnit p Y₂ ∩ bdryGood Gm) :=
    (isClosed_bdryUnit p Y₂).measurableSet.inter hWo.measurableSet
  have hsub : {y : (Fin (p + 1) → Fin p → ℝ) × Y₂ | RecoversAnAtom y.1 (Gm y.2)} ⊆
      (bdryUnit p Y₂ ∩ bdryGood Gm)ᶜ := by
    rintro y hy ⟨hU, hG⟩
    unfold bdryGood at hG
    have h2 : ∀ i, atomScore y.1 (Gm y.2) i < frobInner (Gm y.2) (bdryWitnessMat y.1) :=
      fun i => Set.mem_iInter.mp hG.2 i
    exact not_recovers_of_bdryGood (G := Gm y.2) hp hU hG.1 h2 hy
  have hpre : f ⁻¹' (bdryUnit p Y₂ ∩ bdryGood Gm) = f ⁻¹' bdryGood Gm := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨hsph x, h⟩⟩
  have hx0W : f x0 ∈ bdryGood Gm := by
    unfold bdryGood
    refine Set.mem_inter ?_ (Set.mem_iInter.mpr fun i => ?_)
    · show 0 < lambdaMin (bdryWitnessMat (f x0).1)
      rw [hx0]
      exact hcenter.1
    · show atomScore (f x0).1 (Gm (f x0).2) i < frobInner (Gm (f x0).2) (bdryWitnessMat (f x0).1)
      rw [hx0, hG0]
      exact lt_of_le_of_lt (atomScore_le_sMax _ _ i) hcenter.2
  have hnhds : f ⁻¹' bdryGood Gm ∈ nhds x0 := hf0.preimage_mem_nhds (hWo.mem_nhds hx0W)
  have hpos : 0 < μ (f ⁻¹' bdryGood Gm) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨x0, mem_interior_iff_mem_nhds.mpr hnhds⟩)
      (measure_mono interior_subset)
  have hWm : MeasurableSet (f ⁻¹' bdryGood Gm) := hf hWo.measurableSet
  have hlt : μ.map f {y | RecoversAnAtom y.1 (Gm y.2)} < 1 := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.map_apply hf hm.compl, Set.preimage_compl, hpre, prob_compl_eq_one_sub hWm]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have h1 :=
    (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hlt
  rwa [ENNReal.toReal_one] at h1

/-- **C5** (Finite simplex case, boundary). For every `p ≥ 2` at `k = p + 1`,
    `R_a(p, p + 1) < 1` under either law. -/
theorem boundary_k_eq_p_add_one (law : ObjectiveLaw) {p : ℕ} (hp : 2 ≤ p) :
    probR law p (p + 1) < 1 := by
  have hp0 : 0 < p := by omega
  have hbdry_nz : ∀ i : Fin (p + 1), bdryAtoms p i ≠ 0 := fun i h0 => by
    have h1 := mem_unitSphere_iff.mp (bdryAtoms_mem_unitSphere hp i)
    rw [h0, euclidNormSq_eq_zero.mpr rfl] at h1
    norm_num at h1
  have hbdry_norm : ∀ i : Fin (p + 1), unitNormalize (bdryAtoms p i) = bdryAtoms p i := by
    intro i
    have h1 : euclidNorm (bdryAtoms p i) = 1 := bdryAtoms_mem_unitSphere hp i
    rw [unitNormalize_of_ne_zero (hbdry_nz i), h1, inv_one, one_smul]
  have hN0 : (fun i => unitNormalize (bdryAtoms p i)) = bdryAtoms p := funext hbdry_norm
  have hcontN : ContinuousAt (fun X : Fin (p + 1) → Fin p → ℝ => fun i => unitNormalize (X i))
      (bdryAtoms p) :=
    continuousAt_pi.mpr fun i =>
      (continuousAt_unitNormalize (hbdry_nz i)).comp_of_eq (continuous_apply i).continuousAt rfl
  have hsphN : ∀ (X : Fin (p + 1) → Fin p → ℝ) i, unitNormalize (X i) ∈ unitSphere p :=
    fun X i => unitNormalize_mem_unitSphere hp0 (X i)
  have : (Measure.pi fun _ : Fin (p + 1) => stdGauss p).IsOpenPosMeasure :=
    @Measure.pi.isOpenPosMeasure (Fin (p + 1)) (fun _ => Fin p → ℝ) _ _ (fun _ => stdGauss p)
      (fun _ => inferInstance) _ (fun _ => stdGauss_isOpenPosMeasure p)
  cases law with
  | gaussian =>
    unfold probR lawProb
    have hjoint : jointGaussMeasure p (p + 1) =
        ((Measure.pi fun _ : Fin (p + 1) => stdGauss p).prod (gaussMatMeasure p)).map
          (Prod.map (fun X : Fin (p + 1) → Fin p → ℝ => fun i => unitNormalize (X i)) id) := by
      unfold jointGaussMeasure
      rw [atomsMeasure_eq_map_pi_stdGauss]
      have h1 := Measure.map_prod_map (Measure.pi fun _ : Fin (p + 1) => stdGauss p)
        (gaussMatMeasure p) (measurable_normalize_rows (p + 1) p) measurable_id
      rw [Measure.map_id] at h1
      exact h1
    rw [hjoint]
    exact bdry_prob_lt_one hp _ ((measurable_normalize_rows (p + 1) p).prodMap measurable_id)
      (fun x i => hsphN x.1 i) (Gm := fun M => Matrix.of M) (Continuous.matrixOf continuous_id)
      (x0 := (bdryAtoms p, fun a b => bdryU p a * bdryU p b))
      (hcontN.prodMap continuousAt_id) hN0 rfl
  | rankOne =>
    unfold probR lawProb
    have hu_nz : bdryU p ≠ 0 := fun h0 => by
      have h1 := mem_unitSphere_iff.mp (bdryU_mem_unitSphere hp)
      rw [h0, euclidNormSq_eq_zero.mpr rfl] at h1
      norm_num at h1
    have hu_norm : unitNormalize (bdryU p) = bdryU p := by
      have h1 : euclidNorm (bdryU p) = 1 := bdryU_mem_unitSphere hp
      rw [unitNormalize_of_ne_zero hu_nz, h1, inv_one, one_smul]
    have hjoint : jointRankOneMeasure p (p + 1) =
        ((Measure.pi fun _ : Fin (p + 1) => stdGauss p).prod (stdGauss p)).map
          (Prod.map (fun X : Fin (p + 1) → Fin p → ℝ => fun i => unitNormalize (X i))
            unitNormalize) := by
      unfold jointRankOneMeasure sphereMeasure
      rw [atomsMeasure_eq_map_pi_stdGauss]
      exact Measure.map_prod_map _ _ (measurable_normalize_rows (p + 1) p)
        (unitNormalize_measurable p)
    rw [hjoint]
    exact bdry_prob_lt_one hp _
      ((measurable_normalize_rows (p + 1) p).prodMap (unitNormalize_measurable p))
      (fun x i => hsphN x.1 i) (Gm := rankOneMat) (continuous_rankOneMat p)
      (x0 := (bdryAtoms p, bdryU p))
      (hcontN.prodMap (continuousAt_unitNormalize hu_nz)) hN0
      (by show rankOneMat (unitNormalize (bdryU p)) = rankOneMat (bdryU p); rw [hu_norm])

end OverICARecoveryThreshold
