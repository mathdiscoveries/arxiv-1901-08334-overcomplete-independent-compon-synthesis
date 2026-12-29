/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OverICARecoveryThreshold.GaussianSphere

/-!
# Polynomial zero sets are Gaussian-null; Gaussian product measures charge open sets

Measure plumbing shared by C1, C4 and C5:
- `volume_mvPolynomial_zero_set`: the zero locus of a nonzero real polynomial in `n`
  variables is Lebesgue-null (induction on `n`, Fubini, finitely many roots).
- `piGauss_mvPolynomial_zero_set`: the same locus is null for the i.i.d. standard Gaussian
  product measure on `σ → ℝ`, any finite index type `σ`.
- `ae_eval_ne_zero`: a measure-preserving map to that Gaussian product turns a nonzero
  polynomial into an almost-sure non-vanishing statement.
- `flatAG` and `flatAR` flatten independent standard Gaussian vectors before normalization
  together with an independent matrix or vector of i.i.d. standard Gaussian entries.
  Both maps preserve the product standard Gaussian law.
- `IsOpenPosMeasure` instances for `gaussianReal 0 1`, `stdGauss`, `gaussMatMeasure`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ## Polynomial zero sets -/

lemma continuous_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq => exact (hp.add hq).congr fun x => by simp
  | mul_X p i hp => exact (hp.mul (continuous_apply i)).congr fun x => by simp

lemma measurableSet_mvPolynomial_zero_set {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) :
    MeasurableSet {x : σ → ℝ | MvPolynomial.eval x P = 0} :=
  (isClosed_eq (continuous_mvPolynomial_eval P) continuous_const).measurableSet

lemma volume_mvPolynomial_zero_set :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
      (volume : Measure (Fin n → ℝ)) {x : Fin n → ℝ | MvPolynomial.eval x P = 0} = 0
  | 0, P, hP => by
    have hconst : P = MvPolynomial.C (P.coeff 0) := P.eq_C_of_isEmpty
    have hc : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hconst, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rw [hconst, MvPolynomial.eval_C]
      exact hc
    rw [hempty, measure_empty]
  | n + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [Q] using h0))
    have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hN_zero : (volume : Measure (Fin n → ℝ))
        {y : Fin n → ℝ | MvPolynomial.eval y Q.leadingCoeff = 0} = 0 :=
      volume_mvPolynomial_zero_set Q.leadingCoeff hlead_ne
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S : Set (Fin (n + 1) → ℝ) := {x | MvPolynomial.eval x P = 0}
    let T : Set (ℝ × (Fin n → ℝ)) := {q | (Q.map (MvPolynomial.eval q.2)).eval q.1 = 0}
    have hST : S = e ⁻¹' T := by
      ext x
      simp only [S, T, Set.mem_preimage, Set.mem_setOf_eq]
      have he1 : (e x).1 = x 0 := rfl
      have he2 : (e x).2 = Fin.tail x := Fin.removeNth_zero x
      have h := MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) (x 0) P
      rw [Fin.cons_self_tail] at h
      rw [he1, he2, h]
    have hT_meas : MeasurableSet T := by
      have hS_meas : MeasurableSet S := measurableSet_mvPolynomial_zero_set P
      have hTeq : T = e.symm ⁻¹' S := by
        rw [hST]
        ext q
        simp only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
      rw [hTeq]
      exact e.symm.measurable hS_meas
    rw [show {x : Fin (n + 1) → ℝ | MvPolynomial.eval x P = 0} = S from rfl, hST,
      hmp.measure_preimage hT_meas.nullMeasurableSet]
    rw [Measure.prod_apply_symm hT_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hT_meas)).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hN_zero] with y hy
    have hQy_ne : Q.map (MvPolynomial.eval y) ≠ 0 := by
      intro h0
      have hcoeff : (Q.map (MvPolynomial.eval y)).coeff Q.natDegree = 0 := by
        rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
      exact hy hcoeff
    have hfin : {t : ℝ | (t, y) ∈ T}.Finite := by
      have hsub : {t : ℝ | (t, y) ∈ T} = {t : ℝ | (Q.map (MvPolynomial.eval y)).IsRoot t} := by
        ext t; simp [T, Polynomial.IsRoot]
      rw [hsub]
      exact Polynomial.finite_setOf_isRoot hQy_ne
    exact hfin.measure_zero volume

lemma stdGauss_mvPolynomial_zero_set {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    stdGauss n {x | MvPolynomial.eval x P = 0} = 0 := by
  rw [stdGauss_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (volume_mvPolynomial_zero_set P hP)

lemma piGauss_mvPolynomial_zero_set {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (hP : P ≠ 0) :
    (Measure.pi fun _ : σ => gaussianReal 0 1) {x | MvPolynomial.eval x P = 0} = 0 := by
  classical
  let f : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) f
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : σ => gaussianReal 0 1)
      (stdGauss (Fintype.card σ)) := by
    unfold stdGauss
    exact measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) => gaussianReal 0 1) f
  have heval : ∀ x : σ → ℝ,
      MvPolynomial.eval (Φ x) (MvPolynomial.rename f P) = MvPolynomial.eval x P := by
    intro x
    have hfun : (Φ x ∘ ⇑f) = x := funext fun i => by
      show Φ x (f i) = x i
      exact MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ => ℝ) x i
    rw [MvPolynomial.eval_rename, hfun]
  have hR : MvPolynomial.rename f P ≠ 0 := fun h =>
    hP (MvPolynomial.rename_injective f f.injective (by rw [h, map_zero]))
  have hS : {x : σ → ℝ | MvPolynomial.eval x P = 0} =
      Φ ⁻¹' {z | MvPolynomial.eval z (MvPolynomial.rename f P) = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, heval]
  rw [hS, hmp.measure_preimage (measurableSet_mvPolynomial_zero_set _).nullMeasurableSet]
  exact stdGauss_mvPolynomial_zero_set _ hR

/-- A nonzero polynomial in i.i.d. Gaussian coordinates is almost surely nonzero. -/
lemma ae_eval_ne_zero {α σ : Type*} [MeasurableSpace α] [Fintype σ] {μ : Measure α}
    {e : α → σ → ℝ} (he : MeasurePreserving e μ (Measure.pi fun _ : σ => gaussianReal 0 1))
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) : ∀ᵐ x ∂μ, MvPolynomial.eval (e x) P ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hpre : {x | MvPolynomial.eval (e x) P = 0} =
      e ⁻¹' {z | MvPolynomial.eval z P = 0} := rfl
  rw [hpre, he.measure_preimage (measurableSet_mvPolynomial_zero_set P).nullMeasurableSet]
  exact piGauss_mvPolynomial_zero_set P hP

/-! ## Flattening products of Gaussian vectors into i.i.d. coordinates -/

lemma measurePreserving_uncurry_pi (σ τ : Type*) [Fintype σ] [Fintype τ] (μ : Measure ℝ)
    [SigmaFinite μ] :
    MeasurePreserving (fun X : σ → τ → ℝ => fun ab : σ × τ => X ab.1 ab.2)
      (Measure.pi fun _ : σ => Measure.pi fun _ : τ => μ) (Measure.pi fun _ : σ × τ => μ) := by
  have hmeas : Measurable (fun X : σ → τ → ℝ => fun ab : σ × τ => X ab.1 ab.2) :=
    measurable_pi_iff.mpr fun ab => (measurable_pi_apply ab.2).comp (measurable_pi_apply ab.1)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun X : σ → τ → ℝ => fun ab : σ × τ => X ab.1 ab.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) := by
    ext X
    simp [Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun ab : σ × τ => μ (s ab))).symm

lemma measurePreserving_uncurry_stdGauss (k p : ℕ) :
    MeasurePreserving (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2)
      (Measure.pi fun _ : Fin k => stdGauss p)
      (Measure.pi fun _ : Fin k × Fin p => gaussianReal 0 1) := by
  unfold stdGauss
  exact measurePreserving_uncurry_pi (Fin k) (Fin p) (gaussianReal 0 1)

/-- Coordinates of (atoms, Gaussian matrix), indexed by `(Fin k × Fin p) ⊕ (Fin p × Fin p)`. -/
def flatAG (k p : ℕ) (x : (Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :
    (Fin k × Fin p) ⊕ (Fin p × Fin p) → ℝ :=
  Sum.elim (fun ab => x.1 ab.1 ab.2) (fun ab => x.2 ab.1 ab.2)

lemma measurePreserving_flatAG (k p : ℕ) :
    MeasurePreserving (flatAG k p)
      ((Measure.pi fun _ : Fin k => stdGauss p).prod (gaussMatMeasure p))
      (Measure.pi fun _ : (Fin k × Fin p) ⊕ (Fin p × Fin p) => gaussianReal 0 1) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : (Fin k × Fin p) ⊕ (Fin p × Fin p) => gaussianReal 0 1)).comp
    ((measurePreserving_uncurry_stdGauss k p).prod (measurePreserving_uncurry_stdGauss p p))
  have hf : flatAG k p =
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin k × Fin p) ⊕ (Fin p × Fin p) => ℝ).symm ∘
        Prod.map (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2)
          (fun X : Fin p → Fin p → ℝ => fun ab : Fin p × Fin p => X ab.1 ab.2) := by
    funext x i
    cases i <;> rfl
  rw [hf]
  unfold gaussMatMeasure
  exact h

/-- Coordinates of (atoms, Gaussian vector), indexed by `(Fin k × Fin p) ⊕ Fin p`. -/
def flatAR (k p : ℕ) (x : (Fin k → Fin p → ℝ) × (Fin p → ℝ)) :
    (Fin k × Fin p) ⊕ Fin p → ℝ :=
  Sum.elim (fun ab => x.1 ab.1 ab.2) x.2

lemma measurePreserving_flatAR (k p : ℕ) :
    MeasurePreserving (flatAR k p)
      ((Measure.pi fun _ : Fin k => stdGauss p).prod (stdGauss p))
      (Measure.pi fun _ : (Fin k × Fin p) ⊕ Fin p => gaussianReal 0 1) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : (Fin k × Fin p) ⊕ Fin p => gaussianReal 0 1)).comp
    ((measurePreserving_uncurry_stdGauss k p).prod (MeasurePreserving.id (stdGauss p)))
  have hf : flatAR k p =
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin k × Fin p) ⊕ Fin p => ℝ).symm ∘
        Prod.map (fun X : Fin k → Fin p → ℝ => fun ab : Fin k × Fin p => X ab.1 ab.2) id := by
    funext x i
    cases i <;> rfl
  rw [hf]
  unfold stdGauss at h ⊢
  exact h

/-! ## Gaussian measures charge every nonempty open set -/

instance gaussianReal_isOpenPosMeasure : Measure.IsOpenPosMeasure (gaussianReal (0 : ℝ) 1) :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

instance stdGauss_isOpenPosMeasure (p : ℕ) : Measure.IsOpenPosMeasure (stdGauss p) :=
  Measure.pi.isOpenPosMeasure (fun _ : Fin p => gaussianReal 0 1)

instance gaussMatMeasure_isOpenPosMeasure (p : ℕ) :
    Measure.IsOpenPosMeasure (gaussMatMeasure p) :=
  @Measure.pi.isOpenPosMeasure (Fin p) (fun _ => Fin p → ℝ) _ _ (fun _ => stdGauss p)
    (fun _ => inferInstance) _ (fun _ => stdGauss_isOpenPosMeasure p)

end OverICARecoveryThreshold
