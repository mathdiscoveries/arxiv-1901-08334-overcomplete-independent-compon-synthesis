/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.Program
public import OverICARecoveryThreshold.GaussianMoments
public import Mathlib.Topology.Instances.Matrix

/-!
# Part 2 bridge: an open strict-witness set and Fubini slice bounds

Deterministic and measure-theoretic glue for Part 2 (C6):
- `strictSet Gm`: an open set of configurations `(D, y)` admitting a matrix
  `A = ∑ cᵢ dᵢdᵢᵀ` with `λ_min(A) > 0`, `tr A > 0` and `sᵢ · tr A < ⟨G, A⟩` for every
  atom score `sᵢ`. Every point of it has `StrictPDBeatsAtoms`, hence no recovered atom.
- `lawBounds_of_raw_bound`: a bound on the raw-coordinate measure of the complement of
  `strictSet` yields both conclusions of C6.
- `prod_le_of_slice_snd` / `prod_le_of_slice_fst`: Fubini slice bounds for measurable sets.
- `mem_strictSet_of_witness`: the deterministic score reduction of Section 6.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### Continuity helpers -/

lemma fw_continuous_rankOneMat (p : ℕ) : Continuous (fun d : Fin p → ℝ => rankOneMat d) :=
  continuous_matrix fun a b => by
    simp only [rankOneMat, Matrix.of_apply]
    exact (continuous_apply a).mul (continuous_apply b)

lemma fw_continuous_frobInner_pair (p : ℕ) :
    Continuous (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      frobInner z.1 z.2) := by
  simp only [frobInner_eq_sum]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_fst.matrix_elem a b).mul (continuous_snd.matrix_elem a b)

lemma fw_continuous_atomScore {k p : ℕ} (i : Fin k) :
    Continuous (fun z : (Fin k → Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ =>
      atomScore z.1 z.2 i) := by
  unfold atomScore
  simp only [dotProduct, Matrix.mulVec]
  have hi : ∀ r : Fin p, Continuous
      (fun z : (Fin k → Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ => z.1 i r) :=
    fun r => (continuous_apply r).comp ((continuous_apply i).comp continuous_fst)
  have hm : ∀ a b : Fin p, Continuous
      (fun z : (Fin k → Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ => z.2 a b) :=
    fun a b => continuous_snd.matrix_elem a b
  exact continuous_finsetSum _ fun a _ =>
    (hi a).mul (continuous_finsetSum _ fun b _ => (hm a b).mul (hi b))

/-! ### Raw Gaussian rows and their normalisation -/

/-- Normalise every row of a raw sample `X`. -/
noncomputable def normRows {k p : ℕ} (X : Fin k → Fin p → ℝ) : Fin k → Fin p → ℝ :=
  fun i => unitNormalize (X i)

lemma measurable_normRows (k p : ℕ) : Measurable (normRows (k := k) (p := p)) :=
  measurable_pi_iff.mpr fun i => (unitNormalize_measurable p).comp (measurable_pi_apply i)

/-- `k` i.i.d. standard Gaussian rows in `ℝ^p`. -/
noncomputable def rawAtomsMeasure (p k : ℕ) : Measure (Fin k → Fin p → ℝ) :=
  Measure.pi fun _ : Fin k => stdGauss p

instance rawAtomsMeasure_isProb (p k : ℕ) : IsProbabilityMeasure (rawAtomsMeasure p k) := by
  unfold rawAtomsMeasure; infer_instance

lemma atomsMeasure_eq_map_raw (p k : ℕ) :
    atomsMeasure p k = (rawAtomsMeasure p k).map normRows := by
  unfold atomsMeasure sphereMeasure rawAtomsMeasure
  exact (MeasureTheory.Measure.pi_map_pi fun _ => (unitNormalize_measurable p).aemeasurable).symm

lemma jointGaussMeasure_eq_map_raw (p k : ℕ) :
    jointGaussMeasure p k =
      ((rawAtomsMeasure p k).prod (gaussMatMeasure p)).map (Prod.map normRows id) := by
  unfold jointGaussMeasure
  rw [atomsMeasure_eq_map_raw]
  have h1 := Measure.map_prod_map (rawAtomsMeasure p k) (gaussMatMeasure p)
    (measurable_normRows k p) measurable_id
  rw [Measure.map_id] at h1
  exact h1

lemma jointRankOneMeasure_eq_map_raw (p k : ℕ) :
    jointRankOneMeasure p k =
      ((rawAtomsMeasure p k).prod (stdGauss p)).map (Prod.map normRows unitNormalize) := by
  unfold jointRankOneMeasure
  rw [atomsMeasure_eq_map_raw]
  unfold sphereMeasure
  exact Measure.map_prod_map _ _ (measurable_normRows k p) (unitNormalize_measurable p)

/-! ### Elementary rank-one facts -/

lemma rankOneMat_smul' {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    rankOneMat (c • v) = c ^ 2 • rankOneMat v := by
  ext a b
  simp only [rankOneMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

lemma rankOneMat_zero' {p : ℕ} : rankOneMat (0 : Fin p → ℝ) = 0 := by
  ext a b
  simp [rankOneMat]

lemma dot_rankOneMat_mulVec {p : ℕ} (a b : Fin p → ℝ) :
    a ⬝ᵥ (rankOneMat b).mulVec a = (a ⬝ᵥ b) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

lemma frobNormSq_rankOneMat {p : ℕ} (d : Fin p → ℝ) :
    frobNormSq (rankOneMat d) = euclidNormSq d ^ 2 := by
  rw [frobNormSq_eq_sum]
  unfold euclidNormSq
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [rankOneMat, Matrix.of_apply]
  ring

lemma rankOneMat_mem_atomSpan_normRows {k p : ℕ} (X : Fin k → Fin p → ℝ) (i : Fin k) :
    rankOneMat (X i) ∈ atomSpan (normRows X) := by
  by_cases hX : X i = 0
  · rw [hX, rankOneMat_zero']
    exact Submodule.zero_mem _
  · have hpos : euclidNorm (X i) ≠ 0 := (euclidNorm_pos_of_ne_zero hX).ne'
    have hX' : X i = euclidNorm (X i) • normRows X i := by
      unfold normRows
      rw [unitNormalize_of_ne_zero hX, smul_smul, mul_inv_cancel₀ hpos, one_smul]
    rw [hX', rankOneMat_smul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma sum_rankOneMat_mem_atomSpan_normRows {k p : ℕ} (X : Fin k → Fin p → ℝ)
    (c : Fin k → ℝ) : (∑ i, c i • rankOneMat (X i)) ∈ atomSpan (normRows X) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (rankOneMat_mem_atomSpan_normRows X i)

lemma diag_le_of_lambdaMin {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (a : Fin p) :
    lambdaMin A ≤ A a a := by
  have h1 := lambdaMin_mul_le_quadForm A (Pi.single a 1)
  rw [euclidNormSq_piSingle_one, mul_one] at h1
  have h2 : (Pi.single a (1 : ℝ)) ⬝ᵥ A.mulVec (Pi.single a 1) = A a a := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  linarith

lemma trace_pos_of_lambdaMin_pos {p : ℕ} (hp : 0 < p) {A : Matrix (Fin p) (Fin p) ℝ}
    (h : 0 < lambdaMin A) : 0 < A.trace := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  unfold Matrix.trace
  exact Finset.sum_pos (fun a _ => lt_of_lt_of_le h (diag_le_of_lambdaMin A a))
    Finset.univ_nonempty

/-- Splitting `⟨G, B⟩` for Hermitian `B` into the trace-free part and the scalar part. -/
lemma frobInner_eq_traceFree_add {p : ℕ} (G B : Matrix (Fin p) (Fin p) ℝ)
    (hB : B.IsHermitian) :
    frobInner G B = frobInner (traceFreePart G) B + G.trace / (p : ℝ) * B.trace := by
  rw [← frobInner_symPart_left G B hB]
  have h : traceFreePart G + (G.trace / (p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) =
      symPart G := by
    unfold traceFreePart
    exact sub_add_cancel _ _
  rw [← h, frobInner_add_left, frobInner_smul_left, frobInner_one_left]

/-! ### The open strict-witness set -/

/-- The open strict-witness condition on a candidate matrix `A`. -/
def condM {p k : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (D : Fin k → Fin p → ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  0 < lambdaMin A ∧ 0 < A.trace ∧ ∀ i, atomScore D G i * A.trace < frobInner G A

/-- Configurations admitting a strict witness in the span of the atoms. -/
def strictSet {p k : ℕ} {Y : Type*} (Gm : Y → Matrix (Fin p) (Fin p) ℝ) :
    Set ((Fin k → Fin p → ℝ) × Y) :=
  ⋃ c : Fin k → ℝ, {y | condM (∑ i, c i • rankOneMat (y.1 i)) y.1 (Gm y.2)}

lemma isOpen_strictSet {p k : ℕ} {Y : Type*} [TopologicalSpace Y]
    {Gm : Y → Matrix (Fin p) (Fin p) ℝ} (hGm : Continuous Gm) :
    IsOpen (strictSet (k := k) Gm) := by
  refine isOpen_iUnion fun c => ?_
  have hA : Continuous (fun y : (Fin k → Fin p → ℝ) × Y => ∑ i, c i • rankOneMat (y.1 i)) :=
    continuous_finsetSum _ fun i _ => (continuous_const_smul (c i)).comp
      ((fw_continuous_rankOneMat p).comp ((continuous_apply i).comp continuous_fst))
  have htr : Continuous
      (fun y : (Fin k → Fin p → ℝ) × Y => (∑ i, c i • rankOneMat (y.1 i)).trace) :=
    hA.matrix_trace
  have hG : Continuous (fun y : (Fin k → Fin p → ℝ) × Y => Gm y.2) := hGm.comp continuous_snd
  have hsc : ∀ i : Fin k,
      Continuous (fun y : (Fin k → Fin p → ℝ) × Y => atomScore y.1 (Gm y.2) i) :=
    fun i => (fw_continuous_atomScore i).comp (continuous_fst.prodMk hG)
  have hfi : Continuous (fun y : (Fin k → Fin p → ℝ) × Y =>
      frobInner (Gm y.2) (∑ i, c i • rankOneMat (y.1 i))) :=
    (fw_continuous_frobInner_pair p).comp (hG.prodMk hA)
  simp only [condM, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_lt continuous_const ((lambdaMin_continuous p).comp hA)).inter
    ((isOpen_lt continuous_const htr).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt ((hsc i).mul htr) hfi))

lemma strictPD_of_condM {p k : ℕ} (hk : 1 ≤ k) {D : Fin k → Fin p → ℝ}
    {G A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ atomSpan D) (h : condM A D G) :
    StrictPDBeatsAtoms D G := by
  obtain ⟨hlam, htr, hsc⟩ := h
  have hB : A.trace⁻¹ • A ∈ atomSpan D := Submodule.smul_mem _ _ hA
  have hBH : (A.trace⁻¹ • A).IsHermitian := atomSpan_isHermitian hB
  have hquad : ∀ x : Fin p → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A.trace⁻¹ • A).mulVec x := by
    intro x hx
    have h1 := lambdaMin_mul_le_quadForm A x
    have h2 : 0 < euclidNormSq x :=
      lt_of_le_of_ne (euclidNormSq_nonneg x) (fun h0 => hx (euclidNormSq_eq_zero.mp h0.symm))
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr htr) (lt_of_lt_of_le (mul_pos hlam h2) h1)
  have hPD : (A.trace⁻¹ • A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBH, fun x hx => ?_⟩
    simp only [star_trivial]
    exact hquad x hx
  refine ⟨A.trace⁻¹ • A, ⟨hB, ?_, hPD.posSemidef⟩, hPD, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  · obtain ⟨i, hi⟩ := sMax_exists_attained hk D G
    rw [← hi, frobInner_smul_right]
    have h1 : atomScore D G i < frobInner G A / A.trace := (lt_div_iff₀ htr).mpr (hsc i)
    rwa [div_eq_inv_mul] at h1

lemma not_recovers_of_strictPD {p k : ℕ} {D : Fin k → Fin p → ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} (h : StrictPDBeatsAtoms D G) : ¬ RecoversAnAtom D G := by
  rintro ⟨j, hj⟩
  obtain ⟨B, hB, -, hlt⟩ := h
  have h1 := hj B hB
  have h2 := atomScore_le_sMax D G j
  rw [frobInner_rankOneMat] at h1
  unfold atomScore at h2
  linarith

lemma strictPD_of_mem_strictSet {p k : ℕ} (hk : 1 ≤ k) {Y : Type*}
    {Gm : Y → Matrix (Fin p) (Fin p) ℝ} {y : (Fin k → Fin p → ℝ) × Y}
    (hy : y ∈ strictSet Gm) : StrictPDBeatsAtoms y.1 (Gm y.2) := by
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hy
  exact strictPD_of_condM hk
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) hc

lemma mem_strictSet_of {p k : ℕ} {Y : Type*} {Gm : Y → Matrix (Fin p) (Fin p) ℝ}
    {y : (Fin k → Fin p → ℝ) × Y} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A ∈ atomSpan y.1) (h : condM A y.1 (Gm y.2)) : y ∈ strictSet Gm := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
  refine Set.mem_iUnion.mpr ⟨c, ?_⟩
  show condM (∑ i, c i • rankOneMat (y.1 i)) y.1 (Gm y.2)
  rw [hc]
  exact h

/-! ### From a raw bound to both conclusions of C6 -/

lemma lawBounds_of_raw_bound {p k : ℕ} (hk : 1 ≤ k) {Xs Y : Type*} [MeasurableSpace Xs]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopology Y]
    (μ : Measure Xs) [IsProbabilityMeasure μ] {f : Xs → (Fin k → Fin p → ℝ) × Y}
    (hf : Measurable f) {Gm : Y → Matrix (Fin p) (Fin p) ℝ} (hGm : Continuous Gm)
    {ε : ℝ} (hε : 0 ≤ ε) (hbad : μ (f ⁻¹' (strictSet Gm)ᶜ) ≤ ENNReal.ofReal ε) :
    1 - ε ≤ ((μ.map f) {y | StrictPDBeatsAtoms y.1 (Gm y.2)}).toReal ∧
      ((μ.map f) {y | RecoversAnAtom y.1 (Gm y.2)}).toReal ≤ ε := by
  have hT : MeasurableSet (strictSet (k := k) Gm) := (isOpen_strictSet hGm).measurableSet
  have hc : (μ.map f) (strictSet Gm)ᶜ ≤ ENNReal.ofReal ε := by
    rw [Measure.map_apply hf hT.compl]
    exact hbad
  have hcR : ((μ.map f) (strictSet Gm)ᶜ).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε hc
  have hsum : (μ.map f) (strictSet Gm) + (μ.map f) (strictSet Gm)ᶜ = 1 := by
    rw [measure_add_measure_compl hT, measure_univ]
  have hsumR : ((μ.map f) (strictSet Gm)).toReal + ((μ.map f) (strictSet Gm)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum,
      ENNReal.toReal_one]
  constructor
  · have hsub : strictSet (k := k) Gm ⊆ {y | StrictPDBeatsAtoms y.1 (Gm y.2)} :=
      fun y hy => strictPD_of_mem_strictSet hk hy
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := μ.map f) hsub)
    linarith
  · have hsub : {y : (Fin k → Fin p → ℝ) × Y | RecoversAnAtom y.1 (Gm y.2)} ⊆
        (strictSet Gm)ᶜ :=
      fun y hy hT' => not_recovers_of_strictPD (strictPD_of_mem_strictSet hk hT') hy
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hcR

/-! ### Fubini slice bounds -/

lemma prod_le_of_slice_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (Yb : Set β) {ε : ENNReal}
    (h : ∀ y, y ∉ Yb → μ ((fun x => (x, y)) ⁻¹' s) ≤ ε) :
    μ.prod ν s ≤ ν Yb + ε := by
  rw [Measure.prod_apply_symm hs]
  have hYm := measurableSet_toMeasurable ν Yb
  calc ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' s) ∂ν
      ≤ ∫⁻ y, ((toMeasurable ν Yb).indicator 1 y + ε) ∂ν := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ toMeasurable ν Yb
        · rw [Set.indicator_of_mem hy, Pi.one_apply]
          exact prob_le_one.trans le_self_add
        · rw [Set.indicator_of_notMem hy, zero_add]
          exact h y (fun hy' => hy (subset_toMeasurable ν Yb hy'))
    _ = ν Yb + ε := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hYm,
          lintegral_const, measure_univ, mul_one, measure_toMeasurable]

lemma prod_le_of_slice_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (Xb : Set α) {ε : ENNReal}
    (h : ∀ x, x ∉ Xb → ν (Prod.mk x ⁻¹' s) ≤ ε) :
    μ.prod ν s ≤ μ Xb + ε := by
  rw [Measure.prod_apply hs]
  have hXm := measurableSet_toMeasurable μ Xb
  calc ∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ
      ≤ ∫⁻ x, ((toMeasurable μ Xb).indicator 1 x + ε) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ toMeasurable μ Xb
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          exact prob_le_one.trans le_self_add
        · rw [Set.indicator_of_notMem hx, zero_add]
          exact h x (fun hx' => hx (subset_toMeasurable μ Xb hx'))
    _ = μ Xb + ε := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hXm,
          lintegral_const, measure_univ, mul_one, measure_toMeasurable]

/-! ### Deterministic score reduction (Section 6) -/

/-- If the witness `A = ∑ cᵢ xᵢxᵢᵀ` satisfies `λ_min(A) > 0`, `tr A ≤ 2p`,
`⟨H, A⟩ ≥ 3t/4` where `traceFreePart G = F • H`, and every centred atom score is small,
then the configuration lies in the strict-witness set. -/
lemma mem_strictSet_of_witness {p k : ℕ} (hp : 0 < p) {Y : Type*}
    {Gm : Y → Matrix (Fin p) (Fin p) ℝ} (X : Fin k → Fin p → ℝ) (y : Y) (c : Fin k → ℝ)
    {H : Matrix (Fin p) (Fin p) ℝ} {F t : ℝ}
    (hS : traceFreePart (Gm y) = F • H) (hF : 0 < F) (ht : 0 ≤ t)
    (hlam : 0 < lambdaMin (∑ i, c i • rankOneMat (X i)))
    (htr : (∑ i, c i • rankOneMat (X i)).trace ≤ 2 * (p : ℝ))
    (hHM : 3 * t / 4 ≤ frobInner H (∑ i, c i • rankOneMat (X i)))
    (hsc : ∀ i, 2 * (p : ℝ) * (atomScore (normRows X) (Gm y) i - (Gm y).trace / (p : ℝ)) <
      F * (3 * t / 4)) :
    (normRows X, y) ∈ strictSet Gm := by
  set A := ∑ i, c i • rankOneMat (X i) with hAdef
  have hAspan : A ∈ atomSpan (normRows X) := sum_rankOneMat_mem_atomSpan_normRows X c
  have hAH : A.IsHermitian := atomSpan_isHermitian hAspan
  have htr0 : 0 < A.trace := trace_pos_of_lambdaMin_pos hp hlam
  refine mem_strictSet_of (y := (normRows X, y)) hAspan ⟨hlam, htr0, fun i => ?_⟩
  show atomScore (normRows X) (Gm y) i * A.trace < frobInner (Gm y) A
  set G := Gm y
  set b := G.trace / (p : ℝ)
  have hd : normRows X i ∈ unitSphere p := unitNormalize_mem_unitSphere hp (X i)
  have hdtr : (rankOneMat (normRows X i)).trace = 1 := by
    rw [rankOneMat_trace]; exact mem_unitSphere_iff.mp hd
  have hscore : atomScore (normRows X) G i =
      frobInner (traceFreePart G) (rankOneMat (normRows X i)) + b := by
    have h1 : atomScore (normRows X) G i = frobInner G (rankOneMat (normRows X i)) := by
      rw [frobInner_rankOneMat]; rfl
    rw [h1, frobInner_eq_traceFree_add G _ (rankOneMat_isHermitian _), hdtr, mul_one]
  have hGA : frobInner G A = F * frobInner H A + b * A.trace := by
    rw [frobInner_eq_traceFree_add G A hAH, hS, frobInner_smul_left]
  set s := frobInner (traceFreePart G) (rankOneMat (normRows X i))
  have hs : 2 * (p : ℝ) * s < F * (3 * t / 4) := by
    have := hsc i
    rw [hscore] at this
    simpa using this
  have hFH : F * (3 * t / 4) ≤ F * frobInner H A := mul_le_mul_of_nonneg_left hHM hF.le
  have hst : s * A.trace < F * frobInner H A := by
    rcases le_or_gt 0 s with h0 | h0
    · have : s * A.trace ≤ s * (2 * (p : ℝ)) := mul_le_mul_of_nonneg_left htr h0
      nlinarith
    · have : s * A.trace < 0 := mul_neg_of_neg_of_pos h0 htr0
      have : 0 ≤ F * (3 * t / 4) := mul_nonneg hF.le (by linarith)
      linarith
  rw [hscore, hGA]
  nlinarith

end OverICARecoveryThreshold
