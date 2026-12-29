/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.SphereMoments

/-!
# Lemma 3.4: Unified Weighted Matrix Concentration under Conditioned Laws

Conditioned sphere law `ℙ_cond = ℙ_unif(· | 𝓕)`, the projected unit vectors
`ŷ = Qᵀ d / ‖Qᵀ d‖₂`, a `1/6`-net `𝒩 ⊂ S^{q-1}` with `|𝒩| ≤ 13^q`, the reduction
`‖W‖_op ≤ (3/2) max_{v ∈ 𝒩} |vᵀ W v|`, and the weighted matrix concentration bound
`weighted_matrix_concentration`: under `2 ≤ q ≤ p`, `1 ≤ n`, orthonormal `Q`,
measurable `𝓕` with `1 - ℙ_unif(𝓕) ≤ 1/2`, measurable weights `|w| ≤ θ_*` and
`|w| ≤ g` on `𝓕` with measurable `g ≥ 0` everywhere, integrable `g⁴` and
`𝔼_unif[g⁴] ≤ M₄ / c⁴` (`M₄, c > 0`), and
`n ≤ (θ_*² / √M₄) q c²`, `Pr_cond(‖W‖_op ≥ 1/2) ≤ 2 e^{-q/4}`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Conditioned laws and projected unit vectors -/

/-- `θ_* = 1/96`. -/
noncomputable def thetaStar : ℝ := 1 / 96

/-- Conditioned sphere law `ℙ_cond(·) = ℙ_unif(· | 𝓕)`. -/
noncomputable def condSphereMeasure (p : ℕ) (F : Set (Fin p → ℝ)) : Measure (Fin p → ℝ) :=
  ProbabilityTheory.cond (sphereMeasure p) F

instance condSphereMeasure_isFiniteMeasure (p : ℕ) (F : Set (Fin p → ℝ)) :
    IsFiniteMeasure (condSphereMeasure p F) := by
  unfold condSphereMeasure; infer_instance

/-- `n` i.i.d. draws from the conditioned sphere law. -/
noncomputable def condAtomsMeasure (p n : ℕ) (F : Set (Fin p → ℝ)) :
    Measure (Fin n → Fin p → ℝ) :=
  Measure.pi fun _ : Fin n => condSphereMeasure p F

/-- Projected unit vector `ŷ = Qᵀ d / ‖Qᵀ d‖₂` (the fixed unit vector `e₀` on the null event
`Qᵀ d = 0`). -/
noncomputable def projUnit {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ) (d : Fin p → ℝ) :
    Fin q → ℝ :=
  unitNormalize (Qᵀ.mulVec d)

/-- Entrywise conditional mean `𝔼_cond[w(d) ŷ ŷᵀ]`. -/
noncomputable def condMeanMat {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (w : (Fin p → ℝ) → ℝ) (F : Set (Fin p → ℝ)) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun r c => ∫ d, w d * (projUnit Q d r * projUnit Q d c) ∂(condSphereMeasure p F)

/-- `W = ∑_j (w(d_j) ŷ_j ŷ_jᵀ - 𝔼_cond[w(d_j) ŷ_j ŷ_jᵀ])`. -/
noncomputable def weightedW {p q n : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (w : (Fin p → ℝ) → ℝ) (F : Set (Fin p → ℝ)) (D : Fin n → Fin p → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  ∑ j, w (D j) • rankOneMat (projUnit Q (D j)) - (n : ℝ) • condMeanMat Q w F

lemma projUnit_mem_unitSphere {p q : ℕ} (hq : 0 < q) (Q : Matrix (Fin p) (Fin q) ℝ)
    (d : Fin p → ℝ) : projUnit Q d ∈ unitSphere q :=
  unitNormalize_mem_unitSphere hq _

/-! ## 2. Deterministic matrix helpers -/

lemma opNorm_le_of_forall {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (h : ∀ v ∈ unitSphere p, euclidNorm (A.mulVec v) ≤ t) : opNorm A ≤ t := by
  unfold opNorm
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm (A.mulVec v)} with hS | hS
  · rw [hS, Real.sSup_empty]; exact ht0
  · refine csSup_le hS ?_
    rintro r ⟨v, hv, rfl⟩
    exact h v hv

lemma quadForm_rankOneMat {p : ℕ} (d v : Fin p → ℝ) :
    v ⬝ᵥ (rankOneMat d).mulVec v = (v ⬝ᵥ d) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

lemma quadForm_weighted_sum_rankOne {p n : ℕ} (a : Fin n → ℝ) (y : Fin n → Fin p → ℝ)
    (v : Fin p → ℝ) :
    v ⬝ᵥ (∑ j, a j • rankOneMat (y j)).mulVec v = ∑ j, a j * (v ⬝ᵥ y j) ^ 2 := by
  have hsum : (∑ j, a j • rankOneMat (y j)).mulVec v =
      ∑ j, a j • (rankOneMat (y j)).mulVec v := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hsum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, quadForm_rankOneMat]

lemma quadForm_sum_rankOne {p n : ℕ} (y : Fin n → Fin p → ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (∑ j, rankOneMat (y j)).mulVec v = ∑ j, (v ⬝ᵥ y j) ^ 2 := by
  simpa using quadForm_weighted_sum_rankOne (fun _ => (1 : ℝ)) y v

lemma weighted_sum_rankOne_isHermitian {p n : ℕ} (a : Fin n → ℝ) (y : Fin n → Fin p → ℝ) :
    (∑ j, a j • rankOneMat (y j)).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, rankOneMat,
    Matrix.of_apply, smul_eq_mul, star_trivial]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- `‖∑_j δ_j y_j y_jᵀ‖_op ≤ B ‖∑_j y_j y_jᵀ‖_op` whenever `|δ_j| ≤ B` (the two semidefinite
inequalities `-B ∑ P_j ≼ ∑ δ_j P_j ≼ B ∑ P_j`). -/
theorem opNorm_weighted_rankOne_le {q n : ℕ} (hq : 0 < q) (y : Fin n → Fin q → ℝ)
    (δ : Fin n → ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j, |δ j| ≤ B) :
    opNorm (∑ j, δ j • rankOneMat (y j)) ≤ B * opNorm (∑ j, rankOneMat (y j)) := by
  obtain ⟨x, hx, hxeq⟩ := opNorm_isHermitian_attained hq (weighted_sum_rankOne_isHermitian δ y)
  rw [← hxeq, quadForm_weighted_sum_rankOne]
  have hq1 : ∑ j, (x ⬝ᵥ y j) ^ 2 ≤ opNorm (∑ j, rankOneMat (y j)) := by
    have h := abs_quadForm_le_opNorm (∑ j, rankOneMat (y j)) x
    rw [quadForm_sum_rankOne, mem_unitSphere_iff.mp hx, mul_one] at h
    exact le_trans (le_abs_self _) h
  calc |∑ j, δ j * (x ⬝ᵥ y j) ^ 2|
      ≤ ∑ j, |δ j * (x ⬝ᵥ y j) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, B * (x ⬝ᵥ y j) ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x ⬝ᵥ y j))]
        exact mul_le_mul_of_nonneg_right (hB j) (sq_nonneg _)
    _ = B * ∑ j, (x ⬝ᵥ y j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ B * opNorm (∑ j, rankOneMat (y j)) := mul_le_mul_of_nonneg_left hq1 hB0

/-! ## 3. A `1/6`-net on `S^{q-1}` with `|𝒩| ≤ 13^q` -/

lemma separated_finset_card_le_sixth {p : ℕ} (hp : 0 < p) (S : Finset (Fin p → ℝ))
    (hS_sph : ∀ v ∈ S, v ∈ unitSphere p)
    (hS_sep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → (1 / 6 : ℝ) ≤ euclidNorm (v - w)) :
    S.card ≤ 13 ^ p := by
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin p → ℝ)) (fun v => euclidBall v (1 / 12)) := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro x hxv hxw
    have h1 : euclidNorm (x - v) < 1 / 12 := hxv
    have h2 : euclidNorm (x - w) < 1 / 12 := hxw
    have hsep := hS_sep v hv w hw hvw
    have heq : v - w = (x - w) - (x - v) := by ext r; simp
    have htri : euclidNorm (v - w) ≤ euclidNorm (x - w) + euclidNorm (x - v) := by
      rw [heq]; exact euclidNorm_sub_le _ _
    linarith
  have hsub : (⋃ v ∈ S, euclidBall v (1 / 12)) ⊆ euclidBall (0 : Fin p → ℝ) (13 / 12) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have h1 : euclidNorm (x - v) < 1 / 12 := hxv
    have hv1 : euclidNorm v = 1 := hS_sph v hv
    simp only [euclidBall, Set.mem_ofPred_eq, sub_zero]
    have heq : x = (x - v) + v := by ext r; simp
    have htri : euclidNorm x ≤ euclidNorm (x - v) + euclidNorm v := by
      conv_lhs => rw [heq]
      exact euclidNorm_add_le _ _
    linarith
  have hvol_union : (volume : Measure (Fin p → ℝ)) (⋃ v ∈ S, euclidBall v (1 / 12)) =
      (S.card : ENNReal) *
        (ENNReal.ofReal ((1 / 12 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun v _ => euclidBall_measurableSet v (1 / 12))]
    have hconst : ∀ v ∈ S, (volume : Measure (Fin p → ℝ)) (euclidBall v (1 / 12)) =
        ENNReal.ofReal ((1 / 12 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1) :=
      fun v _ => volume_euclidBall_eq v (by norm_num)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hle : (S.card : ENNReal) *
      (ENNReal.ofReal ((1 / 12 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1)) ≤
      ENNReal.ofReal ((13 / 12 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1) := by
    rw [← hvol_union, ← volume_euclidBall_eq (0 : Fin p → ℝ) (by norm_num : (0 : ℝ) < 13 / 12)]
    exact measure_mono hsub
  have hvol_pos : (volume : Measure (Fin p → ℝ)) (euclidBall (0 : Fin p → ℝ) 1) ≠ 0 :=
    ne_of_gt (volume_euclidBall_unit_pos hp)
  have hvol_top : (volume : Measure (Fin p → ℝ)) (euclidBall (0 : Fin p → ℝ) 1) ≠ ⊤ :=
    volume_euclidBall_unit_ne_top p
  rw [← mul_assoc] at hle
  have hle2 : (S.card : ENNReal) * ENNReal.ofReal ((1 / 12 : ℝ) ^ p) ≤
      ENNReal.ofReal ((13 / 12 : ℝ) ^ p) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos hvol_top).mp hle
  have hreal : ((S.card : ℝ) * (1 / 12 : ℝ) ^ p) ≤ (13 / 12 : ℝ) ^ p := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle2
  have hcardR : (S.card : ℝ) ≤ (13 : ℝ) ^ p := by
    have hpow : (13 / 12 : ℝ) ^ p = (13 : ℝ) ^ p * (1 / 12 : ℝ) ^ p := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow] at hreal
    exact le_of_mul_le_mul_right hreal (by positivity)
  exact_mod_cast hcardR

/-- Existence of a `1/6`-net `𝒩 ⊂ S^{p-1}` of cardinality at most `13^p`. -/
theorem exists_sixth_net {p : ℕ} (hp : 0 < p) :
    ∃ 𝒩 : Finset (Fin p → ℝ),
      (∀ v ∈ 𝒩, v ∈ unitSphere p) ∧
      𝒩.card ≤ 13 ^ p ∧
      ∀ x ∈ unitSphere p, ∃ v ∈ 𝒩, euclidNorm (x - v) ≤ 1 / 6 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ S : Finset (Fin p → ℝ),
      (∀ v ∈ S, v ∈ unitSphere p) ∧
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → (1 / 6 : ℝ) ≤ euclidNorm (v - w)) ∧
      S.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  let N := Nat.findGreatest P (13 ^ p)
  have hPN : P N := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have hNle : N ≤ 13 ^ p := Nat.findGreatest_le (13 ^ p)
  obtain ⟨𝒩, hsph, hsep, hcard⟩ := hPN
  refine ⟨𝒩, hsph, hcard.le.trans hNle, fun x hx => ?_⟩
  by_contra hnot
  push Not at hnot
  have hxnot : x ∉ 𝒩 := by
    intro hmem
    have hlt := hnot x hmem
    rw [sub_self, euclidNorm_eq_zero.mpr rfl] at hlt
    linarith
  let S' := insert x 𝒩
  have hS'_sph : ∀ v ∈ S', v ∈ unitSphere p := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hx
    · exact hsph v hv'
  have hS'_sep : ∀ v ∈ S', ∀ w ∈ S', v ≠ w → (1 / 6 : ℝ) ≤ euclidNorm (v - w) := by
    intro v hv w hw hvw
    rcases Finset.mem_insert.mp hv with hvx | hv' <;> rcases Finset.mem_insert.mp hw with hwx | hw'
    · exact absurd (hvx.trans hwx.symm) hvw
    · rw [hvx]; exact le_of_lt (hnot w hw')
    · rw [hwx, show v - x = -(x - v) by ext r; simp, euclidNorm_neg]
      exact le_of_lt (hnot v hv')
    · exact hsep v hv' w hw' hvw
  have hS'_card : S'.card = N + 1 := by
    rw [Finset.card_insert_of_notMem hxnot, hcard]
  have hle_bound : N + 1 ≤ 13 ^ p :=
    hS'_card ▸ separated_finset_card_le_sixth hp S' hS'_sph hS'_sep
  have hnot_succ : ¬ P (N + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self N) hle_bound
  exact hnot_succ ⟨S', hS'_sph, hS'_sep, hS'_card⟩

/-- Symmetric net reduction on a `1/6`-net: `‖E‖_op ≤ (3/2) t` when `|vᵀ E v| ≤ t` on `𝒩`. -/
lemma opNorm_le_three_halves_net {p : ℕ} (hp : 0 < p) {E : Matrix (Fin p) (Fin p) ℝ}
    (hE : E.IsHermitian) {𝒩 : Finset (Fin p → ℝ)}
    (h𝒩_sph : ∀ v ∈ 𝒩, v ∈ unitSphere p)
    (h𝒩_cov : ∀ x ∈ unitSphere p, ∃ v ∈ 𝒩, euclidNorm (x - v) ≤ 1 / 6)
    {t : ℝ} (ht : ∀ v ∈ 𝒩, |v ⬝ᵥ E.mulVec v| ≤ t) :
    opNorm E ≤ 3 / 2 * t := by
  obtain ⟨x, hx, hxeq⟩ := opNorm_isHermitian_attained hp hE
  obtain ⟨v, hv, hxv⟩ := h𝒩_cov x hx
  have hEt : Eᵀ = E := by simpa [Matrix.IsHermitian] using hE
  have hdiff : x ⬝ᵥ E.mulVec x - v ⬝ᵥ E.mulVec v = (x - v) ⬝ᵥ E.mulVec (x + v) := by
    have hsym : x ⬝ᵥ E.mulVec v = v ⬝ᵥ E.mulVec x := by
      calc x ⬝ᵥ E.mulVec v
          = (x ᵥ* E) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
        _ = Eᵀ.mulVec x ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = E.mulVec x ⬝ᵥ v := by rw [hEt]
        _ = v ⬝ᵥ E.mulVec x := dotProduct_comm _ _
    rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct, hsym]
    ring
  have hbd : |x ⬝ᵥ E.mulVec x - v ⬝ᵥ E.mulVec v| ≤ (1 / 3 : ℝ) * opNorm E := by
    rw [hdiff]
    have hcs := abs_dotProduct_le_euclidNorm_mul (x - v) (E.mulVec (x + v))
    have hop := euclidNorm_mulVec_le_opNorm E (x + v)
    have hsum : euclidNorm (x + v) ≤ 2 := by
      calc euclidNorm (x + v) ≤ euclidNorm x + euclidNorm v := euclidNorm_add_le x v
        _ = 1 + 1 := by rw [hx, h𝒩_sph v hv]
        _ = 2 := by norm_num
    have hmul : euclidNorm (E.mulVec (x + v)) ≤ opNorm E * 2 :=
      le_trans hop (mul_le_mul_of_nonneg_left hsum (opNorm_nonneg E))
    calc |(x - v) ⬝ᵥ E.mulVec (x + v)|
        ≤ euclidNorm (x - v) * euclidNorm (E.mulVec (x + v)) := hcs
      _ ≤ (1 / 6 : ℝ) * (opNorm E * 2) :=
          mul_le_mul hxv hmul (euclidNorm_nonneg _) (by norm_num)
      _ = (1 / 3 : ℝ) * opNorm E := by ring
  have htri : |x ⬝ᵥ E.mulVec x| - |v ⬝ᵥ E.mulVec v| ≤ |x ⬝ᵥ E.mulVec x - v ⬝ᵥ E.mulVec v| :=
    abs_sub_abs_le_abs_sub _ _
  have hvbd := ht v hv
  linarith

/-- `13^q ≤ e^{2.75 q}` (from `13^4 = 28561 ≤ 2.71828^{11}`). -/
lemma thirteen_pow_le_exp (q : ℕ) :
    (13 : ℝ) ^ q ≤ Real.exp (2.75 * (q : ℝ)) := by
  have hbase : (13 : ℝ) ≤ Real.exp (2.75 : ℝ) := by
    have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h11 : (13 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 11 := by
      have hnum : (13 : ℝ) ^ 4 ≤ (2.71828 : ℝ) ^ 11 := by norm_num
      exact le_trans hnum (pow_le_pow_left₀ (by norm_num) (le_of_lt he) 11)
    rw [← Real.exp_nat_mul] at h11
    have h4 : (13 : ℝ) ^ 4 ≤ (Real.exp (2.75 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (2.75 : ℝ) = (11 : ℕ) * 1 by norm_num]
      exact h11
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Real.exp_nonneg _) h4
  rw [show Real.exp (2.75 * (q : ℝ)) = (Real.exp (2.75 : ℝ)) ^ q by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact pow_le_pow_left₀ (by norm_num) hbase q

/-! ## 4. Conditional Measure, MGF, and Product-Tail Helpers -/

lemma sphereMeasure_pos_of_one_sub_le {p : ℕ} {F : Set (Fin p → ℝ)}
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal ∧ sphereMeasure p F ≠ 0 := by
  have hhalf : (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal := by linarith
  refine ⟨hhalf, fun h0 => ?_⟩
  rw [h0, ENNReal.toReal_zero] at hhalf
  norm_num at hhalf

lemma condSphereMeasure_isProbabilityMeasure {p : ℕ} {F : Set (Fin p → ℝ)}
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) :
    IsProbabilityMeasure (condSphereMeasure p F) :=
  cond_isProbabilityMeasure (sphereMeasure_pos_of_one_sub_le hpτ).2

lemma condSphereMeasure_le_two_mul {p : ℕ} {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) (s : Set (Fin p → ℝ)) :
    condSphereMeasure p F s ≤ 2 * sphereMeasure p s := by
  have hhalf : (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal :=
    (sphereMeasure_pos_of_one_sub_le hpτ).1
  have hle_enn : (2 : ENNReal)⁻¹ ≤ sphereMeasure p F := by
    have h1 : ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (sphereMeasure p F).toReal :=
      ENNReal.ofReal_le_ofReal hhalf
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at h1
    exact h1
  have hinv : (sphereMeasure p F)⁻¹ ≤ 2 := by
    simpa [inv_inv] using ENNReal.inv_le_inv' hle_enn
  unfold condSphereMeasure
  rw [cond_apply hF]
  exact mul_le_mul' hinv (measure_mono Set.inter_subset_right)

lemma integrable_condSphereMeasure_of_integrable {p : ℕ} {F : Set (Fin p → ℝ)}
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) {f : (Fin p → ℝ) → ℝ}
    (hf : Integrable f (sphereMeasure p)) :
    Integrable f (condSphereMeasure p F) := by
  have hne : sphereMeasure p F ≠ 0 := (sphereMeasure_pos_of_one_sub_le hpτ).2
  unfold condSphereMeasure ProbabilityTheory.cond
  exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hne)

/-- Density-ratio bound for conditional integrals: if `0 ≤ f ≤ h` on `F`, `h ≥ 0` is
`sphereMeasure p`-integrable, and `1 - ℙ(F) ≤ 1/2`, then `∫ f dℙ_cond ≤ 2 ∫ h dℙ_unif`. -/
lemma integral_condSphereMeasure_le_two_mul {p : ℕ} {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2) {f h : (Fin p → ℝ) → ℝ}
    (hf0 : ∀ d ∈ F, 0 ≤ f d) (hfh : ∀ d ∈ F, f d ≤ h d)
    (hh0 : ∀ d, 0 ≤ h d) (hhi : Integrable h (sphereMeasure p)) :
    (∫ d, f d ∂(condSphereMeasure p F)) ≤ 2 * ∫ d, h d ∂(sphereMeasure p) := by
  have hhalf : (1 / 2 : ℝ) ≤ (sphereMeasure p F).toReal :=
    (sphereMeasure_pos_of_one_sub_le hpτ).1
  have hpos : 0 < (sphereMeasure p F).toReal := by linarith
  have hinv : (sphereMeasure p F).toReal⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hf0_ae : 0 ≤ᵐ[(sphereMeasure p).restrict F] f :=
    Filter.Eventually.mono (ae_restrict_mem hF) hf0
  have hfh_ae : f ≤ᵐ[(sphereMeasure p).restrict F] h :=
    Filter.Eventually.mono (ae_restrict_mem hF) hfh
  have hle1 : (∫ d in F, f d ∂(sphereMeasure p)) ≤ ∫ d in F, h d ∂(sphereMeasure p) :=
    integral_mono_of_nonneg hf0_ae hhi.restrict hfh_ae
  have hle2 : (∫ d in F, h d ∂(sphereMeasure p)) ≤ ∫ d, h d ∂(sphereMeasure p) :=
    setIntegral_le_integral hhi (Filter.Eventually.of_forall hh0)
  have hh_int_nn : 0 ≤ ∫ d, h d ∂(sphereMeasure p) := integral_nonneg hh0
  unfold condSphereMeasure ProbabilityTheory.cond
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  calc (sphereMeasure p F).toReal⁻¹ * ∫ d in F, f d ∂(sphereMeasure p)
      ≤ (sphereMeasure p F).toReal⁻¹ * ∫ d, h d ∂(sphereMeasure p) :=
        mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (inv_nonneg.mpr hpos.le)
    _ ≤ 2 * ∫ d, h d ∂(sphereMeasure p) :=
        mul_le_mul_of_nonneg_right hinv hh_int_nn

/-- MGF bound from a geometric series upper bound on absolute moments (`m ≥ 2`). -/
lemma mgf_le_of_moment_geom {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {U : α → ℝ} (hU_meas : Measurable U)
    {B : ℝ} (hB : 0 ≤ B) (hU_bd : ∀ᵐ x ∂ν, |U x| ≤ B)
    {s a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      |s| ^ m * (∫ x, |U x| ^ m ∂ν) / (m.factorial : ℝ) ≤ a * r ^ (m - 2)) :
    (∫ x, Real.exp (s * U x) ∂ν) ≤ 1 + s * (∫ x, U x ∂ν) + a / (1 - r) := by
  have hint_pow : ∀ m : ℕ, Integrable (fun x => (s * U x) ^ m / (m.factorial : ℝ)) ν := by
    intro m
    refine (integrable_const ((|s| * B) ^ m / (m.factorial : ℝ))).mono'
      (((measurable_const.mul hU_meas).pow_const m).div_const _).aestronglyMeasurable ?_
    filter_upwards [hU_bd] with x hx
    simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx (abs_nonneg s)) m)
      (Nat.cast_nonneg _)
  let S : ℕ → α → ℝ := fun N x =>
    ∑ m ∈ Finset.range N, (s * U x) ^ m / (m.factorial : ℝ)
  have hS_tendsto : Filter.Tendsto (fun N => ∫ x, S N x ∂ν)
      Filter.atTop (nhds (∫ x, Real.exp (s * U x) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|s| * B))
      (fun N => (Finset.measurable_sum _ fun m _ =>
        ((measurable_const.mul hU_meas).pow_const m).div_const _).aestronglyMeasurable)
      (integrable_const _) (fun N => ?_) ?_
    · filter_upwards [hU_bd] with x hx
      rw [Real.norm_eq_abs]
      calc |S N x|
          ≤ ∑ m ∈ Finset.range N, |(s * U x) ^ m / (m.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ Finset.range N, (|s| * |U x|) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [abs_div, abs_pow, abs_mul, Nat.abs_cast]
        _ ≤ ∑ m ∈ Finset.range N, (|s| * B) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx (abs_nonneg s)) m)
              (Nat.cast_nonneg _)
        _ ≤ Real.exp (|s| * B) := Real.sum_le_exp_of_nonneg (by positivity) N
    · refine Filter.Eventually.of_forall fun x => ?_
      have hhas : HasSum (fun n : ℕ => (s * U x) ^ n / (n.factorial : ℝ)) (Real.exp (s * U x)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (s * U x)
      simpa [S] using hhas.tendsto_sum_nat
  have hS_le : ∀ N : ℕ, 2 ≤ N →
      (∫ x, S N x ∂ν) ≤ 1 + s * (∫ x, U x ∂ν) + a / (1 - r) := by
    intro N hN
    rw [show (∫ x, S N x ∂ν) =
        ∑ m ∈ Finset.range N, ∫ x, (s * U x) ^ m / (m.factorial : ℝ) ∂ν from
      integral_finsetSum _ fun m _ => hint_pow m]
    obtain ⟨K, rfl⟩ : ∃ K : ℕ, N = K + 2 := ⟨N - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hm0 : (∫ x : α, (s * U x) ^ 0 / ((0 : ℕ).factorial : ℝ) ∂ν) = 1 := by
      simp [Measure.real, measure_univ]
    have hm1 : (∫ x : α, (s * U x) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂ν) =
        s * ∫ x, U x ∂ν := by
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, integral_const_mul]
    rw [hm0, hm1]
    have htail : (∑ k ∈ Finset.range K,
        ∫ x, (s * U x) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂ν) ≤ a / (1 - r) := by
      have hterm : ∀ k ∈ Finset.range K,
          (∫ x, (s * U x) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂ν) ≤ a * r ^ k := by
        intro k _
        calc (∫ x, (s * U x) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂ν)
            ≤ |∫ x, (s * U x) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂ν| := le_abs_self _
          _ ≤ ∫ x, |(s * U x) ^ (k + 2) / (((k + 2).factorial : ℝ))| ∂ν :=
              abs_integral_le_integral_abs
          _ = |s| ^ (k + 2) * (∫ x, |U x| ^ (k + 2) ∂ν) / (((k + 2).factorial : ℝ)) := by
              have hrew : (fun x => |(s * U x) ^ (k + 2) / (((k + 2).factorial : ℝ))|) =
                  fun x => (|s| ^ (k + 2) / (((k + 2).factorial : ℝ))) * |U x| ^ (k + 2) := by
                funext x
                simp only [abs_div, abs_pow, abs_mul, Nat.abs_cast]
                rw [mul_pow]; ring
              rw [hrew, integral_const_mul]; ring
          _ ≤ a * r ^ k := by simpa using hmom (k + 2) (by omega)
      have hgeom : (∑ k ∈ Finset.range K, r ^ k) ≤ (1 - r)⁻¹ := by
        have hrne : r ≠ 1 := ne_of_lt hr1
        have hpos : 0 < 1 - r := by linarith
        rw [geom_sum_eq hrne]
        have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
          have h1 : r - 1 = -(1 - r) := by ring
          have h2 : r ^ K - 1 = -(1 - r ^ K) := by ring
          rw [h1, h2, neg_div_neg_eq]
        rw [hrew, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) hpos.le
      calc _ ≤ ∑ k ∈ Finset.range K, a * r ^ k := Finset.sum_le_sum hterm
        _ = a * ∑ k ∈ Finset.range K, r ^ k := by rw [← Finset.mul_sum]
        _ ≤ a * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom ha
        _ = a / (1 - r) := by rw [div_eq_mul_inv]
    linarith
  exact le_of_tendsto hS_tendsto (Filter.eventually_atTop.mpr ⟨2, hS_le⟩)

/-- One-sided Chernoff tail bound for an i.i.d. sum under a product measure. -/
lemma prod_sum_tail_of_mgf {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {n : ℕ} {Z : α → ℝ} (hZ_meas : Measurable Z) {s K t : ℝ} (hs : 0 < s)
    (hZ_int : Integrable (fun x => Real.exp (s * Z x)) ν)
    (hmgf : (∫ x, Real.exp (s * Z x) ∂ν) ≤ Real.exp K) :
    Measure.pi (fun _ : Fin n => ν) {D : Fin n → α | t ≤ ∑ j : Fin n, Z (D j)} ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * K - s * t)) := by
  have hprod_lint :
      (∫⁻ D : Fin n → α,
        ENNReal.ofReal (Real.exp (s * ∑ j : Fin n, Z (D j))) ∂(Measure.pi fun _ : Fin n => ν)) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * K)) := by
    have hrew : ∀ D : Fin n → α,
        ENNReal.ofReal (Real.exp (s * ∑ j : Fin n, Z (D j))) =
        ∏ j : Fin n, ENNReal.ofReal (Real.exp (s * Z (D j))) := by
      intro D
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    simp_rw [hrew]
    rw [lintegral_fin_prod_eq_prod (f := fun _ x => ENNReal.ofReal (Real.exp (s * Z x)))
      (fun _ => (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).ennreal_ofReal)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int
        (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
    calc (ENNReal.ofReal (∫ x, Real.exp (s * Z x) ∂ν)) ^ n
        ≤ (ENNReal.ofReal (Real.exp K)) ^ n :=
          pow_le_pow_left' (ENNReal.ofReal_le_ofReal hmgf) n
      _ = ENNReal.ofReal ((Real.exp K) ^ n) :=
          (ENNReal.ofReal_pow (Real.exp_nonneg _) n).symm
      _ = ENNReal.ofReal (Real.exp ((n : ℝ) * K)) := by
          rw [← Real.exp_nat_mul]
  have hmeas_sum : Measurable (fun D : Fin n → α =>
      ENNReal.ofReal (Real.exp (s * ∑ j : Fin n, Z (D j)))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ => hZ_meas.comp (measurable_pi_apply j)))).ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := Measure.pi fun _ : Fin n => ν)
    hmeas_sum.aemeasurable (ENNReal.ofReal (Real.exp (s * t)))
  have hsub : {D : Fin n → α | t ≤ ∑ j : Fin n, Z (D j)} ⊆
      {D : Fin n → α | ENNReal.ofReal (Real.exp (s * t)) ≤
        ENNReal.ofReal (Real.exp (s * ∑ j : Fin n, Z (D j)))} := by
    intro D hD
    have hD' : t ≤ ∑ j : Fin n, Z (D j) := hD
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD' hs.le))
  have hmul : ENNReal.ofReal (Real.exp (s * t)) *
      Measure.pi (fun _ : Fin n => ν) {D : Fin n → α | t ≤ ∑ j : Fin n, Z (D j)} ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * K)) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) (le_trans hmarkov hprod_lint)
  calc Measure.pi (fun _ : Fin n => ν) {D : Fin n → α | t ≤ ∑ j : Fin n, Z (D j)}
      = ENNReal.ofReal (Real.exp (-(s * t))) *
          (ENNReal.ofReal (Real.exp (s * t)) *
            Measure.pi (fun _ : Fin n => ν) {D : Fin n → α | t ≤ ∑ j : Fin n, Z (D j)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(s * t))) * ENNReal.ofReal (Real.exp ((n : ℝ) * K)) :=
          mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp ((n : ℝ) * K - s * t)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2; ring

lemma weightedW_isHermitian {p q n : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (w : (Fin p → ℝ) → ℝ) (F : Set (Fin p → ℝ)) (D : Fin n → Fin p → ℝ) :
    (weightedW Q w F D).IsHermitian := by
  ext r c
  simp only [weightedW, condMeanMat, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sum_apply, rankOneMat, Matrix.of_apply, smul_eq_mul, star_trivial]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun d => by ring)

/-! ## 5. Lemma 3.4 -/

/-- **Lemma 3.4 (Unified Weighted Matrix Concentration under Conditioned Laws).**
Let `q ≥ 2`, `n ≥ 1`, `M₄ > 0`, `c_* > 0`, let `Q` have orthonormal columns (`QᵀQ = I_q`, so
`q ≤ p`), and let `d_1, …, d_n` be i.i.d. from `ℙ_cond = ℙ_unif(· | 𝓕)` for measurable `𝓕` with
`p_τ = 1 - ℙ_unif(𝓕) ≤ 1/2`. If measurable `w` satisfies `|w| ≤ θ_*` and `|w| ≤ g` on `𝓕`
for a measurable `g` nonnegative everywhere with integrable `g⁴` and `𝔼_unif[g⁴] ≤ M₄ / c_*⁴`,
and `n ≤ θ_*² / √M₄ · q · c_*²`, then
`Pr_cond(‖W‖_op ≥ 1/2) ≤ 2 e^{-q/4}`. -/
theorem weighted_matrix_concentration {p q n : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (_hn : 1 ≤ n)
    {M4 c : ℝ} (hM4 : 0 < M4) (hc : 0 < c)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {F : Set (Fin p → ℝ)} (hF : MeasurableSet F)
    (hpτ : 1 - (sphereMeasure p F).toReal ≤ 1 / 2)
    {w g : (Fin p → ℝ) → ℝ} (hw : Measurable w) (hwθ : ∀ d ∈ F, |w d| ≤ thetaStar)
    (hg : Measurable g) (hg0 : ∀ d, 0 ≤ g d) (hwg : ∀ d ∈ F, |w d| ≤ g d)
    (hg4i : Integrable (fun d => g d ^ 4) (sphereMeasure p))
    (hg4 : ∫ d, g d ^ 4 ∂(sphereMeasure p) ≤ M4 / c ^ 4)
    (hnq : (n : ℝ) ≤ thetaStar ^ 2 / Real.sqrt M4 * q * c ^ 2) :
    condAtomsMeasure p n F {D | (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F D)} ≤
      ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 4)) := by
  have _ := hg0
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have : IsProbabilityMeasure (condSphereMeasure p F) :=
    condSphereMeasure_isProbabilityMeasure hpτ
  have hproj_meas : Measurable (projUnit Q) :=
    (unitNormalize_measurable q).comp (continuous_const.matrix_mulVec continuous_id).measurable
  have hcoord_abs : ∀ d (r : Fin q), |projUnit Q d r| ≤ 1 := by
    intro d r
    have hsq : (projUnit Q d r) ^ 2 ≤ 1 := by
      calc (projUnit Q d r) ^ 2
          ≤ ∑ a : Fin q, (projUnit Q d a) ^ 2 :=
            Finset.single_le_sum (fun a _ => sq_nonneg _) (Finset.mem_univ r)
        _ = 1 := mem_unitSphere_iff.mp (projUnit_mem_unitSphere hq0 Q d)
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (projUnit Q d r)]
  have hentry_int : ∀ r c' : Fin q,
      Integrable (fun d => w d * (projUnit Q d r * projUnit Q d c')) (condSphereMeasure p F) := by
    intro r c'
    refine (integrable_const thetaStar).mono'
      (hw.mul ((measurable_pi_apply r |>.comp hproj_meas).mul
        (measurable_pi_apply c' |>.comp hproj_meas))).aestronglyMeasurable ?_
    filter_upwards [ae_cond_mem (μ := sphereMeasure p) hF] with d hd
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hr := hcoord_abs d r
    have hc' := hcoord_abs d c'
    have hprod : |projUnit Q d r| * |projUnit Q d c'| ≤ 1 := by
      calc |projUnit Q d r| * |projUnit Q d c'| ≤ 1 * 1 :=
            mul_le_mul hr hc' (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |w d| * (|projUnit Q d r| * |projUnit Q d c'|)
        ≤ thetaStar * 1 := mul_le_mul (hwθ d hd) hprod (by positivity) (by unfold thetaStar; norm_num)
      _ = thetaStar := mul_one _
  let A : ℝ := Real.sqrt M4 / c ^ 2
  have hA0 : 0 ≤ A := by positivity
  let K : ℝ := 9216 * A
  have hnK_le_q : (n : ℝ) * K ≤ (q : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt M4 := Real.sqrt_pos.mpr hM4
    have htheta_eq : (9216 : ℝ) * thetaStar ^ 2 = 1 := by unfold thetaStar; norm_num
    calc (n : ℝ) * K
        ≤ (thetaStar ^ 2 / Real.sqrt M4 * q * c ^ 2) * (9216 * (Real.sqrt M4 / c ^ 2)) :=
          mul_le_mul_of_nonneg_right hnq (by positivity)
      _ = (9216 * thetaStar ^ 2) * (q : ℝ) := by
          field_simp [ne_of_gt hsqrt_pos, ne_of_gt hc]
      _ = (q : ℝ) := by rw [htheta_eq, one_mul]
  -- Pointwise tail bound for any fixed unit vector `v ∈ S^{q-1}`
  have hpoint : ∀ v ∈ unitSphere q,
      condAtomsMeasure p n F {D | (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v|} ≤
        ENNReal.ofReal (2 * Real.exp (-3 * (q : ℝ))) := by
    intro v hv
    let X : (Fin p → ℝ) → ℝ := fun d => (q : ℝ) * (v ⬝ᵥ projUnit Q d) ^ 2
    let U : (Fin p → ℝ) → ℝ := fun d => w d * X d
    let EU : ℝ := ∫ d, U d ∂(condSphereMeasure p F)
    have hX_meas : Measurable X :=
      measurable_const.mul
        (((Continuous.dotProduct continuous_const continuous_id).measurable.comp
          hproj_meas).pow_const 2)
    have hU_meas : Measurable U := hw.mul hX_meas
    have hX_bd : ∀ d, 0 ≤ X d ∧ X d ≤ (q : ℝ) := by
      intro d
      refine ⟨mul_nonneg (Nat.cast_nonneg q) (sq_nonneg _), ?_⟩
      have hcs := abs_dotProduct_le_euclidNorm_mul v (projUnit Q d)
      rw [hv, projUnit_mem_unitSphere hq0 Q d, mul_one] at hcs
      have hsq : (v ⬝ᵥ projUnit Q d) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ projUnit Q d)]
      dsimp only [X]; nlinarith
    have hU_bd : ∀ᵐ d ∂(condSphereMeasure p F), |U d| ≤ thetaStar * (q : ℝ) := by
      filter_upwards [ae_cond_mem (μ := sphereMeasure p) hF] with d hd
      dsimp only [U]
      rw [abs_mul, abs_of_nonneg (hX_bd d).1]
      exact mul_le_mul (hwθ d hd) (hX_bd d).2 (hX_bd d).1 (by unfold thetaStar; norm_num)
    have hU_int : Integrable U (condSphereMeasure p F) := by
      refine (integrable_const (thetaStar * (q : ℝ))).mono' hU_meas.aestronglyMeasurable ?_
      filter_upwards [hU_bd] with d hd
      rwa [Real.norm_eq_abs]
    -- Moment bound for `m ≥ 2`
    have hUmom : ∀ m : ℕ, 2 ≤ m →
        (12 : ℝ) ^ m * (∫ d, |U d| ^ m ∂(condSphereMeasure p F)) / (m.factorial : ℝ) ≤
          (4608 * A) * (1 / 2 : ℝ) ^ (m - 2) := by
      intro m hm
      have htheta0 : (0 : ℝ) ≤ thetaStar := by unfold thetaStar; norm_num
      have hg2Xm_int : Integrable (fun d => g d ^ 2 * X d ^ m) (sphereMeasure p) := by
        refine ((integrable_const (1 : ℝ)).add hg4i |>.const_mul ((q : ℝ) ^ m)).mono'
          ((hg.pow_const 2).mul (hX_meas.pow_const m)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hX_bd d).1 m))]
        have hg2le : g d ^ 2 ≤ 1 + g d ^ 4 := by nlinarith [sq_nonneg (g d ^ 2 - 1)]
        have hXmle : X d ^ m ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (hX_bd d).1 (hX_bd d).2 m
        calc g d ^ 2 * X d ^ m
            ≤ (1 + g d ^ 4) * (q : ℝ) ^ m :=
              mul_le_mul hg2le hXmle (pow_nonneg (hX_bd d).1 m) (by positivity)
          _ = (q : ℝ) ^ m * (1 + g d ^ 4) := mul_comm _ _
      have hX2m_int : Integrable (fun d => (X d ^ m) ^ 2) (sphereMeasure p) := by
        refine (integrable_const (((q : ℝ) ^ m) ^ 2)).mono'
          ((hX_meas.pow_const m).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (pow_nonneg (hX_bd d).1 m)
          (pow_le_pow_left₀ (hX_bd d).1 (hX_bd d).2 m) 2
      have hUm_cond : (∫ d, |U d| ^ m ∂(condSphereMeasure p F)) ≤
          2 * (thetaStar ^ (m - 2) * ∫ d, g d ^ 2 * X d ^ m ∂(sphereMeasure p)) := by
        rw [← integral_const_mul]
        refine integral_condSphereMeasure_le_two_mul hF hpτ
          (fun _ _ => pow_nonneg (abs_nonneg _) m) (fun d hd => ?_)
          (fun d => mul_nonneg (pow_nonneg htheta0 _)
            (mul_nonneg (sq_nonneg _) (pow_nonneg (hX_bd d).1 m)))
          (hg2Xm_int.const_mul _)
        dsimp only [U]
        rw [abs_mul, abs_of_nonneg (hX_bd d).1, mul_pow]
        have hwpow : |w d| ^ m ≤ thetaStar ^ (m - 2) * g d ^ 2 := by
          have hsplit : m = (m - 2) + 2 := by omega
          conv_lhs => rw [hsplit, pow_add]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hwθ d hd) (m - 2))
            (pow_le_pow_left₀ (abs_nonneg _) (hwg d hd) 2)
            (sq_nonneg _) (pow_nonneg htheta0 _)
        calc |w d| ^ m * X d ^ m
            ≤ (thetaStar ^ (m - 2) * g d ^ 2) * X d ^ m :=
              mul_le_mul_of_nonneg_right hwpow (pow_nonneg (hX_bd d).1 m)
          _ = thetaStar ^ (m - 2) * (g d ^ 2 * X d ^ m) := by ring
      have hcs : (∫ d, g d ^ 2 * X d ^ m ∂(sphereMeasure p)) ≤
          A * Real.sqrt (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1)) := by
        have hcs0 := integral_abs_mul_le_sqrt_mul_sqrt (p := p)
          (X := fun d => g d ^ 2) (Y := fun d => X d ^ m)
          (by convert hg4i using 1; funext d; ring) hX2m_int hg2Xm_int
        have hg_bd : Real.sqrt (∫ d, (g d ^ 2) ^ 2 ∂(sphereMeasure p)) ≤ A := by
          have h4eq : (fun d : Fin p → ℝ => (g d ^ 2) ^ 2) = fun d => g d ^ 4 := by
            funext d; ring
          rw [h4eq]
          calc Real.sqrt (∫ d, g d ^ 4 ∂(sphereMeasure p))
              ≤ Real.sqrt (M4 / c ^ 4) := Real.sqrt_le_sqrt hg4
            _ = Real.sqrt M4 / Real.sqrt ((c ^ 2) ^ 2) := by
                rw [Real.sqrt_div (le_of_lt hM4), show c ^ 4 = (c ^ 2) ^ 2 by ring]
            _ = A := by rw [Real.sqrt_sq (sq_nonneg c)]
        have hX_trans : (∫ d, (X d ^ m) ^ 2 ∂(sphereMeasure p)) ≤
            ∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1) := by
          have hmp := sphereMeasure_proj_unitNormalize_mp hq1 hqp hQ
          let Fq : (Fin q → ℝ) → ℝ := fun y => ((q : ℝ) * (v ⬝ᵥ y) ^ 2) ^ (2 * m)
          have hFq_cont : Continuous Fq :=
            (continuous_const.mul
              ((Continuous.dotProduct continuous_const continuous_id).pow 2)).pow (2 * m)
          have hmap := integral_map (μ := sphereMeasure p) (f := Fq)
            hmp.measurable.aemeasurable hFq_cont.aestronglyMeasurable
          rw [hmp.map_eq] at hmap
          have hcomp : (fun d : Fin p → ℝ => (X d ^ m) ^ 2) =
              fun d => Fq (unitNormalize (Qᵀ *ᵥ d)) := by
            funext d; dsimp only [X, Fq, projUnit]; rw [← pow_mul, mul_comm m 2]
          rw [hcomp, ← hmap]
          exact spherical_moment_le_doubleFactorial hq0 hv (2 * m)
        calc (∫ d, g d ^ 2 * X d ^ m ∂(sphereMeasure p))
            ≤ |∫ d, g d ^ 2 * X d ^ m ∂(sphereMeasure p)| := le_abs_self _
          _ ≤ Real.sqrt (∫ d, (g d ^ 2) ^ 2 ∂(sphereMeasure p)) *
              Real.sqrt (∫ d, (X d ^ m) ^ 2 ∂(sphereMeasure p)) := hcs0
          _ ≤ A * Real.sqrt (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1)) :=
              mul_le_mul hg_bd (Real.sqrt_le_sqrt hX_trans)
                (Real.sqrt_nonneg _) hA0
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hfac_bd := sqrt_quadDoubleFactorial_div_factorial_le m
      have hpow_split : (12 : ℝ) ^ m * (thetaStar ^ (m - 2) * (4 : ℝ) ^ m) =
          2304 * (1 / 2 : ℝ) ^ (m - 2) := by
        have hsplit : m = (m - 2) + 2 := by omega
        conv_lhs => rw [hsplit, pow_add, pow_add]
        have h48 : (12 : ℝ) ^ (m - 2) * (thetaStar ^ (m - 2) * (4 : ℝ) ^ (m - 2)) =
            (12 * thetaStar * 4) ^ (m - 2) := by
          rw [mul_pow, mul_pow]; ring
        have hnum : (12 : ℝ) * thetaStar * 4 = 1 / 2 := by unfold thetaStar; norm_num
        calc (12 : ℝ) ^ (m - 2) * 12 ^ 2 * (thetaStar ^ (m - 2) * ((4 : ℝ) ^ (m - 2) * 4 ^ 2))
            = (12 ^ 2 * 4 ^ 2) *
                ((12 : ℝ) ^ (m - 2) * (thetaStar ^ (m - 2) * (4 : ℝ) ^ (m - 2))) := by ring
          _ = 2304 * (1 / 2 : ℝ) ^ (m - 2) := by rw [h48, hnum]; norm_num
      calc (12 : ℝ) ^ m * (∫ d, |U d| ^ m ∂(condSphereMeasure p F)) / (m.factorial : ℝ)
          ≤ (12 : ℝ) ^ m * (2 * (thetaStar ^ (m - 2) *
              (A * Real.sqrt (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1))))) /
                (m.factorial : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (le_trans hUm_cond
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hcs (pow_nonneg htheta0 _))
                    (by norm_num)))
                (by positivity))
              hfac_pos.le
        _ = 2 * A * ((12 : ℝ) ^ m * thetaStar ^ (m - 2)) *
              (Real.sqrt (∏ r ∈ Finset.range (2 * m), (2 * (r : ℝ) + 1)) / (m.factorial : ℝ)) := by
            ring
        _ ≤ 2 * A * ((12 : ℝ) ^ m * thetaStar ^ (m - 2)) * (4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hfac_bd (by positivity)
        _ = 2 * A * ((12 : ℝ) ^ m * (thetaStar ^ (m - 2) * (4 : ℝ) ^ m)) := by ring
        _ = 2 * A * (2304 * (1 / 2 : ℝ) ^ (m - 2)) := by rw [hpow_split]
        _ = (4608 * A) * (1 / 2 : ℝ) ^ (m - 2) := by ring
    -- Centered MGF bound for `sgn ∈ {-1, 1}`
    have hmgf_sgn : ∀ sgn : ℝ, |sgn| = 1 →
        (∫ d, Real.exp (12 * (sgn * (U d - EU))) ∂(condSphereMeasure p F)) ≤ Real.exp K := by
      intro sgn hsgn
      have hs_abs : |12 * sgn| = 12 := by rw [abs_mul, abs_of_pos (by norm_num), hsgn, mul_one]
      have hmgfU : (∫ d, Real.exp ((12 * sgn) * U d) ∂(condSphereMeasure p F)) ≤
          1 + (12 * sgn) * EU + (4608 * A) / (1 - 1 / 2) :=
        mgf_le_of_moment_geom hU_meas (by unfold thetaStar; positivity) hU_bd
          (by positivity) (by norm_num) (by norm_num)
          (fun m hm => by rw [hs_abs]; exact hUmom m hm)
      have hK_eq : (4608 * A) / (1 - (1 / 2 : ℝ)) = K := by dsimp only [K]; ring
      rw [hK_eq] at hmgfU
      have hrew : (fun d => Real.exp (12 * (sgn * (U d - EU)))) =
          fun d => Real.exp (-(12 * sgn * EU)) * Real.exp ((12 * sgn) * U d) := by
        funext d; rw [← Real.exp_add]; congr 1; ring
      rw [hrew, integral_const_mul]
      calc Real.exp (-(12 * sgn * EU)) *
              ∫ d, Real.exp ((12 * sgn) * U d) ∂(condSphereMeasure p F)
          ≤ Real.exp (-(12 * sgn * EU)) * (1 + (12 * sgn) * EU + K) :=
            mul_le_mul_of_nonneg_left hmgfU (Real.exp_nonneg _)
        _ ≤ Real.exp (-(12 * sgn * EU)) * Real.exp ((12 * sgn) * EU + K) :=
            mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp ((12 * sgn) * EU + K)])
              (Real.exp_nonneg _)
        _ = Real.exp K := by rw [← Real.exp_add]; congr 1; ring
    -- Link quadratic form of `weightedW` to `∑ j, (U (D j) - EU)`
    have hmean_qf : (q : ℝ) * (v ⬝ᵥ (condMeanMat Q w F).mulVec v) = EU := by
      have hqf : v ⬝ᵥ (condMeanMat Q w F).mulVec v =
          ∫ d, w d * (v ⬝ᵥ projUnit Q d) ^ 2 ∂(condSphereMeasure p F) := by
        simp only [dotProduct, Matrix.mulVec, condMeanMat, Matrix.of_apply]
        have hinner : ∀ r : Fin q,
            v r * ∑ c' : Fin q,
              (∫ d, w d * (projUnit Q d r * projUnit Q d c') ∂(condSphereMeasure p F)) * v c' =
            ∫ d, ∑ c' : Fin q,
              v r * (w d * (projUnit Q d r * projUnit Q d c') * v c') ∂(condSphereMeasure p F) := by
          intro r
          have hint_rc : ∀ c' : Fin q,
              Integrable (fun d => v r * (w d * (projUnit Q d r * projUnit Q d c') * v c'))
                (condSphereMeasure p F) := fun c' =>
            ((hentry_int r c').mul_const (v c')).const_mul (v r)
          rw [integral_finsetSum _ fun c' _ => hint_rc c', Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [integral_const_mul, integral_mul_const]
        simp_rw [hinner]
        have hint_r : ∀ r : Fin q,
            Integrable (fun d => ∑ c' : Fin q,
              v r * (w d * (projUnit Q d r * projUnit Q d c') * v c'))
              (condSphereMeasure p F) := fun r =>
          integrable_finsetSum _ fun c' _ =>
            ((hentry_int r c').mul_const (v c')).const_mul (v r)
        rw [← integral_finsetSum _ fun r _ => hint_r r]
        refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c' _ => by ring
      rw [hqf, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
      dsimp only [U, X]; ring
    have hlink : ∀ D : Fin n → Fin p → ℝ,
        (q : ℝ) * (v ⬝ᵥ (weightedW Q w F D).mulVec v) = ∑ j : Fin n, (U (D j) - EU) := by
      intro D
      unfold weightedW
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        quadForm_weighted_sum_rankOne, mul_sub, Finset.mul_sum, ← mul_assoc, mul_comm (q : ℝ) n,
        mul_assoc, hmean_qf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by dsimp only [U, X]; ring
    -- Apply one-sided tail for both signs
    have honesided : ∀ sgn : ℝ, |sgn| = 1 →
        condAtomsMeasure p n F {D | (q : ℝ) / 3 ≤ ∑ j : Fin n, sgn * (U (D j) - EU)} ≤
          ENNReal.ofReal (Real.exp (-3 * (q : ℝ))) := by
      intro sgn hsgn
      let Z : (Fin p → ℝ) → ℝ := fun d => sgn * (U d - EU)
      have hZ_meas : Measurable Z := measurable_const.mul (hU_meas.sub measurable_const)
      have hZ_int : Integrable (fun d => Real.exp (12 * Z d)) (condSphereMeasure p F) := by
        refine (integrable_const (Real.exp (12 * (thetaStar * (q : ℝ) + |EU|)))).mono'
          (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable ?_
        filter_upwards [hU_bd] with d hd
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        have hZd : |Z d| ≤ thetaStar * (q : ℝ) + |EU| := by
          dsimp only [Z]
          rw [abs_mul, hsgn, one_mul]
          exact le_trans (abs_sub _ _) (add_le_add hd le_rfl)
        have := (abs_le.mp hZd).2
        linarith
      have htail := prod_sum_tail_of_mgf (ν := condSphereMeasure p F) (n := n)
        hZ_meas (s := 12) (K := K) (t := (q : ℝ) / 3) (by norm_num) hZ_int (hmgf_sgn sgn hsgn)
      have hexp_le : (n : ℝ) * K - 12 * ((q : ℝ) / 3) ≤ -3 * (q : ℝ) := by linarith
      exact le_trans htail (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le))
    have hsub : {D : Fin n → Fin p → ℝ | (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v|} ⊆
        {D | (q : ℝ) / 3 ≤ ∑ j : Fin n, (1 : ℝ) * (U (D j) - EU)} ∪
        {D | (q : ℝ) / 3 ≤ ∑ j : Fin n, (-1 : ℝ) * (U (D j) - EU)} := by
      intro D hD
      have hD' : (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v| := hD
      have hqmul : (q : ℝ) / 3 ≤ |∑ j : Fin n, (U (D j) - EU)| := by
        rw [← hlink D, abs_mul, abs_of_pos hqR]
        nlinarith
      rcases le_abs.mp hqmul with hpos | hneg
      · exact Or.inl (by simpa using hpos)
      · exact Or.inr (by simpa [Finset.mul_sum] using hneg)
    calc condAtomsMeasure p n F {D | (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v|}
        ≤ condAtomsMeasure p n F
            ({D | (q : ℝ) / 3 ≤ ∑ j : Fin n, (1 : ℝ) * (U (D j) - EU)} ∪
             {D | (q : ℝ) / 3 ≤ ∑ j : Fin n, (-1 : ℝ) * (U (D j) - EU)}) :=
          measure_mono hsub
      _ ≤ condAtomsMeasure p n F {D | (q : ℝ) / 3 ≤ ∑ j : Fin n, (1 : ℝ) * (U (D j) - EU)} +
          condAtomsMeasure p n F {D | (q : ℝ) / 3 ≤ ∑ j : Fin n, (-1 : ℝ) * (U (D j) - EU)} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-3 * (q : ℝ))) + ENNReal.ofReal (Real.exp (-3 * (q : ℝ))) :=
          add_le_add (honesided 1 (by norm_num)) (honesided (-1) (by norm_num))
      _ = ENNReal.ofReal (2 * Real.exp (-3 * (q : ℝ))) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
  -- Union bound over the `1/6`-net
  obtain ⟨𝒩, h𝒩_sph, h𝒩_card, h𝒩_cov⟩ := exists_sixth_net hq0
  have h𝒩_ne : 𝒩.Nonempty := by
    obtain ⟨v, hv, _⟩ := h𝒩_cov (projUnit Q 0) (projUnit_mem_unitSphere hq0 Q 0)
    exact ⟨v, hv⟩
  have hsub_net : {D : Fin n → Fin p → ℝ | (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F D)} ⊆
      ⋃ v ∈ 𝒩, {D | (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v|} := by
    intro D hD
    have hD' : (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F D) := hD
    simp only [Set.mem_iUnion]
    by_contra hnot
    push Not at hnot
    simp only [Set.mem_ofPred_eq, not_le] at hnot
    obtain ⟨v₀, hv₀, hmax⟩ :=
      Finset.exists_max_image 𝒩 (fun v => |v ⬝ᵥ (weightedW Q w F D).mulVec v|) h𝒩_ne
    have hle := opNorm_le_three_halves_net hq0 (weightedW_isHermitian Q w F D) h𝒩_sph h𝒩_cov hmax
    have hlt : |v₀ ⬝ᵥ (weightedW Q w F D).mulVec v₀| < 1 / 3 := hnot v₀ hv₀
    linarith
  calc condAtomsMeasure p n F {D | (1 / 2 : ℝ) ≤ opNorm (weightedW Q w F D)}
      ≤ condAtomsMeasure p n F
          (⋃ v ∈ 𝒩, {D | (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v|}) :=
        measure_mono hsub_net
    _ ≤ ∑ v ∈ 𝒩, condAtomsMeasure p n F {D | (1 / 3 : ℝ) ≤ |v ⬝ᵥ (weightedW Q w F D).mulVec v|} :=
        measure_biUnion_finset_le 𝒩 _
    _ ≤ ∑ _v ∈ 𝒩, ENNReal.ofReal (2 * Real.exp (-3 * (q : ℝ))) :=
        Finset.sum_le_sum fun v hv => hpoint v (h𝒩_sph v hv)
    _ = (𝒩.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-3 * (q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((13 : ℝ) ^ q) * ENNReal.ofReal (2 * Real.exp (-3 * (q : ℝ))) := by
        refine mul_le_mul' ?_ le_rfl
        have hcardR : (𝒩.card : ℝ) ≤ (13 : ℝ) ^ q := by exact_mod_cast h𝒩_card
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcardR
    _ = ENNReal.ofReal ((13 : ℝ) ^ q * (2 * Real.exp (-3 * (q : ℝ)))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (Real.exp (2.75 * (q : ℝ)) * (2 * Real.exp (-3 * (q : ℝ)))) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (thirteen_pow_le_exp q) (by positivity))
    _ = ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 4)) := by
        congr 1
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring

end OverICARecoveryThreshold
