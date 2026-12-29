/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OverICARecoveryThreshold.GaussianSphere

/-!
# Covering Nets, Bernstein Operator-Norm Concentration, Hoeffding, and Universal Max-Atom Tail

Proves the concentration machinery for `OverICARecoveryThreshold`:

1. Volume-packing existence of a `1/4`-net `𝒩 ⊂ S^{p-1}` with `|𝒩| ≤ 9^p ≤ e^{2.2 p}`
   and symmetric operator-norm reduction `‖E‖_op ≤ 2 max_{v ∈ 𝒩} |vᵀ E v|`.
2. For `p ≥ 2`, `k ≥ 100p`, independent uniform unit directions and measurable `a`
   with `|a| ≤ 2` everywhere, `uniform_opNorm_concentration` treats
   `A = (p/k) ∑ a(dᵢ) dᵢdᵢᵀ`. It gives `Pr(‖A - 𝔼[A]‖_op ≥ 40 √(p/k)) ≤ 2 exp(−2.8p)`.
3. **Hoeffding's inequality** (`hoeffding_bounded_symm`) for bounded i.i.d.
   variables `w_i ∈ [-1, 1]` on `atomsMeasure p k`.
4. For `p ≥ 4` and fixed `G` with nonscalar symmetric part, `spherical_quadForm_tail`
   bounds the upper tail of one normalized score under the uniform sphere law.
   For `1 ≤ k ≤ p(p+1)/2` independent uniform unit directions,
   `theorem2_part2_max_atom_upper_bound` bounds all normalized scores by
   `8 √(3 log p) + 48 (μ(Ĝ) / p) log p` with probability at least `1 − p² exp(−0.09p) − 1/p`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## 1. Volume Packing, `1/4`-Net on `S^{p-1}`, and Symmetric Net Reduction -/

/-- Open Euclidean ball `{x ∈ ℝ^p : ‖x - v‖₂ < r}`. -/
def euclidBall {p : ℕ} (v : Fin p → ℝ) (r : ℝ) : Set (Fin p → ℝ) :=
  {x : Fin p → ℝ | euclidNorm (x - v) < r}

lemma euclidBall_measurableSet {p : ℕ} (v : Fin p → ℝ) (r : ℝ) :
    MeasurableSet (euclidBall v r) := by
  have hc : Continuous (fun x : Fin p → ℝ => euclidNorm (x - v)) :=
    (euclidNorm_continuous p).comp (continuous_id.sub continuous_const)
  exact hc.measurable measurableSet_Iio

lemma volume_euclidBall_eq {p : ℕ} (v : Fin p → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Fin p → ℝ)) (euclidBall v r) =
      ENNReal.ofReal (r ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1) := by
  have htrans : (volume : Measure (Fin p → ℝ)) (euclidBall v r) =
      (volume : Measure (Fin p → ℝ)) (euclidBall 0 r) := by
    have hpre : (fun x : Fin p → ℝ => x + (-v)) ⁻¹' euclidBall 0 r = euclidBall v r := by
      ext x
      simp [euclidBall, sub_eq_add_neg]
    rw [← hpre, measure_preimage_add_right]
  rw [htrans]
  let e : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ (Fin p → ℝ) r⁻¹ (ne_of_gt (inv_pos.mpr hr))
  have hpre : (e : (Fin p → ℝ) → (Fin p → ℝ)) ⁻¹' euclidBall 0 1 = euclidBall 0 r := by
    ext x
    simp only [Set.mem_preimage, euclidBall, Set.mem_ofPred_eq, sub_zero, e,
      LinearEquiv.smulOfNeZero_apply, euclidNorm_smul, abs_inv, abs_of_pos hr]
    rw [inv_mul_lt_iff₀ hr, mul_one]
  rw [← hpre, MeasureTheory.Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin p → ℝ)) e]
  have hdet : |(LinearMap.det (e.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)))| = r ^ p := by
    have heq : (e.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) =
        r • (LinearMap.id : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) := by
      ext v i
      simp [e, Units.smul_def]
    rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hr p)]
  rw [hdet]

lemma volume_euclidBall_unit_pos {p : ℕ} (hp : 0 < p) :
    0 < (volume : Measure (Fin p → ℝ)) (euclidBall (0 : Fin p → ℝ) 1) := by
  let δ : ℝ := (2 * (p : ℝ))⁻¹
  have hδ : 0 < δ := by positivity
  have hsub : Set.univ.pi (fun _ : Fin p => Set.Ioo (-δ) δ) ⊆ euclidBall (0 : Fin p → ℝ) 1 := by
    intro x hx
    simp only [euclidBall, Set.mem_ofPred_eq, sub_zero, euclidNorm]
    have hsq : euclidNormSq x < 1 := by
      have hterm : ∀ r : Fin p, (x r) ^ 2 < δ ^ 2 := by
        intro r
        have hxr := hx r (Set.mem_univ r)
        have habs : |x r| < δ := abs_lt.mpr hxr
        rw [← sq_abs]
        nlinarith [abs_nonneg (x r)]
      have hsum : euclidNormSq x < (p : ℝ) * δ ^ 2 := by
        unfold euclidNormSq
        calc ∑ r : Fin p, (x r) ^ 2
            < ∑ _r : Fin p, δ ^ 2 :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun r _ => hterm r)
          _ = (p : ℝ) * δ ^ 2 := by simp
      have hbound : (p : ℝ) * δ ^ 2 < 1 := by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
        have hcalc : (p : ℝ) * δ ^ 2 = (4 * (p : ℝ))⁻¹ := by
          dsimp only [δ]; field_simp [show (p : ℝ) ≠ 0 by positivity]; ring
        rw [hcalc]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    calc Real.sqrt (euclidNormSq x) < Real.sqrt 1 := Real.sqrt_lt_sqrt (euclidNormSq_nonneg x) hsq
      _ = 1 := Real.sqrt_one
  have hbox : (volume : Measure (Fin p → ℝ)) (Set.univ.pi fun _ : Fin p => Set.Ioo (-δ) δ) =
      (ENNReal.ofReal (2 * δ)) ^ p := by
    rw [show (volume : Measure (Fin p → ℝ)) = Measure.pi (fun _ : Fin p => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hpos : (0 : ENNReal) < (ENNReal.ofReal (2 * δ)) ^ p :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) p
  exact lt_of_lt_of_le (hbox ▸ hpos) (measure_mono hsub)

lemma volume_euclidBall_unit_ne_top (p : ℕ) :
    (volume : Measure (Fin p → ℝ)) (euclidBall (0 : Fin p → ℝ) 1) ≠ ⊤ := by
  have hsub : euclidBall (0 : Fin p → ℝ) 1 ⊆ Set.univ.pi (fun _ : Fin p => Set.Ioo (-1 : ℝ) 1) := by
    intro x hx r _
    simp only [euclidBall, Set.mem_ofPred_eq, sub_zero, euclidNorm] at hx
    have hsq : euclidNormSq x < 1 := by
      have h1 : Real.sqrt (euclidNormSq x) ^ 2 < 1 ^ 2 := by
        nlinarith [Real.sqrt_nonneg (euclidNormSq x)]
      simpa [Real.sq_sqrt (euclidNormSq_nonneg x)] using h1
    have hr : (x r) ^ 2 < 1 :=
      lt_of_le_of_lt (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ r)) hsq
    have habs : |x r| < 1 := by
      rw [← sq_abs] at hr
      nlinarith [abs_nonneg (x r)]
    exact abs_lt.mp habs
  have hbox : (volume : Measure (Fin p → ℝ)) (Set.univ.pi fun _ : Fin p => Set.Ioo (-1 : ℝ) 1) =
      (ENNReal.ofReal 2) ^ p := by
    rw [show (volume : Measure (Fin p → ℝ)) = Measure.pi (fun _ : Fin p => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  exact ne_top_of_le_ne_top (hbox ▸ ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_mono hsub)

lemma separated_finset_card_le {p : ℕ} (hp : 0 < p) (S : Finset (Fin p → ℝ))
    (hS_sph : ∀ v ∈ S, v ∈ unitSphere p)
    (hS_sep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → (1 / 4 : ℝ) ≤ euclidNorm (v - w)) :
    S.card ≤ 9 ^ p := by
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin p → ℝ)) (fun v => euclidBall v (1 / 8)) := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro x hxv hxw
    have h1 : euclidNorm (x - v) < 1 / 8 := hxv
    have h2 : euclidNorm (x - w) < 1 / 8 := hxw
    have hsep := hS_sep v hv w hw hvw
    have heq : v - w = (x - w) - (x - v) := by ext r; simp
    have htri : euclidNorm (v - w) ≤ euclidNorm (x - w) + euclidNorm (x - v) := by
      rw [heq]; exact euclidNorm_sub_le _ _
    linarith
  have hsub : (⋃ v ∈ S, euclidBall v (1 / 8)) ⊆ euclidBall (0 : Fin p → ℝ) (9 / 8) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have h1 : euclidNorm (x - v) < 1 / 8 := hxv
    have hv1 : euclidNorm v = 1 := hS_sph v hv
    simp only [euclidBall, Set.mem_ofPred_eq, sub_zero]
    have heq : x = (x - v) + v := by ext r; simp
    have htri : euclidNorm x ≤ euclidNorm (x - v) + euclidNorm v := by
      conv_lhs => rw [heq]
      exact euclidNorm_add_le _ _
    linarith
  have hvol_union : (volume : Measure (Fin p → ℝ)) (⋃ v ∈ S, euclidBall v (1 / 8)) =
      (S.card : ENNReal) *
        (ENNReal.ofReal ((1 / 8 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun v _ => euclidBall_measurableSet v (1 / 8))]
    have hconst : ∀ v ∈ S, (volume : Measure (Fin p → ℝ)) (euclidBall v (1 / 8)) =
        ENNReal.ofReal ((1 / 8 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1) :=
      fun v _ => volume_euclidBall_eq v (by norm_num)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hle : (S.card : ENNReal) *
      (ENNReal.ofReal ((1 / 8 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1)) ≤
      ENNReal.ofReal ((9 / 8 : ℝ) ^ p) * (volume : Measure (Fin p → ℝ)) (euclidBall 0 1) := by
    rw [← hvol_union, ← volume_euclidBall_eq (0 : Fin p → ℝ) (by norm_num : (0 : ℝ) < 9 / 8)]
    exact measure_mono hsub
  have hvol_pos : (volume : Measure (Fin p → ℝ)) (euclidBall (0 : Fin p → ℝ) 1) ≠ 0 :=
    ne_of_gt (volume_euclidBall_unit_pos hp)
  have hvol_top : (volume : Measure (Fin p → ℝ)) (euclidBall (0 : Fin p → ℝ) 1) ≠ ⊤ :=
    volume_euclidBall_unit_ne_top p
  rw [← mul_assoc] at hle
  have hle2 : (S.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ p) ≤
      ENNReal.ofReal ((9 / 8 : ℝ) ^ p) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos hvol_top).mp hle
  have hreal : ((S.card : ℝ) * (1 / 8 : ℝ) ^ p) ≤ (9 / 8 : ℝ) ^ p := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle2
  have hcardR : (S.card : ℝ) ≤ (9 : ℝ) ^ p := by
    have hpow : (9 / 8 : ℝ) ^ p = (9 : ℝ) ^ p * (1 / 8 : ℝ) ^ p := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow] at hreal
    exact le_of_mul_le_mul_right hreal (by positivity)
  exact_mod_cast hcardR

/-- Existence of a `1/4`-net `𝒩 ⊂ S^{p-1}` of cardinality at most `9^p`. -/
theorem exists_quarter_net {p : ℕ} (hp : 0 < p) :
    ∃ 𝒩 : Finset (Fin p → ℝ),
      (∀ v ∈ 𝒩, v ∈ unitSphere p) ∧
      𝒩.card ≤ 9 ^ p ∧
      ∀ x ∈ unitSphere p, ∃ v ∈ 𝒩, euclidNorm (x - v) ≤ 1 / 4 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ S : Finset (Fin p → ℝ),
      (∀ v ∈ S, v ∈ unitSphere p) ∧
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → (1 / 4 : ℝ) ≤ euclidNorm (v - w)) ∧
      S.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  let N := Nat.findGreatest P (9 ^ p)
  have hPN : P N := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have hNle : N ≤ 9 ^ p := Nat.findGreatest_le (9 ^ p)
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
  have hS'_sep : ∀ v ∈ S', ∀ w ∈ S', v ≠ w → (1 / 4 : ℝ) ≤ euclidNorm (v - w) := by
    intro v hv w hw hvw
    rcases Finset.mem_insert.mp hv with hvx | hv' <;> rcases Finset.mem_insert.mp hw with hwx | hw'
    · exact absurd (hvx.trans hwx.symm) hvw
    · rw [hvx]; exact le_of_lt (hnot w hw')
    · rw [hwx, show v - x = -(x - v) by ext r; simp, euclidNorm_neg]
      exact le_of_lt (hnot v hv')
    · exact hsep v hv' w hw' hvw
  have hS'_card : S'.card = N + 1 := by
    rw [Finset.card_insert_of_notMem hxnot, hcard]
  have hle_bound : N + 1 ≤ 9 ^ p :=
    hS'_card ▸ separated_finset_card_le hp S' hS'_sph hS'_sep
  have hnot_succ : ¬ P (N + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self N) hle_bound
  exact hnot_succ ⟨S', hS'_sph, hS'_sep, hS'_card⟩

lemma opNorm_le_two_mul_net {p : ℕ} (hp : 0 < p) {E : Matrix (Fin p) (Fin p) ℝ}
    (hE : E.IsHermitian) {𝒩 : Finset (Fin p → ℝ)}
    (h𝒩_sph : ∀ v ∈ 𝒩, v ∈ unitSphere p)
    (h𝒩_cov : ∀ x ∈ unitSphere p, ∃ v ∈ 𝒩, euclidNorm (x - v) ≤ 1 / 4)
    {t : ℝ} (ht : ∀ v ∈ 𝒩, |v ⬝ᵥ E.mulVec v| ≤ t) :
    opNorm E ≤ 2 * t := by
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
  have hbd : |x ⬝ᵥ E.mulVec x - v ⬝ᵥ E.mulVec v| ≤ (1 / 2 : ℝ) * opNorm E := by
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
      _ ≤ (1 / 4 : ℝ) * (opNorm E * 2) :=
          mul_le_mul hxv hmul (euclidNorm_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) * opNorm E := by ring
  have htri : |x ⬝ᵥ E.mulVec x| - |v ⬝ᵥ E.mulVec v| ≤ |x ⬝ᵥ E.mulVec x - v ⬝ᵥ E.mulVec v| :=
    abs_sub_abs_le_abs_sub _ _
  have hvbd := ht v hv
  linarith

lemma nine_pow_le_exp_two_point_two (p : ℕ) :
    (9 : ℝ) ^ p ≤ Real.exp (2.2 * (p : ℝ)) := by
  have hbase : (9 : ℝ) ≤ Real.exp (2.2 : ℝ) := by
    have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h11 : (9 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 11 := by
      have hnum : (9 : ℝ) ^ 5 ≤ (2.71828 : ℝ) ^ 11 := by norm_num
      exact le_trans hnum (pow_le_pow_left₀ (by norm_num) (le_of_lt he) 11)
    rw [← Real.exp_nat_mul] at h11
    have h5 : (9 : ℝ) ^ 5 ≤ (Real.exp (2.2 : ℝ)) ^ 5 := by
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (2.2 : ℝ) = (11 : ℕ) * 1 by norm_num]
      exact h11
    exact le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (Real.exp_nonneg _) h5
  rw [show Real.exp (2.2 * (p : ℝ)) = (Real.exp (2.2 : ℝ)) ^ p by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact pow_le_pow_left₀ (by norm_num) hbase p

/-! ## 2. Lemma 2.2 (Uniform Operator-Norm Concentration via Bernstein MGF) -/

/-- Bernstein MGF bound for a centered bounded variable `Z` satisfying `𝔼[|Z|^m] ≤ 4^m m!` for `m ≥ 2`. -/
lemma bernstein_mgf_bound {p : ℕ} (_hp : 0 < p) {Z : (Fin p → ℝ) → ℝ}
    (hZ_meas : Measurable Z) {B : ℝ} (hB : 0 ≤ B)
    (hZ_bd : ∀ᵐ d ∂(sphereMeasure p), |Z d| ≤ B)
    (hZ_mean : (∫ d, Z d ∂(sphereMeasure p)) = 0)
    (hZ_mom : ∀ m : ℕ, 2 ≤ m → (∫ d, |Z d| ^ m ∂(sphereMeasure p)) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ))
    {s : ℝ} (hs0 : 0 < s) (hs4 : s < 1 / 4) :
    (∫ d, Real.exp (s * Z d) ∂(sphereMeasure p)) ≤ Real.exp (16 * s ^ 2 / (1 - 4 * s)) := by
  have hint_exp : Integrable (fun d => Real.exp (s * Z d)) (sphereMeasure p) := by
    refine (integrable_const (Real.exp (s * B))).mono'
      ((Real.continuous_exp.comp continuous_id).measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable ?_
    filter_upwards [hZ_bd] with d hd
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by have := (abs_le.mp hd).2; nlinarith)
  have hint_pow : ∀ m : ℕ, Integrable (fun d => (s * Z d) ^ m / (m.factorial : ℝ)) (sphereMeasure p) := by
    intro m
    refine (integrable_const ((s * B) ^ m / (m.factorial : ℝ))).mono'
      (((measurable_const.mul hZ_meas).pow_const m).div_const _).aestronglyMeasurable ?_
    filter_upwards [hZ_bd] with d hd
    simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hs0, Nat.abs_cast]
    refine div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd (le_of_lt hs0)) m)
      (Nat.cast_nonneg _)
  let S : ℕ → (Fin p → ℝ) → ℝ := fun N d =>
    ∑ m ∈ Finset.range N, (s * Z d) ^ m / (m.factorial : ℝ)
  have hS_tendsto : Filter.Tendsto (fun N => ∫ d, S N d ∂(sphereMeasure p))
      Filter.atTop (nhds (∫ d, Real.exp (s * Z d) ∂(sphereMeasure p))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (s * B))
      (fun N => (Finset.measurable_sum _ fun m _ =>
        ((measurable_const.mul hZ_meas).pow_const m).div_const _).aestronglyMeasurable)
      (integrable_const _) (fun N => ?_) ?_
    · filter_upwards [hZ_bd] with d hd
      rw [Real.norm_eq_abs]
      calc |S N d|
          ≤ ∑ m ∈ Finset.range N, |(s * Z d) ^ m / (m.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ Finset.range N, (s * |Z d|) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [abs_div, abs_pow, abs_mul, abs_of_pos hs0, Nat.abs_cast]
        _ ≤ ∑ m ∈ Finset.range N, (s * B) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd (le_of_lt hs0)) m)
              (Nat.cast_nonneg _)
        _ ≤ Real.exp (s * B) := Real.sum_le_exp_of_nonneg (by positivity) N
    · refine Filter.Eventually.of_forall fun d => ?_
      have hhas : HasSum (fun n : ℕ => (s * Z d) ^ n / (n.factorial : ℝ)) (Real.exp (s * Z d)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (s * Z d)
      simpa [S] using hhas.tendsto_sum_nat
  have hS_le : ∀ N : ℕ, 2 ≤ N →
      (∫ d, S N d ∂(sphereMeasure p)) ≤ 1 + 16 * s ^ 2 / (1 - 4 * s) := by
    intro N hN
    have hsplit : (∫ d, S N d ∂(sphereMeasure p)) =
        ∑ m ∈ Finset.range N, ∫ d, (s * Z d) ^ m / (m.factorial : ℝ) ∂(sphereMeasure p) :=
      integral_finsetSum _ fun m _ => hint_pow m
    rw [hsplit]
    obtain ⟨K, rfl⟩ : ∃ K : ℕ, N = K + 2 := ⟨N - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hm0 : (∫ d : Fin p → ℝ, (s * Z d) ^ 0 / ((0 : ℕ).factorial : ℝ) ∂(sphereMeasure p)) = 1 := by
      simp [Measure.real, measure_univ]
    have hm1 : (∫ d : Fin p → ℝ, (s * Z d) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂(sphereMeasure p)) = 0 := by
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, integral_const_mul, hZ_mean, mul_zero]
    rw [hm0, hm1, add_zero]
    have htail : (∑ k ∈ Finset.range K,
        ∫ d, (s * Z d) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂(sphereMeasure p)) ≤
        16 * s ^ 2 / (1 - 4 * s) := by
      have hterm : ∀ k ∈ Finset.range K,
          (∫ d, (s * Z d) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂(sphereMeasure p)) ≤
          16 * s ^ 2 * (4 * s) ^ k := by
        intro k _
        have hfac : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hle1 : (∫ d, (s * Z d) ^ (k + 2) / (((k + 2).factorial : ℝ)) ∂(sphereMeasure p)) ≤
            s ^ (k + 2) / ((k + 2).factorial : ℝ) * ∫ d, |Z d| ^ (k + 2) ∂(sphereMeasure p) := by
          have heq : (fun d => (s * Z d) ^ (k + 2) / ((k + 2).factorial : ℝ)) =
              fun d => (s ^ (k + 2) / ((k + 2).factorial : ℝ)) * (Z d) ^ (k + 2) := by
            funext d; rw [mul_pow]; ring
          rw [heq, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hint_Zp : Integrable (fun d => (Z d) ^ (k + 2)) (sphereMeasure p) := by
            refine (integrable_const (B ^ (k + 2))).mono'
              (hZ_meas.pow_const (k + 2)).aestronglyMeasurable ?_
            filter_upwards [hZ_bd] with d hd
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hd _
          have hint_Za : Integrable (fun d => |Z d| ^ (k + 2)) (sphereMeasure p) := by
            refine (integrable_const (B ^ (k + 2))).mono'
              ((continuous_abs.measurable.comp hZ_meas).pow_const (k + 2)).aestronglyMeasurable ?_
            filter_upwards [hZ_bd] with d hd
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) hd _
          refine integral_mono hint_Zp hint_Za fun d => ?_
          have h1 := le_abs_self ((Z d) ^ (k + 2))
          rwa [abs_pow] at h1
        have hmom := hZ_mom (k + 2) (by omega)
        calc _ ≤ s ^ (k + 2) / ((k + 2).factorial : ℝ) *
                ((4 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ)) :=
              le_trans hle1 (mul_le_mul_of_nonneg_left hmom (by positivity))
          _ = 16 * s ^ 2 * (4 * s) ^ k := by
              have hne : ((k + 2).factorial : ℝ) ≠ 0 := ne_of_gt hfac
              field_simp [hne]
              rw [pow_add, pow_add, mul_pow]
              ring
      have hgeom : (∑ k ∈ Finset.range K, (4 * s) ^ k) ≤ (1 - 4 * s)⁻¹ := by
        have hr : 4 * s ≠ 1 := by linarith
        have hpos : 0 < 1 - 4 * s := by linarith
        rw [geom_sum_eq hr]
        have hnum : (4 * s) ^ K - 1 ≥ -1 := by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * s) K]
        have hrew : ((4 * s) ^ K - 1) / (4 * s - 1) = (1 - (4 * s) ^ K) / (1 - 4 * s) := by
          have h1 : 4 * s - 1 = -(1 - 4 * s) := by ring
          have h2 : (4 * s) ^ K - 1 = -(1 - (4 * s) ^ K) := by ring
          rw [h1, h2, neg_div_neg_eq]
        rw [hrew, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * s) K])
          (le_of_lt hpos)
      calc _ ≤ ∑ k ∈ Finset.range K, 16 * s ^ 2 * (4 * s) ^ k := Finset.sum_le_sum hterm
        _ = 16 * s ^ 2 * ∑ k ∈ Finset.range K, (4 * s) ^ k := by rw [← Finset.mul_sum]
        _ ≤ 16 * s ^ 2 * (1 - 4 * s)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 16 * s ^ 2 / (1 - 4 * s) := by rw [div_eq_mul_inv]
    linarith
  have hlim : (∫ d, Real.exp (s * Z d) ∂(sphereMeasure p)) ≤ 1 + 16 * s ^ 2 / (1 - 4 * s) :=
    le_of_tendsto hS_tendsto (Filter.eventually_atTop.mpr ⟨2, hS_le⟩)
  exact le_trans hlim (by linarith [Real.add_one_le_exp (16 * s ^ 2 / (1 - 4 * s))])

/-- 1D two-sided Bernstein tail for i.i.d. empirical average under `atomsMeasure p k`. -/
lemma bernstein_1d_tail {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    {v : Fin p → ℝ} (hv : v ∈ unitSphere p)
    {a : (Fin p → ℝ) → ℝ} (ha_meas : Measurable a) (ha_bd : ∀ d, |a d| ≤ 2)
    {t : ℝ} (ht : 0 < t) :
    let Y : (Fin p → ℝ) → ℝ := fun d => a d * ((p : ℝ) * (v ⬝ᵥ d) ^ 2)
    let μY : ℝ := ∫ d, Y d ∂(sphereMeasure p)
    atomsMeasure p k {D : Fin k → Fin p → ℝ |
      t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * t ^ 2 / (64 + 8 * t))) := by
  intro Y μY
  have hY_meas : Measurable Y :=
    ha_meas.mul (measurable_const.mul ((Continuous.dotProduct continuous_const continuous_id).measurable.pow_const 2))
  have hY_int : Integrable Y (sphereMeasure p) := by
    refine (integrable_const (2 * (p : ℝ))).mono' hY_meas.aestronglyMeasurable ?_
    filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with d hd
    rw [Real.norm_eq_abs]
    have hcs := abs_dotProduct_le_euclidNorm_mul v d
    rw [hv, hd, mul_one] at hcs
    have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
    have h1 : |Y d| = |a d| * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) := by
      dsimp only [Y]
      rw [abs_mul, abs_of_nonneg (a := (p : ℝ) * (v ⬝ᵥ d) ^ 2)
        (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))]
    rw [h1]
    have h2 : (p : ℝ) * (v ⬝ᵥ d) ^ 2 ≤ (p : ℝ) := by nlinarith
    exact mul_le_mul (ha_bd d) h2 (by positivity) (by norm_num)
  have hμY_abs : |μY| ≤ 2 := by
    have hEX : (∫ d : Fin p → ℝ, (p : ℝ) * (v ⬝ᵥ d) ^ 2 ∂(sphereMeasure p)) = 1 := by
      have h1 := spherical_moment_eq hp hv 1
      simp only [pow_one, Finset.prod_range_one, Nat.cast_zero, mul_zero, zero_add, add_zero] at h1
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
      rw [h1]; field_simp [hpne]
    calc |μY| ≤ ∫ d, |Y d| ∂(sphereMeasure p) := abs_integral_le_integral_abs
      _ ≤ ∫ d, 2 * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure p) := by
          refine integral_mono (by simpa [Real.norm_eq_abs] using hY_int.norm) ?_ fun d => ?_
          · refine (integrable_const (2 * (p : ℝ))).mono'
              ((measurable_const.mul (measurable_const.mul
                ((Continuous.dotProduct continuous_const continuous_id).measurable.pow_const 2)))).aestronglyMeasurable ?_
            filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with d hd
            rw [Real.norm_of_nonneg (by positivity)]
            have hcs := abs_dotProduct_le_euclidNorm_mul v d
            rw [hv, hd, mul_one] at hcs
            have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
            nlinarith
          · dsimp only [Y]
            rw [abs_mul, abs_of_nonneg (a := (p : ℝ) * (v ⬝ᵥ d) ^ 2)
              (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (ha_bd d) (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))
      _ = 2 := by rw [integral_const_mul, hEX, mul_one]
  have honesided : ∀ (sgn : ℝ), |sgn| = 1 →
      atomsMeasure p k {D : Fin k → Fin p → ℝ |
        t ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / (64 + 8 * t))) := by
    intro sgn hsgn
    let Z : (Fin p → ℝ) → ℝ := fun d => sgn * (Y d - μY)
    have hZ_meas : Measurable Z := measurable_const.mul (hY_meas.sub measurable_const)
    have hZ_bd : ∀ᵐ d ∂(sphereMeasure p), |Z d| ≤ 2 * ((p : ℝ) + 1) := by
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with d hd
      have hcs := abs_dotProduct_le_euclidNorm_mul v d
      rw [hv, hd, mul_one] at hcs
      have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
      dsimp only [Z]
      rw [abs_mul, hsgn, one_mul]
      have hYd : |Y d| ≤ 2 * (p : ℝ) := by
        dsimp only [Y]
        rw [abs_mul, abs_of_nonneg (a := (p : ℝ) * (v ⬝ᵥ d) ^ 2)
          (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))]
        exact mul_le_mul (ha_bd d) (by nlinarith) (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _)) (by norm_num)
      calc |Y d - μY| ≤ |Y d| + |μY| := abs_sub _ _
        _ ≤ 2 * (p : ℝ) + 2 := add_le_add hYd hμY_abs
        _ = 2 * ((p : ℝ) + 1) := by ring
    have hZ_mean : (∫ d, Z d ∂(sphereMeasure p)) = 0 := by
      simp only [Z, integral_const_mul, integral_sub hY_int (integrable_const μY),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      change sgn * (μY - μY) = 0; ring
    have hZ_mom : ∀ m : ℕ, 2 ≤ m →
        (∫ d, |Z d| ^ m ∂(sphereMeasure p)) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) := by
      intro m hm
      have hdom : ∀ d : Fin p → ℝ, |Z d| ^ m ≤ (2 : ℝ) ^ m * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m := by
        intro d
        have h1 : |Z d| ≤ 2 * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) := by
          dsimp only [Z]
          rw [abs_mul, hsgn, one_mul]
          have hYd : |Y d| ≤ 2 * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) := by
            dsimp only [Y]
            rw [abs_mul, abs_of_nonneg (a := (p : ℝ) * (v ⬝ᵥ d) ^ 2)
              (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (ha_bd d) (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))
          calc |Y d - μY| ≤ |Y d| + |μY| := abs_sub _ _
            _ ≤ 2 * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) + 2 := add_le_add hYd hμY_abs
            _ = 2 * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) := by ring
        calc |Z d| ^ m ≤ (2 * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1)) ^ m :=
              pow_le_pow_left₀ (abs_nonneg _) h1 m
          _ = (2 : ℝ) ^ m * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m := mul_pow _ _ m
      have hint_Z : Integrable (fun d => |Z d| ^ m) (sphereMeasure p) := by
        refine (integrable_const ((2 * ((p : ℝ) + 1)) ^ m)).mono'
          ((continuous_abs.measurable.comp hZ_meas).pow_const m).aestronglyMeasurable ?_
        filter_upwards [hZ_bd] with d hd
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd m
      have hint_X : Integrable (fun d => (2 : ℝ) ^ m * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m)
          (sphereMeasure p) := by
        refine (integrable_const ((2 : ℝ) ^ m * ((p : ℝ) + 1) ^ m)).mono'
          (measurable_const.mul (((measurable_const.mul
            ((Continuous.dotProduct continuous_const continuous_id).measurable.pow_const 2)).add
              measurable_const).pow_const m)).aestronglyMeasurable ?_
        filter_upwards [sphereMeasure_ae_mem_unitSphere hp] with d hd
        rw [Real.norm_of_nonneg (by positivity)]
        have hcs := abs_dotProduct_le_euclidNorm_mul v d
        rw [hv, hd, mul_one] at hcs
        have hsq : (v ⬝ᵥ d) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (v ⬝ᵥ d)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by nlinarith) m) (by positivity)
      calc ∫ d, |Z d| ^ m ∂(sphereMeasure p)
          ≤ ∫ d, (2 : ℝ) ^ m * ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m ∂(sphereMeasure p) :=
            integral_mono hint_Z hint_X hdom
        _ = (2 : ℝ) ^ m * ∫ d, ((p : ℝ) * (v ⬝ᵥ d) ^ 2 + 1) ^ m ∂(sphereMeasure p) :=
            integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (spherical_moment_add_one_le hp hv hm) (by positivity)
        _ = (4 : ℝ) ^ m * (m.factorial : ℝ) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    let s : ℝ := t / (32 + 4 * t)
    have hs0 : 0 < s := by positivity
    have hs4 : s < 1 / 4 := by
      dsimp only [s]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmgf1 : (∫ d, Real.exp (s * Z d) ∂(sphereMeasure p)) ≤
        Real.exp (16 * s ^ 2 / (1 - 4 * s)) :=
      bernstein_mgf_bound hp hZ_meas (by positivity) hZ_bd hZ_mean hZ_mom hs0 hs4
    have hint_expZ : Integrable (fun d => Real.exp (s * Z d)) (sphereMeasure p) := by
      refine (integrable_const (Real.exp (s * (2 * ((p : ℝ) + 1))))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable ?_
      filter_upwards [hZ_bd] with d hd
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by have := (abs_le.mp hd).2; nlinarith)
    have hprod_lint :
        (∫⁻ D : Fin k → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, Z (D i))) ∂(atomsMeasure p k)) ≤
        ENNReal.ofReal (Real.exp ((k : ℝ) * (16 * s ^ 2 / (1 - 4 * s)))) := by
      have hrew : ∀ D : Fin k → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, Z (D i))) =
          ∏ i : Fin k, ENNReal.ofReal (Real.exp (s * Z (D i))) := by
        intro D
        rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      simp_rw [hrew]
      unfold atomsMeasure
      rw [lintegral_fin_prod_eq_prod (f := fun _ d => ENNReal.ofReal (Real.exp (s * Z d)))
        (fun _ => (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).ennreal_ofReal)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ofReal_integral_eq_lintegral_ofReal hint_expZ (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
      calc (ENNReal.ofReal (∫ d, Real.exp (s * Z d) ∂(sphereMeasure p))) ^ k
          ≤ (ENNReal.ofReal (Real.exp (16 * s ^ 2 / (1 - 4 * s)))) ^ k :=
            pow_le_pow_left' (ENNReal.ofReal_le_ofReal hmgf1) k
        _ = ENNReal.ofReal ((Real.exp (16 * s ^ 2 / (1 - 4 * s))) ^ k) :=
            (ENNReal.ofReal_pow (Real.exp_nonneg _) k).symm
        _ = ENNReal.ofReal (Real.exp ((k : ℝ) * (16 * s ^ 2 / (1 - 4 * s)))) := by
            rw [← Real.exp_nat_mul]
    have hmeas_sum : Measurable (fun D : Fin k → Fin p → ℝ =>
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, Z (D i)))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun i _ => hZ_meas.comp (measurable_pi_apply i)))).ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := atomsMeasure p k) hmeas_sum.aemeasurable
      (ENNReal.ofReal (Real.exp (s * ((k : ℝ) * t))))
    have hsub : {D : Fin k → Fin p → ℝ | t ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} ⊆
        {D : Fin k → Fin p → ℝ | ENNReal.ofReal (Real.exp (s * ((k : ℝ) * t))) ≤
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, Z (D i)))} := by
      intro D hD
      have hD' : t ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY) := hD
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsum_eq : ∑ i : Fin k, Z (D i) =
          (k : ℝ) * (sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)) := by
        simp only [Z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hkpos]
      change ENNReal.ofReal (Real.exp (s * ((k : ℝ) * t))) ≤
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin k, Z (D i)))
      rw [hsum_eq]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' (le_of_lt hkpos)) (le_of_lt hs0)))
    have hmul : ENNReal.ofReal (Real.exp (s * ((k : ℝ) * t))) *
        atomsMeasure p k {D | t ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} ≤
        ENNReal.ofReal (Real.exp ((k : ℝ) * (16 * s ^ 2 / (1 - 4 * s)))) :=
      le_trans (mul_le_mul_right (measure_mono hsub) _) (le_trans hmarkov hprod_lint)
    have hexp_opt : (k : ℝ) * (16 * s ^ 2 / (1 - 4 * s)) - s * ((k : ℝ) * t) =
        -(k : ℝ) * t ^ 2 / (64 + 8 * t) := by
      have h1 : 32 + 4 * t ≠ 0 := by positivity
      have h2 : 1 - 4 * s = 32 / (32 + 4 * t) := by
        dsimp only [s]; field_simp [h1]; ring
      rw [h2]
      dsimp only [s]
      have h3 : (64 : ℝ) + 8 * t ≠ 0 := by positivity
      field_simp [h1, h3]
      ring
    calc atomsMeasure p k {D | t ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)}
        = ENNReal.ofReal (Real.exp (-(s * ((k : ℝ) * t)))) *
            (ENNReal.ofReal (Real.exp (s * ((k : ℝ) * t))) *
              atomsMeasure p k {D | t ≤ sgn * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(s * ((k : ℝ) * t)))) *
            ENNReal.ofReal (Real.exp ((k : ℝ) * (16 * s ^ 2 / (1 - 4 * s)))) :=
            mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / (64 + 8 * t))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← hexp_opt]
            congr 2; ring
  have hsub_two : {D : Fin k → Fin p → ℝ | t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY|} ⊆
      {D | t ≤ 1 * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} ∪
      {D | t ≤ (-1) * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} := by
    intro D hD
    have hD' : t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY| := hD
    rcases le_abs.mp hD' with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  calc atomsMeasure p k {D | t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY|}
      ≤ atomsMeasure p k ({D | t ≤ 1 * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} ∪
          {D | t ≤ (-1) * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)}) := measure_mono hsub_two
    _ ≤ atomsMeasure p k {D | t ≤ 1 * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} +
        atomsMeasure p k {D | t ≤ (-1) * ((k : ℝ)⁻¹ * (∑ i : Fin k, Y (D i)) - μY)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / (64 + 8 * t))) +
        ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / (64 + 8 * t))) :=
        add_le_add (honesided 1 (by norm_num)) (honesided (-1) (by norm_num))
    _ = ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * t ^ 2 / (64 + 8 * t))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- **Lemma 2.2 (Uniform Operator-Norm Concentration):**
    For `p ≥ 2`, `k ≥ 100 p`, and measurable `a : ℝ^p → [-2, 2]`, the empirical matrix
    `A(D) = (1/k) ∑_i a(d_i) p d_i d_iᵀ` satisfies
    `Pr(‖A(D) - 𝔼[A]‖_op ≥ 40 √(p/k)) ≤ 2 e^{-2.8 p}`. -/
theorem uniform_opNorm_concentration {p k : ℕ} (hp : 2 ≤ p) (hk : 100 * p ≤ k)
    {a : (Fin p → ℝ) → ℝ} (ha_meas : Measurable a) (ha_bd : ∀ d, |a d| ≤ 2) :
    let A : (Fin k → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun D =>
      ((k : ℝ)⁻¹) • ∑ i : Fin k, (a (D i) * (p : ℝ)) • rankOneMat (D i)
    let EA : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun r c => ∫ d : Fin p → ℝ, a d * (p : ℝ) * (d r * d c) ∂(sphereMeasure p)
    atomsMeasure p k {D : Fin k → Fin p → ℝ |
      40 * Real.sqrt ((p : ℝ) / (k : ℝ)) ≤ opNorm (A D - EA)} ≤
      ENNReal.ofReal (2 * Real.exp (-2.8 * (p : ℝ))) := by
  intro A EA
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  obtain ⟨𝒩, h𝒩_sph, h𝒩_card, h𝒩_cov⟩ := exists_quarter_net hp0
  let t : ℝ := 20 * Real.sqrt ((p : ℝ) / (k : ℝ))
  have ht_pos : 0 < t := by positivity
  have hEA_herm : EA.IsHermitian := by
    ext r c
    simp only [EA, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d => by ring)
  have hA_herm : ∀ D, (A D).IsHermitian := by
    intro D
    ext r c
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
      rankOneMat, Matrix.of_apply, smul_eq_mul, star_trivial]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hquad_A : ∀ (D : Fin k → Fin p → ℝ) (v : Fin p → ℝ),
      v ⬝ᵥ (A D).mulVec v = (k : ℝ)⁻¹ * ∑ i : Fin k, a (D i) * ((p : ℝ) * (v ⬝ᵥ D i) ^ 2) := by
    intro D v
    have h1 : ∀ d : Fin p → ℝ, v ⬝ᵥ (rankOneMat d).mulVec v = (v ⬝ᵥ d) ^ 2 := by
      intro d
      simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, sq,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    simp only [A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hsum : (∑ i : Fin k, (a (D i) * (p : ℝ)) • rankOneMat (D i)).mulVec v =
        ∑ i : Fin k, (a (D i) * (p : ℝ)) • (rankOneMat (D i)).mulVec v := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, h1, mul_assoc]
  have hquad_EA : ∀ v : Fin p → ℝ,
      v ⬝ᵥ EA.mulVec v = ∫ d : Fin p → ℝ, a d * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure p) := by
    intro v
    have hint_rc : ∀ r c : Fin p,
        Integrable (fun d : Fin p → ℝ => v r * v c * (a d * (p : ℝ) * (d r * d c)))
          (sphereMeasure p) := by
      intro r c
      refine (integrable_const (|v r * v c| * (2 * (p : ℝ)))).mono'
        (measurable_const.mul ((ha_meas.mul measurable_const).mul
          ((measurable_pi_apply r).mul (measurable_pi_apply c)))).aestronglyMeasurable ?_
      filter_upwards [sphereMeasure_ae_mem_unitSphere hp0] with d hd
      have hsq : ∑ i : Fin p, (d i) ^ 2 = 1 := mem_unitSphere_iff.mp hd
      have hdr : |d r| ≤ 1 := by
        have h1 : (d r) ^ 2 ≤ 1 := hsq ▸ Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ r)
        rw [← sq_abs] at h1; nlinarith [abs_nonneg (d r)]
      have hdc : |d c| ≤ 1 := by
        have h1 : (d c) ^ 2 ≤ 1 := hsq ▸ Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ c)
        rw [← sq_abs] at h1; nlinarith [abs_nonneg (d c)]
      simp only [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      have hprod1 : |d r| * |d c| ≤ 1 := by nlinarith [abs_nonneg (d r), abs_nonneg (d c)]
      have hprod2 : |a d| * (p : ℝ) ≤ 2 * (p : ℝ) := mul_le_mul_of_nonneg_right (ha_bd d) (Nat.cast_nonneg p)
      calc |v r| * |v c| * (|a d| * (p : ℝ) * (|d r| * |d c|))
          ≤ |v r| * |v c| * (2 * (p : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hprod2 hprod1 (by positivity) (by positivity)) (by positivity)
        _ = |v r| * |v c| * (2 * (p : ℝ)) := by ring
    have hexpand : ∀ d : Fin p → ℝ,
        a d * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) =
        ∑ r : Fin p, ∑ c : Fin p, v r * v c * (a d * (p : ℝ) * (d r * d c)) := by
      intro d
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun c _ => hint_rc r c]
    simp only [dotProduct, Matrix.mulVec, EA, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun c _ => hint_rc r c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul]; ring
  have hsub_union : {D : Fin k → Fin p → ℝ | 40 * Real.sqrt ((p : ℝ) / (k : ℝ)) ≤ opNorm (A D - EA)} ⊆
      ⋃ v ∈ 𝒩, {D : Fin k → Fin p → ℝ |
        t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, a (D i) * ((p : ℝ) * (v ⬝ᵥ D i) ^ 2)) -
          ∫ d : Fin p → ℝ, a d * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure p)|} := by
    intro D hD
    have hD' : 40 * Real.sqrt ((p : ℝ) / (k : ℝ)) ≤ opNorm (A D - EA) := hD
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    have hnet : opNorm (A D - EA) ≤ 2 * t := by
      refine opNorm_le_two_mul_net hp0 ((hA_herm D).sub hEA_herm) h𝒩_sph h𝒩_cov fun v hv => ?_
      have hlt := not_le.mp (hnot v hv)
      rw [Matrix.sub_mulVec, dotProduct_sub, hquad_A D v, hquad_EA v]
      exact le_of_lt hlt
    dsimp only [t] at hnet
    have hstrict : ∃ v ∈ 𝒩, t ≤ |v ⬝ᵥ (A D - EA).mulVec v| := by
      by_contra hnone
      push Not at hnone
      -- Strict inequality if 𝒩 is nonempty; actually if opNorm ≥ 2t and all < t, then opNorm < 2t!
      obtain ⟨x, hx, hxeq⟩ := opNorm_isHermitian_attained hp0 ((hA_herm D).sub hEA_herm)
      obtain ⟨v, hv, hxv⟩ := h𝒩_cov x hx
      have hEt : (A D - EA)ᵀ = A D - EA := by simpa [Matrix.IsHermitian] using (hA_herm D).sub hEA_herm
      have hdiff : x ⬝ᵥ (A D - EA).mulVec x - v ⬝ᵥ (A D - EA).mulVec v =
          (x - v) ⬝ᵥ (A D - EA).mulVec (x + v) := by
        have hsym : x ⬝ᵥ (A D - EA).mulVec v = v ⬝ᵥ (A D - EA).mulVec x := by
          calc x ⬝ᵥ (A D - EA).mulVec v
              = (x ᵥ* (A D - EA)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
            _ = (A D - EA)ᵀ.mulVec x ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
            _ = (A D - EA).mulVec x ⬝ᵥ v := by rw [hEt]
            _ = v ⬝ᵥ (A D - EA).mulVec x := dotProduct_comm _ _
        rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct, hsym]; ring
      have hbd : |x ⬝ᵥ (A D - EA).mulVec x - v ⬝ᵥ (A D - EA).mulVec v| ≤
          (1 / 2 : ℝ) * opNorm (A D - EA) := by
        rw [hdiff]
        have hcs := abs_dotProduct_le_euclidNorm_mul (x - v) ((A D - EA).mulVec (x + v))
        have hop := euclidNorm_mulVec_le_opNorm (A D - EA) (x + v)
        have hsum : euclidNorm (x + v) ≤ 2 := by
          calc euclidNorm (x + v) ≤ euclidNorm x + euclidNorm v := euclidNorm_add_le x v
            _ = 1 + 1 := by rw [hx, h𝒩_sph v hv]
            _ = 2 := by norm_num
        have hmul := le_trans hop (mul_le_mul_of_nonneg_left hsum (opNorm_nonneg _))
        calc |(x - v) ⬝ᵥ (A D - EA).mulVec (x + v)|
            ≤ euclidNorm (x - v) * euclidNorm ((A D - EA).mulVec (x + v)) := hcs
          _ ≤ (1 / 4 : ℝ) * (opNorm (A D - EA) * 2) :=
              mul_le_mul hxv hmul (euclidNorm_nonneg _) (by norm_num)
          _ = (1 / 2 : ℝ) * opNorm (A D - EA) := by ring
      have htri := abs_sub_abs_le_abs_sub (x ⬝ᵥ (A D - EA).mulVec x) (v ⬝ᵥ (A D - EA).mulVec v)
      have hvlt := hnone v hv
      linarith
    obtain ⟨v, hv, hvge⟩ := hstrict
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad_A D v, hquad_EA v] at hvge
    exact hnot v hv hvge
  have hkt_ge : 5 * (p : ℝ) ≤ (k : ℝ) * t ^ 2 / (64 + 8 * t) := by
    have htle2 : t ≤ 2 := by
      dsimp only [t]
      have hdiv : (p : ℝ) / (k : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hkR (by norm_num)]
        have hkR_ge : (100 : ℝ) * (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hsq : Real.sqrt ((p : ℝ) / (k : ℝ)) ≤ 1 / 10 := by
        calc Real.sqrt ((p : ℝ) / (k : ℝ)) ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hdiv
          _ = 1 / 10 := by rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hkt2 : (k : ℝ) * t ^ 2 = 400 * (p : ℝ) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hkR]
      ring
    rw [hkt2, le_div_iff₀ (by positivity)]
    nlinarith
  calc atomsMeasure p k {D | 40 * Real.sqrt ((p : ℝ) / (k : ℝ)) ≤ opNorm (A D - EA)}
      ≤ atomsMeasure p k (⋃ v ∈ 𝒩, {D |
          t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, a (D i) * ((p : ℝ) * (v ⬝ᵥ D i) ^ 2)) -
            ∫ d : Fin p → ℝ, a d * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure p)|}) :=
        measure_mono hsub_union
    _ ≤ ∑ v ∈ 𝒩, atomsMeasure p k {D |
          t ≤ |(k : ℝ)⁻¹ * (∑ i : Fin k, a (D i) * ((p : ℝ) * (v ⬝ᵥ D i) ^ 2)) -
            ∫ d : Fin p → ℝ, a d * ((p : ℝ) * (v ⬝ᵥ d) ^ 2) ∂(sphereMeasure p)|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ 𝒩, ENNReal.ofReal (2 * Real.exp (-5 * (p : ℝ))) := by
        refine Finset.sum_le_sum fun v hv => ?_
        refine le_trans (bernstein_1d_tail hp0 hk0 (h𝒩_sph v hv) ha_meas ha_bd ht_pos) ?_
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hneg : -(k : ℝ) * t ^ 2 / (64 + 8 * t) = -((k : ℝ) * t ^ 2 / (64 + 8 * t)) := by ring
        linarith
    _ = (𝒩.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-5 * (p : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((9 : ℝ) ^ p) * ENNReal.ofReal (2 * Real.exp (-5 * (p : ℝ))) := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h𝒩_card)
    _ = ENNReal.ofReal ((9 : ℝ) ^ p * (2 * Real.exp (-5 * (p : ℝ)))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2.8 * (p : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (9 : ℝ) ^ p * (2 * Real.exp (-5 * (p : ℝ)))
            ≤ Real.exp (2.2 * (p : ℝ)) * (2 * Real.exp (-5 * (p : ℝ))) :=
              mul_le_mul_of_nonneg_right (nine_pow_le_exp_two_point_two p) (by positivity)
          _ = 2 * Real.exp (-2.8 * (p : ℝ)) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ## 3. Hoeffding's Inequality for Bounded Variables on `atomsMeasure` -/

/-- Hoeffding's MGF lemma: for `μ ∈ [-1, 1]` and `s : ℝ`,
    `((1 + μ) / 2) e^s + ((1 - μ) / 2) e^{-s} ≤ exp(s μ + s² / 2)`. -/
lemma hoeffding_cosh_bound {μ : ℝ} (hμ : |μ| ≤ 1) (s : ℝ) :
    ((1 + μ) / 2) * Real.exp s + ((1 - μ) / 2) * Real.exp (-s) ≤
      Real.exp (s * μ + s ^ 2 / 2) := by
  have hμ1 : -1 ≤ μ := (abs_le.mp hμ).1
  have hμ2 : μ ≤ 1 := (abs_le.mp hμ).2
  let q : ℝ → ℝ := fun u => ((1 + μ) / 2) * Real.exp u + ((1 - μ) / 2) * Real.exp (-u)
  have hq_pos : ∀ u : ℝ, 0 < q u := by
    intro u
    have h1 : 0 ≤ ((1 + μ) / 2) * Real.exp u := mul_nonneg (by linarith) (Real.exp_nonneg u)
    have h2 : 0 ≤ ((1 - μ) / 2) * Real.exp (-u) := mul_nonneg (by linarith) (Real.exp_nonneg (-u))
    have hsum : 0 < ((1 + μ) / 2) * Real.exp u + ((1 - μ) / 2) * Real.exp (-u) := by
      by_cases h : μ = 1
      · subst h; positivity
      · have : 0 < (1 - μ) / 2 := by have := lt_of_le_of_ne hμ2 h; linarith
        have : 0 < ((1 - μ) / 2) * Real.exp (-u) := mul_pos this (Real.exp_pos _)
        linarith
    exact hsum
  let φ : ℝ → ℝ := fun u => Real.log (q u) - u * μ - u ^ 2 / 2
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, q]
    have hq0 : ((1 + μ) / 2) * Real.exp 0 + ((1 - μ) / 2) * Real.exp (-0) = 1 := by simp; ring
    rw [hq0, Real.log_one]; ring
  let ψ : ℝ → ℝ := fun u =>
    (((1 + μ) / 2) * Real.exp u - ((1 - μ) / 2) * Real.exp (-u)) / q u - μ - u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (ψ u) u := by
    intro u
    have hq_deriv : HasDerivAt q (((1 + μ) / 2) * Real.exp u - ((1 - μ) / 2) * Real.exp (-u)) u := by
      have h1 := (Real.hasDerivAt_exp u).const_mul ((1 + μ) / 2)
      have h2 := ((hasDerivAt_neg u).exp).const_mul ((1 - μ) / 2)
      convert h1.add h2 using 1; ring
    have hlog := hq_deriv.log (ne_of_gt (hq_pos u))
    have hlin : HasDerivAt (fun x : ℝ => x * μ) μ u := by
      simpa using (hasDerivAt_id u).mul_const μ
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      have h := ((hasDerivAt_pow 2 u).div_const 2)
      convert h using 1; ring
    have hcomb := (hlog.sub hlin).sub hsq
    exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, q]
    have hq0 : ((1 + μ) / 2) * Real.exp 0 + ((1 - μ) / 2) * Real.exp (-0) = 1 := by simp; ring
    rw [hq0]; simp; ring
  have hψ_deriv_le : ∀ u : ℝ, ∃ d : ℝ, HasDerivAt ψ d u ∧ d ≤ 0 := by
    intro u
    let A := ((1 + μ) / 2) * Real.exp u
    let B := ((1 - μ) / 2) * Real.exp (-u)
    have hA : 0 ≤ A := mul_nonneg (by linarith) (Real.exp_nonneg u)
    have hB : 0 ≤ B := mul_nonneg (by linarith) (Real.exp_nonneg (-u))
    have hq_deriv : HasDerivAt q (A - B) u := by
      have h1 := (Real.hasDerivAt_exp u).const_mul ((1 + μ) / 2)
      have h2 := ((hasDerivAt_neg u).exp).const_mul ((1 - μ) / 2)
      convert h1.add h2 using 1; ring
    have hnum_deriv : HasDerivAt (fun x => ((1 + μ) / 2) * Real.exp x - ((1 - μ) / 2) * Real.exp (-x))
        (A + B) u := by
      have h1 := (Real.hasDerivAt_exp u).const_mul ((1 + μ) / 2)
      have h2 := ((hasDerivAt_neg u).exp).const_mul ((1 - μ) / 2)
      convert h1.sub h2 using 1; ring
    have hdiv := hnum_deriv.div hq_deriv (ne_of_gt (hq_pos u))
    have hsub := (hdiv.sub (hasDerivAt_const u μ)).sub (hasDerivAt_id u)
    refine ⟨((A + B) * q u - (A - B) * (A - B)) / (q u) ^ 2 - 0 - 1, hsub, ?_⟩
    have hqeq : q u = A + B := rfl
    rw [hqeq]
    have hpos : 0 < (A + B) ^ 2 := sq_pos_of_pos (hq_pos u)
    rw [sub_zero, sub_nonpos, div_le_one hpos]
    nlinarith [sq_nonneg (A - B)]
  have hψ_anti : Antitone ψ := by
    refine antitone_of_deriv_nonpos (fun u => (hψ_deriv_le u).choose_spec.1.differentiableAt) fun u => ?_
    obtain ⟨d, hd, hdle⟩ := hψ_deriv_le u
    rwa [hd.deriv]
  have hφ_le : φ s ≤ 0 := by
    by_cases hs : 0 ≤ s
    · have hanti : AntitoneOn φ (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun u _ => (hφ_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hφ_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu => ?_
        rw [(hφ_deriv u).deriv]
        have hu0 : (0 : ℝ) ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        exact (hψ_anti hu0).trans_eq hψ0
      exact (hanti (by simp) hs hs).trans_eq hφ0
    · push Not at hs
      have hmono : MonotoneOn φ (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun u _ => (hφ_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hφ_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu => ?_
        rw [(hφ_deriv u).deriv]
        have hu0 : u ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using hu)
        exact hψ0.symm.trans_le (hψ_anti hu0)
      exact (hmono (le_of_lt hs) (by simp) (le_of_lt hs)).trans_eq hφ0
  have hlog_le : Real.log (q s) ≤ s * μ + s ^ 2 / 2 := by dsimp only [φ] at hφ_le; linarith
  calc q s = Real.exp (Real.log (q s)) := (Real.exp_log (hq_pos s)).symm
    _ ≤ Real.exp (s * μ + s ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-- **Hoeffding's inequality** for i.i.d. bounded `f : ℝ^p → [-1, 1]` under `atomsMeasure p k`. -/
theorem hoeffding_bounded_symm {p k : ℕ} (hk : 0 < k)
    {f : (Fin p → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ d, |f d| ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let μ := ∫ d : Fin p → ℝ, f d ∂(sphereMeasure p)
    atomsMeasure p k {D : Fin k → Fin p → ℝ |
      t ≤ |(∑ i : Fin k, f (D i)) / (k : ℝ) - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * t ^ 2 / 2)) := by
  intro μ
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hf_int : Integrable f (sphereMeasure p) := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun d => by rw [Real.norm_eq_abs]; exact hf_bd d)
  have hμ_bd : |μ| ≤ 1 := by
    calc |μ| ≤ ∫ d, |f d| ∂(sphereMeasure p) := abs_integral_le_integral_abs
      _ ≤ ∫ _d, (1 : ℝ) ∂(sphereMeasure p) := integral_mono hf_int.abs (integrable_const 1) hf_bd
      _ = 1 := by simp [Measure.real, measure_univ]
  have honesided : ∀ (sgn : ℝ), |sgn| = 1 →
      atomsMeasure p k {D : Fin k → Fin p → ℝ |
        t ≤ sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / 2)) := by
    intro sgn hsgn
    let g : (Fin p → ℝ) → ℝ := fun d => sgn * f d
    let μg : ℝ := sgn * μ
    have hg_meas : Measurable g := measurable_const.mul hf_meas
    have hg_bd : ∀ d, |g d| ≤ 1 := fun d => by
      dsimp only [g]; rw [abs_mul, hsgn, one_mul]; exact hf_bd d
    have hg_int : Integrable g (sphereMeasure p) := hf_int.const_mul sgn
    have hμg_eq : (∫ d, g d ∂(sphereMeasure p)) = μg := by
      dsimp only [g, μg]; rw [integral_const_mul]
    have hμg_bd : |μg| ≤ 1 := by dsimp only [μg]; rw [abs_mul, hsgn, one_mul]; exact hμ_bd
    have hmgf1 : (∫ d, Real.exp (t * (g d - μg)) ∂(sphereMeasure p)) ≤ Real.exp (t ^ 2 / 2) := by
      have hconv : ∀ d : Fin p → ℝ,
          Real.exp (t * g d) ≤ ((1 + g d) / 2) * Real.exp t + ((1 - g d) / 2) * Real.exp (-t) := by
        intro d
        have hgd := abs_le.mp (hg_bd d)
        have h1 : 0 ≤ (1 + g d) / 2 := by linarith
        have h2 : 0 ≤ (1 - g d) / 2 := by linarith
        have hsum : (1 + g d) / 2 + (1 - g d) / 2 = 1 := by ring
        have hcomb : t * g d = ((1 + g d) / 2) * t + ((1 - g d) / 2) * (-t) := by ring
        rw [hcomb]
        simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t)) h1 h2 hsum
      have hint_exp : Integrable (fun d => Real.exp (t * g d)) (sphereMeasure p) := by
        refine (integrable_const (Real.exp t)).mono'
          (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun d => ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (by have := (abs_le.mp (hg_bd d)).2; nlinarith)
      have hint_lin1 : Integrable (fun d => ((1 + g d) / 2) * Real.exp t) (sphereMeasure p) :=
        (((integrable_const (1 : ℝ)).add hg_int).div_const 2).mul_const (Real.exp t)
      have hint_lin2 : Integrable (fun d => ((1 - g d) / 2) * Real.exp (-t)) (sphereMeasure p) :=
        (((integrable_const (1 : ℝ)).sub hg_int).div_const 2).mul_const (Real.exp (-t))
      have hint_lin : Integrable (fun d => ((1 + g d) / 2) * Real.exp t +
          ((1 - g d) / 2) * Real.exp (-t)) (sphereMeasure p) := hint_lin1.add hint_lin2
      have hle1 : (∫ d, Real.exp (t * g d) ∂(sphereMeasure p)) ≤
          ((1 + μg) / 2) * Real.exp t + ((1 - μg) / 2) * Real.exp (-t) := by
        calc ∫ d, Real.exp (t * g d) ∂(sphereMeasure p)
            ≤ ∫ d, (((1 + g d) / 2) * Real.exp t + ((1 - g d) / 2) * Real.exp (-t))
                ∂(sphereMeasure p) := integral_mono hint_exp hint_lin hconv
          _ = (∫ d, ((1 + g d) / 2) * Real.exp t ∂(sphereMeasure p)) +
              (∫ d, ((1 - g d) / 2) * Real.exp (-t) ∂(sphereMeasure p)) :=
              integral_add hint_lin1 hint_lin2
          _ = ((1 + μg) / 2) * Real.exp t + ((1 - μg) / 2) * Real.exp (-t) := by
              rw [integral_mul_const, integral_mul_const, integral_div, integral_div,
                integral_add (integrable_const (1 : ℝ)) hg_int,
                integral_sub (integrable_const (1 : ℝ)) hg_int,
                integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
                one_mul, hμg_eq]
      have hle2 := le_trans hle1 (hoeffding_cosh_bound hμg_bd t)
      have hfactor : ∀ d : Fin p → ℝ, Real.exp (t * (g d - μg)) =
          Real.exp (-(t * μg)) * Real.exp (t * g d) := fun d => by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [hfactor, integral_const_mul]
      calc Real.exp (-(t * μg)) * ∫ d, Real.exp (t * g d) ∂(sphereMeasure p)
          ≤ Real.exp (-(t * μg)) * Real.exp (t * μg + t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hle2 (Real.exp_nonneg _)
        _ = Real.exp (t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hint_shift : Integrable (fun d => Real.exp (t * (g d - μg))) (sphereMeasure p) := by
      refine (integrable_const (Real.exp (2 * t))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hg_meas.sub measurable_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun d => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by
        have h1 := (abs_le.mp (hg_bd d)).2
        have h2 := (abs_le.mp hμg_bd).1
        nlinarith)
    have hprod_lint :
        (∫⁻ D : Fin k → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (t * ∑ i : Fin k, (g (D i) - μg))) ∂(atomsMeasure p k)) ≤
        ENNReal.ofReal (Real.exp ((k : ℝ) * (t ^ 2 / 2))) := by
      have hrew : ∀ D : Fin k → Fin p → ℝ,
          ENNReal.ofReal (Real.exp (t * ∑ i : Fin k, (g (D i) - μg))) =
          ∏ i : Fin k, ENNReal.ofReal (Real.exp (t * (g (D i) - μg))) := by
        intro D
        rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      simp_rw [hrew]
      unfold atomsMeasure
      rw [lintegral_fin_prod_eq_prod (f := fun _ d => ENNReal.ofReal (Real.exp (t * (g d - μg))))
        (fun _ => (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hg_meas.sub measurable_const))).ennreal_ofReal)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ofReal_integral_eq_lintegral_ofReal hint_shift (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
      calc (ENNReal.ofReal (∫ d, Real.exp (t * (g d - μg)) ∂(sphereMeasure p))) ^ k
          ≤ (ENNReal.ofReal (Real.exp (t ^ 2 / 2))) ^ k :=
            pow_le_pow_left' (ENNReal.ofReal_le_ofReal hmgf1) k
        _ = ENNReal.ofReal ((Real.exp (t ^ 2 / 2)) ^ k) :=
            (ENNReal.ofReal_pow (Real.exp_nonneg _) k).symm
        _ = ENNReal.ofReal (Real.exp ((k : ℝ) * (t ^ 2 / 2))) := by rw [← Real.exp_nat_mul]
    have hmeas_sum : Measurable (fun D : Fin k → Fin p → ℝ =>
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin k, (g (D i) - μg)))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun i _ =>
          (hg_meas.sub measurable_const).comp (measurable_pi_apply i)))).ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := atomsMeasure p k) hmeas_sum.aemeasurable
      (ENNReal.ofReal (Real.exp ((k : ℝ) * t ^ 2)))
    have hsub : {D : Fin k → Fin p → ℝ | t ≤ sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} ⊆
        {D : Fin k → Fin p → ℝ | ENNReal.ofReal (Real.exp ((k : ℝ) * t ^ 2)) ≤
          ENNReal.ofReal (Real.exp (t * ∑ i : Fin k, (g (D i) - μg)))} := by
      intro D hD
      have hD' : t ≤ sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ) := hD
      have hsum : ∑ i : Fin k, (g (D i) - μg) =
          (k : ℝ) * (sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)) := by
        simp only [g, μg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hkR]
      change ENNReal.ofReal (Real.exp ((k : ℝ) * t ^ 2)) ≤
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin k, (g (D i) - μg)))
      rw [hsum]
      have hkt : (k : ℝ) * t ≤ (k : ℝ) * (sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)) :=
        mul_le_mul_of_nonneg_left hD' (le_of_lt hkR)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    have hmul := le_trans (mul_le_mul_right (measure_mono hsub) _) (le_trans hmarkov hprod_lint)
    calc atomsMeasure p k {D | t ≤ sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)}
        = ENNReal.ofReal (Real.exp (-((k : ℝ) * t ^ 2))) *
            (ENNReal.ofReal (Real.exp ((k : ℝ) * t ^ 2)) *
              atomsMeasure p k {D | t ≤ sgn * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) * t ^ 2))) *
            ENNReal.ofReal (Real.exp ((k : ℝ) * (t ^ 2 / 2))) := mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            congr 2; ring
  have hsub_two : {D : Fin k → Fin p → ℝ | t ≤ |(∑ i : Fin k, f (D i)) / (k : ℝ) - μ|} ⊆
      {D | t ≤ 1 * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} ∪
      {D | t ≤ (-1) * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} := by
    intro D hD
    have hD' : t ≤ |(∑ i : Fin k, f (D i)) / (k : ℝ) - μ| := hD
    rcases le_abs.mp hD' with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  calc atomsMeasure p k {D | t ≤ |(∑ i : Fin k, f (D i)) / (k : ℝ) - μ|}
      ≤ atomsMeasure p k ({D | t ≤ 1 * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} ∪
          {D | t ≤ (-1) * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)}) := measure_mono hsub_two
    _ ≤ atomsMeasure p k {D | t ≤ 1 * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} +
        atomsMeasure p k {D | t ≤ (-1) * ((∑ i : Fin k, f (D i)) / (k : ℝ) - μ)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / 2)) +
        ENNReal.ofReal (Real.exp (-(k : ℝ) * t ^ 2 / 2)) :=
        add_le_add (honesided 1 (by norm_num)) (honesided (-1) (by norm_num))
    _ = ENNReal.ofReal (2 * Real.exp (-(k : ℝ) * t ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-! ## 4. Spherical quadratic-form tail and supporting maximum-atom bound -/

/-- Elementary logarithmic inequality for chi-squared MGF:
    `-(1/2) log(1 - x) - x/2 ≤ x² / (4(1 - |x|))` for all `x ∈ (-1, 1)`. -/
lemma neg_half_log_one_sub_le {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - x) - x / 2 ≤ x ^ 2 / (4 * (1 - |x|)) := by
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0]
    let f : ℝ → ℝ := fun u => u ^ 2 / (4 * (1 - u)) + (1 / 2 : ℝ) * Real.log (1 - u) + u / 2
    have hf0 : f 0 = 0 := by simp [f]
    have hf_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt f (u ^ 2 / (4 * (1 - u) ^ 2)) u := by
      intro u hu
      have h1u : 1 - u ≠ 0 := by linarith [hu.2]
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 / (4 * (1 - t)))
          ((2 * u * (4 * (1 - u)) - u ^ 2 * (-4)) / (4 * (1 - u)) ^ 2) u := by
        have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hden : HasDerivAt (fun t : ℝ => 4 * (1 - t)) (-4) u := by
          have h := hsub.const_mul 4
          simpa [mul_neg, mul_one] using h
        have hdiv := hnum.div hden (by positivity : 4 * (1 - u) ≠ 0)
        exact hdiv
      have hd2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 - t))
          (-(1 / 2 : ℝ) / (1 - u)) u := by
        have hlog := hsub.log h1u
        have hmul := hlog.const_mul (1 / 2 : ℝ)
        convert hmul using 1; ring
      have hd3 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const 2
      convert (hd1.add hd2).add hd3 using 1
      field_simp [h1u]
      ring
    have hmono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf_deriv u (Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hu))).differentiableAt.differentiableWithinAt)
        fun u hu => ?_
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hu)
      rw [(hf_deriv u hu').deriv]
      positivity
    have hge : 0 ≤ f x := hf0 ▸ hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hx0, hx2⟩ hx0
    dsimp only [f] at hge; linarith
  · push Not at hx0
    let u := -x
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have hu1 : u < 1 := by dsimp only [u]; linarith
    rw [abs_of_neg hx0]
    let g : ℝ → ℝ := fun t => t ^ 2 / 4 + (1 / 2 : ℝ) * Real.log (1 + t) - t / 2
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g (t ^ 2 / (2 * (1 + t))) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (t / 2) t := by
        convert (hasDerivAt_pow 2 t).div_const 4 using 1; ring
      have hd2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log (1 + s))
          (1 / (2 * (1 + t))) t := by
        have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hlog := hadd.log h1t
        have hmul := hlog.const_mul (1 / 2 : ℝ)
        convert hmul using 1
        field_simp [h1t]
      have hd3 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      convert (hd1.add hd2).sub hd3 using 1
      field_simp [h1t]
      ring
    have hmono : MonotoneOn g (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using ht))).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using ht)
      rw [(hg_deriv t ht').deriv]
      have : 0 < 1 + t := by linarith [ht'.1]
      positivity
    have hge : 0 ≤ g u := hg0 ▸ hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨le_of_lt hu0, hu1⟩ (le_of_lt hu0)
    have h1 : -(1 / 2 : ℝ) * Real.log (1 - x) - x / 2 ≤ x ^ 2 / 4 := by
      dsimp only [g, u] at hge
      rw [show 1 + -x = 1 - x by ring, neg_sq] at hge
      linarith
    have h2 : x ^ 2 / 4 ≤ x ^ 2 / (4 * (1 - -x)) := by
      have hden : 0 < 4 * (1 - -x) := by linarith
      rw [div_le_div_iff₀ (by norm_num) hden]
      nlinarith [sq_nonneg x]
    exact le_trans h1 h2

/-- **Lemma 4.1, Part 2 (Universal spherical quadratic-form tail):**
    For `p ≥ 4`, nonscalar `G_sym`, and `t > 0`,
    `Pr(dᵀ Ĝ d ≥ t) ≤ e^{-0.09 p} + exp(-t² / (8 (1 + 2/p + (μ(Ĝ)/p) t)))`. -/
theorem spherical_quadForm_tail {p : ℕ} (hp : 4 ≤ p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : NonScalarSym G) {t : ℝ} (ht : 0 < t) :
    let Ghat := normG G
    let μ := muOp Ghat
    sphereMeasure p {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)} ≤
      ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ)) +
        Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)))) := by
  intro Ghat μ
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  obtain ⟨U, ev, hU1, hU2, hspec⟩ := isHermitian_spectral_decomp (normG_isHermitian G)
  have htr : ∑ r : Fin p, ev r = 0 := by
    have h1 := normG_trace hp0 G
    have h2 : (U * Matrix.diagonal ev * Uᵀ).trace = ∑ r : Fin p, ev r := by
      rw [Matrix.trace_mul_comm (U * Matrix.diagonal ev) Uᵀ, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, Matrix.trace_diagonal]
    rw [← h2, ← hspec]; exact h1
  have hfrob : ∑ r : Fin p, (ev r) ^ 2 = (p : ℝ) * ((p : ℝ) + 2) / 2 := by
    have h1 := normG_frobNormSq hp0 hG
    have h2 : frobNormSq (U * Matrix.diagonal ev * Uᵀ) = ∑ r : Fin p, (ev r) ^ 2 := by
      rw [frobNormSq_conj_orth hU1, frobNormSq_eq_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Matrix.diagonal_apply]
    rw [← h2, ← hspec]; exact h1
  have hev_le : ∀ r : Fin p, |ev r| ≤ μ := by
    intro r
    have h1 := opNorm_diagonal_eq_sup hp0 ev r
    have h2 : opNorm (Matrix.diagonal ev) = μ := by
      dsimp only [μ, muOp, Ghat]
      rw [hspec, opNorm_conj_orth hU1]
    exact h2 ▸ h1
  have hμ_nonneg : 0 ≤ μ := opNorm_nonneg Ghat
  let A : ℝ := (p : ℝ) * ((p : ℝ) + 2) / 2
  let B : ℝ := 2 * μ
  let s : ℝ := (p : ℝ) * t / 2
  let lam : ℝ := s / (2 * A + B * s)
  have hA : 0 < A := by positivity
  have hs : 0 < s := by positivity
  have hlam_pos : 0 < lam := by positivity
  have h2lam_lt : 2 * lam * μ < 1 := by
    have hden : 0 < 2 * A + 2 * μ * s := by positivity
    have hrew : 2 * lam * μ = (2 * μ * s) / (2 * A + 2 * μ * s) := by
      dsimp only [lam, B]; ring
    rw [hrew, div_lt_one hden]
    linarith
  have ha_lt : ∀ r : Fin p, lam * ev r < 1 / 2 := by
    intro r
    have h1 : lam * ev r ≤ lam * μ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hev_le r)) (le_of_lt hlam_pos)
    linarith
  have hmgf_Q :
      (∫⁻ g : Fin p → ℝ, ENNReal.ofReal (Real.exp (lam * ∑ r : Fin p, ev r * (g r) ^ 2))
        ∂(stdGauss p)) ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * A / (1 - lam * B))) := by
    have hrew : ∀ g : Fin p → ℝ, lam * ∑ r : Fin p, ev r * (g r) ^ 2 =
        ∑ r : Fin p, (lam * ev r) * (g r) ^ 2 := fun g => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hrew]
    rw [stdGauss_exp_diag_sq_lintegral ha_lt]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_eq : ∏ r : Fin p, (Real.sqrt (1 - 2 * (lam * ev r)))⁻¹ =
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
        lam ^ 2 * (ev r) ^ 2 / (1 - lam * B) := by
      intro r
      have hx_abs : |2 * (lam * ev r)| ≤ 2 * lam * μ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlam_pos]
        nlinarith [hev_le r]
      have hx1 : -1 < 2 * (lam * ev r) := by linarith [(abs_le.mp hx_abs).1]
      have hx2 : 2 * (lam * ev r) < 1 := by linarith [(abs_le.mp hx_abs).2]
      have hstep := neg_half_log_one_sub_le hx1 hx2
      have hden1 : 0 < 1 - lam * B := by dsimp only [B]; linarith
      have hden2 : 1 - lam * B ≤ 1 - |2 * (lam * ev r)| := by dsimp only [B]; linarith
      calc -(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - lam * ev r
          = -(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - (2 * (lam * ev r)) / 2 := by ring
        _ ≤ (2 * (lam * ev r)) ^ 2 / (4 * (1 - |2 * (lam * ev r)|)) := hstep
        _ = lam ^ 2 * (ev r) ^ 2 / (1 - |2 * (lam * ev r)|) := by
            have hne : 1 - |2 * (lam * ev r)| ≠ 0 := by linarith
            field_simp [hne]; ring
        _ ≤ lam ^ 2 * (ev r) ^ 2 / (1 - lam * B) :=
            div_le_div_of_nonneg_left (by positivity) hden1 hden2
    calc ∑ r : Fin p, (-(1 / 2 : ℝ) * Real.log (1 - 2 * (lam * ev r)) - lam * ev r)
        ≤ ∑ r : Fin p, lam ^ 2 * (ev r) ^ 2 / (1 - lam * B) :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = lam ^ 2 * (∑ r : Fin p, (ev r) ^ 2) / (1 - lam * B) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = lam ^ 2 * A / (1 - lam * B) := by rw [hfrob]
  have hQ_tail :
      stdGauss p {g : Fin p → ℝ | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)))) := by
    have hmeas : Measurable (fun g : Fin p → ℝ =>
        ENNReal.ofReal (Real.exp (lam * ∑ r : Fin p, ev r * (g r) ^ 2))) := by
      have hc : Continuous (fun g : Fin p → ℝ => Real.exp (lam * ∑ r : Fin p, ev r * (g r) ^ 2)) := by
        fun_prop
      exact hc.measurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGauss p) hmeas.aemeasurable
      (ENNReal.ofReal (Real.exp (lam * s)))
    have hsub : {g : Fin p → ℝ | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2} ⊆
        {g : Fin p → ℝ | ENNReal.ofReal (Real.exp (lam * s)) ≤
          ENNReal.ofReal (Real.exp (lam * ∑ r : Fin p, ev r * (g r) ^ 2))} := by
      intro g hg
      have hg' : s ≤ ∑ r : Fin p, ev r * (g r) ^ 2 := hg
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hg' (le_of_lt hlam_pos)))
    have hmul := le_trans (mul_le_mul_right (measure_mono hsub) _) (le_trans hmarkov hmgf_Q)
    have hexp_eq : lam ^ 2 * A / (1 - lam * B) - lam * s =
        -t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)) := by
      have hden1 : 2 * A + B * s ≠ 0 := by positivity
      have h1 : 1 - lam * B = 2 * A / (2 * A + B * s) := by
        rw [eq_div_iff hden1]
        dsimp only [lam]
        have hcancel : s / (2 * A + B * s) * B * (2 * A + B * s) = s * B := by
          calc s / (2 * A + B * s) * B * (2 * A + B * s)
              = (s / (2 * A + B * s) * (2 * A + B * s)) * B := by ring
            _ = s * B := by rw [div_mul_cancel₀ _ hden1]
        linarith
      rw [h1]
      dsimp only [lam, A, B, s]
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      have hden2 : 8 * (1 + 2 / (p : ℝ) + μ / (p : ℝ) * t) ≠ 0 := by positivity
      have hden3 : 2 * ((p : ℝ) * ((p : ℝ) + 2) / 2) + 2 * μ * ((p : ℝ) * t / 2) ≠ 0 := by positivity
      field_simp [hpne, hden2, hden3]
      ring
    calc stdGauss p {g | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2}
        = ENNReal.ofReal (Real.exp (-(lam * s))) *
            (ENNReal.ofReal (Real.exp (lam * s)) *
              stdGauss p {g | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(lam * s))) *
            ENNReal.ofReal (Real.exp (lam ^ 2 * A / (1 - lam * B))) := mul_le_mul_right hmul _
      _ = ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← hexp_eq]
            congr 2; ring
  -- Rotate `d = U d'` back to `stdGauss` and apply union bound with `{‖g‖₂² ≤ p / 2}`
  have hset_meas : MeasurableSet {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)} := by
    have hc : Continuous (fun d : Fin p → ℝ => frobInner Ghat (rankOneMat d)) := by
      simp_rw [frobInner_rankOneMat]
      unfold dotProduct Matrix.mulVec
      fun_prop
    exact hc.measurable measurableSet_Ici
  have hrot : sphereMeasure p {d | t ≤ frobInner Ghat (rankOneMat d)} =
      sphereMeasure p {d | t ≤ ∑ r : Fin p, ev r * (d r) ^ 2} := by
    have hmp := sphereMeasure_measurePreserving_orth hp0 hU1
    have hpre : (fun d : Fin p → ℝ => U.mulVec d) ⁻¹' {d | t ≤ frobInner Ghat (rankOneMat d)} =
        {d | t ≤ ∑ r : Fin p, ev r * (d r) ^ 2} := by
      ext d
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, frobInner_rankOneMat]
      have hq : U.mulVec d ⬝ᵥ Ghat.mulVec (U.mulVec d) = ∑ r : Fin p, ev r * (d r) ^ 2 := by
        dsimp only [Ghat]
        rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        calc U.mulVec d ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec d)
            = (d ᵥ* Uᵀ) ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec d) := by rw [Matrix.vecMul_transpose]
          _ = d ⬝ᵥ (Uᵀ * U).mulVec ((Matrix.diagonal ev).mulVec d) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = d ⬝ᵥ (Matrix.diagonal ev).mulVec d := by rw [hU1, Matrix.one_mulVec]
          _ = ∑ r : Fin p, ev r * (d r) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hq]
    rw [← hpre, ← Measure.map_apply hmp.measurable hset_meas, hmp.map_eq]
  rw [hrot]
  unfold sphereMeasure
  have hmeas_diag : MeasurableSet {d : Fin p → ℝ | t ≤ ∑ r : Fin p, ev r * (d r) ^ 2} := by
    have hc : Continuous (fun d : Fin p → ℝ => ∑ r : Fin p, ev r * (d r) ^ 2) := by fun_prop
    exact hc.measurable measurableSet_Ici
  rw [Measure.map_apply (unitNormalize_measurable p) hmeas_diag]
  have hsub : unitNormalize ⁻¹' {d : Fin p → ℝ | t ≤ ∑ r : Fin p, ev r * (d r) ^ 2} ⊆
      {g : Fin p → ℝ | euclidNormSq g ≤ (p : ℝ) / 2} ∪
      {g : Fin p → ℝ | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2} := by
    intro g hg
    by_cases hlow : euclidNormSq g ≤ (p : ℝ) / 2
    · exact Or.inl hlow
    · right
      push Not at hlow
      have hgne : g ≠ 0 := by
        intro h0; subst h0; simp [euclidNormSq] at hlow; linarith
      have hpos : 0 < euclidNormSq g := by linarith
      have hg' : t ≤ ∑ r : Fin p, ev r * (unitNormalize g r) ^ 2 := hg
      rw [unitNormalize_of_ne_zero hgne] at hg'
      have hrew : ∑ r : Fin p, ev r * (((euclidNorm g)⁻¹ • g) r) ^ 2 =
          (euclidNormSq g)⁻¹ * ∑ r : Fin p, ev r * (g r) ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, euclidNorm_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew] at hg'
      have h1 : t * euclidNormSq g ≤ ∑ r : Fin p, ev r * (g r) ^ 2 := by
        calc t * euclidNormSq g
            ≤ ((euclidNormSq g)⁻¹ * ∑ r : Fin p, ev r * (g r) ^ 2) * euclidNormSq g :=
              mul_le_mul_of_nonneg_right hg' (le_of_lt hpos)
          _ = ∑ r : Fin p, ev r * (g r) ^ 2 := by field_simp [ne_of_gt hpos]
      change s ≤ ∑ r : Fin p, ev r * (g r) ^ 2
      dsimp only [s]; nlinarith
  calc stdGauss p (unitNormalize ⁻¹' {d | t ≤ ∑ r : Fin p, ev r * (d r) ^ 2})
      ≤ stdGauss p ({g | euclidNormSq g ≤ (p : ℝ) / 2} ∪
          {g | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2}) := measure_mono hsub
    _ ≤ stdGauss p {g | euclidNormSq g ≤ (p : ℝ) / 2} +
        stdGauss p {g | s ≤ ∑ r : Fin p, ev r * (g r) ^ 2} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ))) +
        ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)))) :=
        add_le_add (chiSq_lower_tail p) hQ_tail
    _ = ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ)) +
        Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)))) :=
        (ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)).symm

lemma atomsMeasure_coord_law {p k : ℕ} (i : Fin k) :
    MeasurePreserving (fun D : Fin k → Fin p → ℝ => D i) (atomsMeasure p k) (sphereMeasure p) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  let t : Fin k → Set (Fin p → ℝ) := fun j => if j = i then s else Set.univ
  have hpre : (fun D : Fin k → Fin p → ℝ => D i) ⁻¹' s = Set.univ.pi t := by
    ext D
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro h j; split_ifs with hji
      · subst hji; exact h
      · trivial
    · intro h; simpa using h i
  rw [hpre, atomsMeasure, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp [t]
  · intro j _ hji; simp [t, hji, measure_univ]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Supporting Theorem 2, Part 2 bound (Universal maximum-atom upper bound):**
    For `p ≥ 4`, `1 ≤ k ≤ p(p+1)/2`, and deterministic `NonScalarSym G`, with probability at least
    `1 - p² e^{-0.09 p} - 1/p`, every atom satisfies
    `d_iᵀ Ĝ d_i ≤ 8 √(3 log p) + 48 (μ(Ĝ) / p) log p`. -/
theorem theorem2_part2_max_atom_upper_bound {p k : ℕ} (hp : 4 ≤ p)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ p * (p + 1) / 2)
    (G : Matrix (Fin p) (Fin p) ℝ) (hG : NonScalarSym G) :
    let Ghat := normG G
    atomsMeasure p k
      {D : Fin k → Fin p → ℝ |
        ¬ ∀ i : Fin k,
          frobInner Ghat (rankOneMat (D i)) ≤
            8 * Real.sqrt (3 * Real.log (p : ℝ)) +
              48 * (muOp Ghat / (p : ℝ)) * Real.log (p : ℝ)} ≤
      ENNReal.ofReal ((p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ)) + 1 / (p : ℝ)) := by
  intro Ghat
  let μ := muOp Ghat
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_le_p2 : k ≤ p ^ 2 := by
    have h1 : p * (p + 1) ≤ 2 * p ^ 2 := by nlinarith
    omega
  have hk_le_p2R : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hk_le_p2
  have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hkp_gt1 : 1 < (k : ℝ) * (p : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_lo
    nlinarith
  have hlog_kp_pos : 0 < Real.log ((k : ℝ) * (p : ℝ)) := Real.log_pos hkp_gt1
  have hlog_kp_le : Real.log ((k : ℝ) * (p : ℝ)) ≤ 3 * Real.log (p : ℝ) := by
    calc Real.log ((k : ℝ) * (p : ℝ))
        ≤ Real.log ((p : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 3 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
  let t : ℝ := 8 * Real.sqrt (Real.log ((k : ℝ) * (p : ℝ))) +
    16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ))
  have ht_pos : 0 < t := by
    have hμ0 : 0 ≤ μ := opNorm_nonneg Ghat
    have hsq : 0 < Real.sqrt (Real.log ((k : ℝ) * (p : ℝ))) := Real.sqrt_pos.mpr hlog_kp_pos
    have h2 : 0 ≤ 16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ)) := by positivity
    linarith
  have ht_le_target : t ≤ 8 * Real.sqrt (3 * Real.log (p : ℝ)) +
      48 * (μ / (p : ℝ)) * Real.log (p : ℝ) := by
    have hμ0 : 0 ≤ μ := opNorm_nonneg Ghat
    have hsq : Real.sqrt (Real.log ((k : ℝ) * (p : ℝ))) ≤ Real.sqrt (3 * Real.log (p : ℝ)) :=
      Real.sqrt_le_sqrt hlog_kp_le
    have hlin : 16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ)) ≤
        48 * (μ / (p : ℝ)) * Real.log (p : ℝ) := by
      calc 16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ))
          ≤ 16 * (μ / (p : ℝ)) * (3 * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_kp_le (by positivity)
        _ = 48 * (μ / (p : ℝ)) * Real.log (p : ℝ) := by ring
    linarith
  have hexp_bound : Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t))) ≤
      ((k : ℝ) * (p : ℝ))⁻¹ := by
    have h12p : 1 + 2 / (p : ℝ) ≤ 3 / 2 := by
      have : 2 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hμ0 : 0 ≤ μ := opNorm_nonneg Ghat
    have hden_pos : 0 < 8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t) := by positivity
    have hratio : Real.log ((k : ℝ) * (p : ℝ)) ≤
        t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)) := by
      rw [le_div_iff₀ hden_pos]
      by_cases hcase : (μ / (p : ℝ)) * t ≤ 3 / 2
      · have hden24 : 8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t) ≤ 24 := by linarith
        have ht2 : 64 * Real.log ((k : ℝ) * (p : ℝ)) ≤ t ^ 2 := by
          have h1 : 8 * Real.sqrt (Real.log ((k : ℝ) * (p : ℝ))) ≤ t := by
            have : 0 ≤ 16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ)) := by positivity
            linarith
          have h2 : (8 * Real.sqrt (Real.log ((k : ℝ) * (p : ℝ)))) ^ 2 ≤ t ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, Real.sq_sqrt (le_of_lt hlog_kp_pos)] at h2
          linarith
        nlinarith
      · push Not at hcase
        have hden16 : 8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t) ≤ 16 * ((μ / (p : ℝ)) * t) := by
          linarith
        have hlin : 16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ)) ≤ t := by
          have : 0 ≤ 8 * Real.sqrt (Real.log ((k : ℝ) * (p : ℝ))) := by positivity
          linarith
        calc Real.log ((k : ℝ) * (p : ℝ)) * (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t))
            ≤ Real.log ((k : ℝ) * (p : ℝ)) * (16 * ((μ / (p : ℝ)) * t)) :=
              mul_le_mul_of_nonneg_left hden16 (le_of_lt hlog_kp_pos)
          _ = (16 * (μ / (p : ℝ)) * Real.log ((k : ℝ) * (p : ℝ))) * t := by ring
          _ ≤ t * t := mul_le_mul_of_nonneg_right hlin (le_of_lt ht_pos)
          _ = t ^ 2 := (sq t).symm
    calc Real.exp (-t ^ 2 / (8 * (1 + 2 / (p : ℝ) + (μ / (p : ℝ)) * t)))
        ≤ Real.exp (-Real.log ((k : ℝ) * (p : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]; linarith
      _ = ((k : ℝ) * (p : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hsub : {D : Fin k → Fin p → ℝ |
        ¬ ∀ i : Fin k, frobInner Ghat (rankOneMat (D i)) ≤
          8 * Real.sqrt (3 * Real.log (p : ℝ)) + 48 * (μ / (p : ℝ)) * Real.log (p : ℝ)} ⊆
      ⋃ i : Fin k, (fun D : Fin k → Fin p → ℝ => D i) ⁻¹'
        {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)} := by
    intro D hD
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hD
    obtain ⟨i, hi⟩ := hD
    exact Set.mem_iUnion.mpr ⟨i, le_of_lt (lt_of_le_of_lt ht_le_target hi)⟩
  have hmeas_d : MeasurableSet {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)} := by
    have hc : Continuous (fun d : Fin p → ℝ => frobInner Ghat (rankOneMat d)) := by
      simp_rw [frobInner_rankOneMat]
      unfold dotProduct Matrix.mulVec
      fun_prop
    exact hc.measurable measurableSet_Ici
  calc atomsMeasure p k {D | ¬ ∀ i : Fin k, frobInner Ghat (rankOneMat (D i)) ≤
          8 * Real.sqrt (3 * Real.log (p : ℝ)) + 48 * (μ / (p : ℝ)) * Real.log (p : ℝ)}
      ≤ atomsMeasure p k (⋃ i : Fin k, (fun D : Fin k → Fin p → ℝ => D i) ⁻¹'
          {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)}) := measure_mono hsub
    _ ≤ ∑ i : Fin k, atomsMeasure p k ((fun D : Fin k → Fin p → ℝ => D i) ⁻¹'
          {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)}) := measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin k, sphereMeasure p {d : Fin p → ℝ | t ≤ frobInner Ghat (rankOneMat d)} := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmp := atomsMeasure_coord_law (p := p) (k := k) i
        rw [← Measure.map_apply hmp.measurable hmeas_d, hmp.map_eq]
    _ ≤ ∑ _i : Fin k, ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ)) + ((k : ℝ) * (p : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun _ _ => ?_
        refine le_trans (spherical_quadForm_tail hp hG ht_pos) ?_
        exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl hexp_bound)
    _ = (k : ENNReal) * ENNReal.ofReal (Real.exp (-0.09 * (p : ℝ)) + ((k : ℝ) * (p : ℝ))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal ((k : ℝ) * (Real.exp (-0.09 * (p : ℝ)) + ((k : ℝ) * (p : ℝ))⁻¹)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ ≤ ENNReal.ofReal ((p : ℝ) ^ 2 * Real.exp (-0.09 * (p : ℝ)) + 1 / (p : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hk_inv : (k : ℝ) * ((k : ℝ) * (p : ℝ))⁻¹ = 1 / (p : ℝ) := by
          field_simp [ne_of_gt hkR_pos, show (p : ℝ) ≠ 0 by linarith]
        rw [mul_add, hk_inv]
        exact add_le_add (mul_le_mul_of_nonneg_right hk_le_p2R (Real.exp_nonneg _)) le_rfl

end OverICARecoveryThreshold
