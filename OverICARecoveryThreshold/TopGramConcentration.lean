/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.MeasurableOrth
public import OverICARecoveryThreshold.SphereMoments
public import OverICARecoveryThreshold.RankOneScoreScale

/-!
# Lemma 3.2: Rademacher sign-flip Gram matrix concentration for thresholded atoms

Proves that for a fixed symmetric matrix `Ĝ ∈ 𝒮_p`, threshold `τ`, `p ≥ 4`, `1 ≤ k ≤ p²`, and
`M ≤ p / (20000 log p)`, the event that the thresholded top set
`I_+ = {i : d_iᵀ Ĝ d_i ≥ τ}` has size `m ≤ M` yet `‖D_+ D_+ᵀ - I_m‖_op > 1/4` has probability
at most `√5 / p + 2 exp(-p / (12000 log p))`.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Finite Rademacher sign-flip helpers -/

/-- Sign value `±1` associated to a boolean bit. -/
def signReal (b : Bool) : ℝ := if b then 1 else -1

lemma signReal_sq (b : Bool) : signReal b ^ 2 = 1 := by
  cases b <;> norm_num [signReal]

lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have h := hoeffding_cosh_bound (μ := 0) (by norm_num) x
  have hL : (1 + (0 : ℝ)) / 2 * Real.exp x + (1 - 0) / 2 * Real.exp (-x) = Real.cosh x := by
    rw [Real.cosh_eq]; ring
  have hR : x * (0 : ℝ) + x ^ 2 / 2 = x ^ 2 / 2 := by ring
  rw [hL, hR] at h
  exact h

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Average of `exp(∑_i s_i a_i)` over all `s : Fin m → Bool` equals `∏_i cosh(a_i)`. -/
lemma rademacher_exp_avg {m : ℕ} (a : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ i : Fin m, signReal (s i) * a i)) / (2 : ℝ) ^ m =
      ∏ i : Fin m, Real.cosh (a i) := by
  have hprod : ∏ i : Fin m, (Real.exp (a i) + Real.exp (-a i)) =
      ∑ s : Fin m → Bool, Real.exp (∑ i : Fin m, signReal (s i) * a i) := by
    have h1 : ∀ i : Fin m, Real.exp (a i) + Real.exp (-a i) =
        ∑ b : Bool, Real.exp (signReal b * a i) := fun i => by
      simp [signReal, add_comm]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.exp_sum]
  rw [← hprod]
  have h2 : (2 : ℝ) ^ m = ∏ _i : Fin m, (2 : ℝ) := by simp
  rw [h2, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.cosh_eq]

/-- Integrability of `exp(c * g)` under standard 1D Gaussian `𝒩(0, 1)`. -/
private lemma integrable_exp_linear_gauss (c : ℝ) :
    Integrable (fun g : ℝ => Real.exp (c * g)) (gaussianReal 0 1) := by
  refine integrable_gaussianReal_of_volume
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable ?_
  have hrew : (fun x : ℝ => stdGaussPDF1 x * Real.exp (c * x)) =
      fun x : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (c ^ 2 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * (x - c) ^ 2) := by
    funext x; unfold stdGaussPDF1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right c).const_mul _

/-- Integrability of `exp(a * g²)` under `𝒩(0, 1)` for `a < 1/2`. -/
private lemma integrable_exp_sq_gauss {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun g : ℝ => Real.exp (a * g ^ 2)) (gaussianReal 0 1) := by
  refine integrable_gaussianReal_of_volume
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).measurable ?_
  have hrew : (fun x : ℝ => stdGaussPDF1 x * Real.exp (a * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * a) / 2) * x ^ 2) := by
    funext x; unfold stdGaussPDF1
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

/-- Hubbard–Stratonovich MGF upper bound for squared Rademacher sum:
    for `λ ≥ 0` with `2 λ (∑ a_i²) < 1`,
    `E_s[exp(λ (∑ s_i a_i)²)] ≤ (1 - 2 λ ∑ a_i²)^{-1/2}`. -/
lemma rademacher_sq_mgf {m : ℕ} (a : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hdom : 2 * lam * (∑ i : Fin m, a i ^ 2) < 1) :
    (∑ s : Fin m → Bool, Real.exp (lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2)) / (2 : ℝ) ^ m ≤
      (Real.sqrt (1 - 2 * lam * (∑ i : Fin m, a i ^ 2)))⁻¹ := by
  set v2 : ℝ := ∑ i : Fin m, a i ^ 2
  have hhs : ∀ s : Fin m → Bool,
      Real.exp (lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2) =
        ∫ g : ℝ, Real.exp ((Real.sqrt (2 * lam) * ∑ i : Fin m, signReal (s i) * a i) * g)
          ∂(gaussianReal 0 1) := by
    intro s
    rw [gaussianReal_exp_linear_integral]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  simp_rw [hhs]
  rw [← integral_finset_sum _ (fun s _ => integrable_exp_linear_gauss _), ← integral_div]
  have hle_pt : ∀ g : ℝ,
      (∑ s : Fin m → Bool,
          Real.exp ((Real.sqrt (2 * lam) * ∑ i : Fin m, signReal (s i) * a i) * g)) / (2 : ℝ) ^ m ≤
        Real.exp ((lam * v2) * g ^ 2) := by
    intro g
    have hrew : (∑ s : Fin m → Bool,
        Real.exp ((Real.sqrt (2 * lam) * ∑ i : Fin m, signReal (s i) * a i) * g)) =
        ∑ s : Fin m → Bool,
          Real.exp (∑ i : Fin m, signReal (s i) * (Real.sqrt (2 * lam) * g * a i)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [mul_comm _ g, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, rademacher_exp_avg]
    calc ∏ i : Fin m, Real.cosh (Real.sqrt (2 * lam) * g * a i)
        ≤ ∏ i : Fin m, Real.exp ((Real.sqrt (2 * lam) * g * a i) ^ 2 / 2) :=
            prod_le_prod_of_nonneg (fun i _ => (Real.cosh_pos _).le)
              (fun i _ => cosh_le_exp_half_sq _)
      _ = Real.exp (∑ i : Fin m, (Real.sqrt (2 * lam) * g * a i) ^ 2 / 2) := by
            rw [Real.exp_sum]
      _ = Real.exp ((lam * v2) * g ^ 2) := by
            congr 1
            have hterm : ∀ i : Fin m,
                (Real.sqrt (2 * lam) * g * a i) ^ 2 / 2 = lam * g ^ 2 * a i ^ 2 := fun i => by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
            simp_rw [hterm, ← Finset.mul_sum]
            dsimp only [v2]; ring
  have hint_lhs : Integrable (fun g : ℝ =>
      (∑ s : Fin m → Bool,
        Real.exp ((Real.sqrt (2 * lam) * ∑ i : Fin m, signReal (s i) * a i) * g)) / (2 : ℝ) ^ m)
      (gaussianReal 0 1) :=
    (integrable_finset_sum _ fun s _ => integrable_exp_linear_gauss _).div_const _
  calc ∫ g : ℝ,
          (∑ s : Fin m → Bool,
            Real.exp ((Real.sqrt (2 * lam) * ∑ i : Fin m, signReal (s i) * a i) * g)) / (2 : ℝ) ^ m
          ∂(gaussianReal 0 1)
      ≤ ∫ g : ℝ, Real.exp ((lam * v2) * g ^ 2) ∂(gaussianReal 0 1) :=
          integral_mono hint_lhs (integrable_exp_sq_gauss (by linarith)) hle_pt
    _ = (Real.sqrt (1 - 2 * (lam * v2)))⁻¹ := gaussianReal_exp_sq_integral (by linarith)
    _ = (Real.sqrt (1 - 2 * lam * v2))⁻¹ := by ring_nf

/-- Second and fourth Rademacher moments:
    `E_s[(∑ s_i a_i)²] = ∑ a_i²` and `E_s[(∑ s_i a_i)⁴] ≤ 3 (∑ a_i²)²`. -/
lemma rademacher_sq_and_fourth_avg : ∀ {m : ℕ} (a : Fin m → ℝ),
    (∑ s : Fin m → Bool, (∑ i : Fin m, signReal (s i) * a i) ^ 2) / (2 : ℝ) ^ m =
      ∑ i : Fin m, a i ^ 2 ∧
    (∑ s : Fin m → Bool, (∑ i : Fin m, signReal (s i) * a i) ^ 4) / (2 : ℝ) ^ m ≤
      3 * (∑ i : Fin m, a i ^ 2) ^ 2
  | 0, a => by simp
  | m + 1, a => by
    obtain ⟨ih2, ih4⟩ := rademacher_sq_and_fourth_avg (fun i : Fin m => a i.succ)
    set v2 : ℝ := ∑ i : Fin m, a i.succ ^ 2
    have hv2_nn : 0 ≤ v2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsplit : ∀ f : (Fin (m + 1) → Bool) → ℝ,
        ∑ s : Fin (m + 1) → Bool, f s =
          ∑ t : Fin m → Bool, (f (Fin.cons true t) + f (Fin.cons false t)) := by
      intro f
      let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun s => (s 0, fun i => s i.succ)
          left_inv := fun ⟨b, t⟩ => Prod.ext rfl (funext fun i => rfl)
          right_inv := fun s => funext (Fin.cases rfl fun i => rfl) }
      rw [← Equiv.sum_comp e]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rw [← Finset.sum_add_distrib]
    have hsum_cons : ∀ (b : Bool) (t : Fin m → Bool),
        ∑ i : Fin (m + 1), signReal (Fin.cons (α := fun _ => Bool) b t i) * a i =
          signReal b * a 0 + ∑ i : Fin m, signReal (t i) * a i.succ := by
      intro b t
      rw [Fin.sum_univ_succ]
      rfl
    have h2 : (∑ s : Fin (m + 1) → Bool, (∑ i : Fin (m + 1), signReal (s i) * a i) ^ 2) /
        (2 : ℝ) ^ (m + 1) = a 0 ^ 2 + v2 := by
      rw [hsplit]
      have hterm : ∀ t : Fin m → Bool,
          (∑ i : Fin (m + 1), signReal (Fin.cons (α := fun _ => Bool) true t i) * a i) ^ 2 +
            (∑ i : Fin (m + 1), signReal (Fin.cons (α := fun _ => Bool) false t i) * a i) ^ 2 =
          2 * (a 0 ^ 2 + (∑ i : Fin m, signReal (t i) * a i.succ) ^ 2) := by
        intro t; rw [hsum_cons true t, hsum_cons false t]; simp only [signReal, ↓reduceIte,
          Bool.false_eq_true]; ring
      have hpow2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ 2 m
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        hpow2]
      push_cast
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      rw [show 2 * ((2 : ℝ) ^ m * a 0 ^ 2 + ∑ t : Fin m → Bool,
            (∑ i : Fin m, signReal (t i) * a i.succ) ^ 2) / ((2 : ℝ) ^ m * 2) =
          a 0 ^ 2 + (∑ t : Fin m → Bool, (∑ i : Fin m, signReal (t i) * a i.succ) ^ 2) /
            (2 : ℝ) ^ m by field_simp [h2m]]
      rw [ih2]
    have h4 : (∑ s : Fin (m + 1) → Bool, (∑ i : Fin (m + 1), signReal (s i) * a i) ^ 4) /
        (2 : ℝ) ^ (m + 1) ≤ 3 * (a 0 ^ 2 + v2) ^ 2 := by
      rw [hsplit]
      have hterm : ∀ t : Fin m → Bool,
          (∑ i : Fin (m + 1), signReal (Fin.cons (α := fun _ => Bool) true t i) * a i) ^ 4 +
            (∑ i : Fin (m + 1), signReal (Fin.cons (α := fun _ => Bool) false t i) * a i) ^ 4 =
          2 * (a 0 ^ 4 + 6 * a 0 ^ 2 * (∑ i : Fin m, signReal (t i) * a i.succ) ^ 2 +
            (∑ i : Fin m, signReal (t i) * a i.succ) ^ 4) := by
        intro t; rw [hsum_cons true t, hsum_cons false t]; simp only [signReal, ↓reduceIte,
          Bool.false_eq_true]; ring
      have hpow2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ 2 m
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hpow2]
      push_cast
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hlhs : 2 * (((2 : ℝ) ^ m * a 0 ^ 4 +
            6 * a 0 ^ 2 * ∑ t : Fin m → Bool, (∑ i : Fin m, signReal (t i) * a i.succ) ^ 2) +
            ∑ t : Fin m → Bool, (∑ i : Fin m, signReal (t i) * a i.succ) ^ 4) /
            ((2 : ℝ) ^ m * 2) =
          a 0 ^ 4 + 6 * a 0 ^ 2 * ((∑ t : Fin m → Bool,
            (∑ i : Fin m, signReal (t i) * a i.succ) ^ 2) / (2 : ℝ) ^ m) +
            (∑ t : Fin m → Bool, (∑ i : Fin m, signReal (t i) * a i.succ) ^ 4) / (2 : ℝ) ^ m := by
        field_simp [h2m]
      rw [hlhs, ih2]
      have ha4 : 0 ≤ a 0 ^ 4 := by positivity
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_succ]; exact h2
    · rw [Fin.sum_univ_succ]; exact h4

/-- `exp(-u) ≤ 1 - u + u² / 2` for `u ≥ 0`. -/
private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (x - 1 + Real.exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have := ((hasDerivAt_pow 2 x).div_const 2); convert this using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert (h1.add h2).sub h3 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        rw [(hderiv x).deriv]
        linarith [Real.add_one_le_exp (-x)])
  have hg0 : g 0 = 0 := by simp [g]
  have hge : g 0 ≤ g u := hmono (le_refl (0 : ℝ)) hu hu
  dsimp only [g] at hge hg0
  linarith

/-- Negative MGF bound for squared Rademacher sum:
    `E_s[exp(-λ (∑ s_i a_i)²)] ≤ exp(-λ v² + (3/2) λ² v⁴)`. -/
lemma rademacher_neg_sq_mgf {m : ℕ} (a : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ s : Fin m → Bool, Real.exp (-lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2)) / (2 : ℝ) ^ m ≤
      Real.exp (-lam * (∑ i : Fin m, a i ^ 2) + (3 / 2 : ℝ) * lam ^ 2 * (∑ i : Fin m, a i ^ 2) ^ 2) := by
  set v2 : ℝ := ∑ i : Fin m, a i ^ 2
  obtain ⟨h2, h4⟩ := rademacher_sq_and_fourth_avg a
  have hpt : ∀ s : Fin m → Bool,
      Real.exp (-lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2) ≤
        1 - lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2 +
          lam ^ 2 * (∑ i : Fin m, signReal (s i) * a i) ^ 4 / 2 := fun s => by
    have h1 := exp_neg_le_quad (u := lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2) (by positivity)
    rw [show -lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2 =
        -(lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2) by ring]
    linarith [show (lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2) ^ 2 / 2 =
        lam ^ 2 * (∑ i : Fin m, signReal (s i) * a i) ^ 4 / 2 by ring]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hpt s
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hrhs_eq : (∑ s : Fin m → Bool,
        (1 - lam * (∑ i : Fin m, signReal (s i) * a i) ^ 2 +
          lam ^ 2 * (∑ i : Fin m, signReal (s i) * a i) ^ 4 / 2)) / (2 : ℝ) ^ m =
      1 - lam * ((∑ s : Fin m → Bool, (∑ i : Fin m, signReal (s i) * a i) ^ 2) / (2 : ℝ) ^ m) +
        (lam ^ 2 / 2) * ((∑ s : Fin m → Bool, (∑ i : Fin m, signReal (s i) * a i) ^ 4) / (2 : ℝ) ^ m) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.sum_div]
    push_cast
    field_simp [h2m]
  rw [hrhs_eq, h2] at hdiv
  have hlin : 1 - lam * v2 + lam ^ 2 / 2 * ((∑ s : Fin m → Bool,
      (∑ i : Fin m, signReal (s i) * a i) ^ 4) / (2 : ℝ) ^ m) ≤
      1 + (-lam * v2 + (3 / 2 : ℝ) * lam ^ 2 * v2 ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ lam ^ 2 / 2)
    linarith
  exact (hdiv.trans hlin).trans (by linarith [Real.add_one_le_exp (-lam * v2 + (3 / 2 : ℝ) * lam ^ 2 * v2 ^ 2)])

/-! ## 2. Fixed-direction and net-based Gram concentration over finite signs -/

/-- Sign-flipped row matrix: flips entry `(i, r)` by `σ i r`. -/
def signFlipRows {p m : ℕ} (σ : Fin m → Fin p → Bool) (Dpos : Fin m → Fin p → ℝ) :
    Fin m → Fin p → ℝ :=
  fun i r => signReal (σ i r) * Dpos i r

private lemma quadForm_gramMat_signFlip {p m : ℕ} (σ : Fin m → Fin p → Bool)
    (Dpos : Fin m → Fin p → ℝ) (w : Fin m → ℝ) :
    w ⬝ᵥ (gramMat (signFlipRows σ Dpos)).mulVec w =
      ∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2 := by
  simp only [gramMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    rowsMat, Matrix.of_apply, signFlipRows]
  have h1 : ∀ r : Fin p,
      (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m,
          w i * (signReal (σ i r) * Dpos i r * (signReal (σ j r) * Dpos j r) * w j) := by
    intro r
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]

/-- Fixed-vector `w ∈ S^{m-1}` two-sided tail over uniform signs `σ : Fin m → Fin p → Bool`. -/
private lemma rademacher_gram_dir_tail {p m : ℕ}
    (Dpos : Fin m → Fin p → ℝ) (hunit : ∀ i : Fin m, Dpos i ∈ unitSphere p)
    {vmax2 : ℝ} (hvmax : 0 < vmax2) (hcoord : ∀ i : Fin m, ∀ r : Fin p, Dpos i r ^ 2 ≤ vmax2)
    {w : Fin m → ℝ} (hw : w ∈ unitSphere m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        δ ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w|).card : ℝ) / (2 : ℝ) ^ (m * p) ≤
      2 * Real.exp (-δ ^ 2 / (8 * vmax2)) := by
  have hv_sum : ∑ r : Fin p, (∑ i : Fin m, (w i * Dpos i r) ^ 2) = 1 := by
    calc ∑ r : Fin p, ∑ i : Fin m, (w i * Dpos i r) ^ 2
        = ∑ i : Fin m, w i ^ 2 * ∑ r : Fin p, Dpos i r ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i : Fin m, w i ^ 2 * 1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := mem_unitSphere_iff.mp (hunit i)
            unfold euclidNormSq at hi; rw [hi]
      _ = 1 := by simp only [mul_one]; exact mem_unitSphere_iff.mp hw
  have hv_le : ∀ r : Fin p, ∑ i : Fin m, (w i * Dpos i r) ^ 2 ≤ vmax2 := fun r => by
    calc ∑ i : Fin m, (w i * Dpos i r) ^ 2
        = ∑ i : Fin m, w i ^ 2 * Dpos i r ^ 2 :=
            Finset.sum_congr rfl fun i _ => mul_pow _ _ 2
      _ ≤ ∑ i : Fin m, w i ^ 2 * vmax2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcoord i r) (sq_nonneg _)
      _ = (∑ i : Fin m, w i ^ 2) * vmax2 := (Finset.sum_mul _ _ _).symm
      _ = vmax2 := by
            have hw1 := mem_unitSphere_iff.mp hw
            unfold euclidNormSq at hw1; rw [hw1, one_mul]
  have hv4_sum : ∑ r : Fin p, (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2 ≤ vmax2 := by
    calc ∑ r : Fin p, (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2
        ≤ ∑ r : Fin p, vmax2 * (∑ i : Fin m, (w i * Dpos i r) ^ 2) :=
            Finset.sum_le_sum fun r _ => by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hv_le r) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = vmax2 * ∑ r : Fin p, (∑ i : Fin m, (w i * Dpos i r) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = vmax2 := by rw [hv_sum, mul_one]
  have hquad_sub : ∀ σ : Fin m → Fin p → Bool,
      w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w =
        (∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) - 1 := fun σ => by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← euclidNormSq_eq_dotProduct,
      mem_unitSphere_iff.mp hw, quadForm_gramMat_signFlip]
  -- Swap `Fin m → Fin p → Bool` with `Fin p → Fin m → Bool` to factor the product over `r`
  have hfactor : ∀ (c : ℝ),
      (∑ σ : Fin m → Fin p → Bool,
          Real.exp (c * ∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2)) /
          (2 : ℝ) ^ (m * p) =
        ∏ r : Fin p,
          ((∑ s : Fin m → Bool,
              Real.exp (c * (∑ i : Fin m, signReal (s i) * (w i * Dpos i r)) ^ 2)) / (2 : ℝ) ^ m) := by
    intro c
    let e : (Fin p → Fin m → Bool) ≃ (Fin m → Fin p → Bool) := Equiv.piComm _
    rw [← Equiv.sum_comp e]
    have hprod_eq : ∏ r : Fin p, (∑ s : Fin m → Bool,
            Real.exp (c * (∑ i : Fin m, signReal (s i) * (w i * Dpos i r)) ^ 2)) =
        ∑ τ : Fin p → Fin m → Bool,
            Real.exp (c * ∑ r : Fin p, (∑ i : Fin m, signReal (τ r i) * (w i * Dpos i r)) ^ 2) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [Finset.prod_div_distrib, hprod_eq]
    congr 1
    simp [Finset.prod_const, pow_mul]
  -- Upper tail: `λ = δ / (4 vmax2)`
  have hup : ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ) / (2 : ℝ) ^ (m * p) ≤
      Real.exp (-δ ^ 2 / (8 * vmax2)) := by
    let lam : ℝ := δ / (4 * vmax2)
    have hlam : 0 < lam := by positivity
    have hmarkov : Real.exp (lam * (1 + δ)) *
        ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
          δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ) ≤
        ∑ σ : Fin m → Fin p → Bool,
          Real.exp (lam * ∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) := by
      calc Real.exp (lam * (1 + δ)) *
              ((Finset.univ.filter fun σ =>
                δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ)
          = ∑ _σ ∈ Finset.univ.filter (fun σ =>
              δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w), Real.exp (lam * (1 + δ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ =>
              δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w),
              Real.exp (lam * ∑ r : Fin p,
                (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) := by
              refine Finset.sum_le_sum fun σ hσ => ?_
              have hmem := (Finset.mem_filter.mp hσ).2
              rw [hquad_sub σ] at hmem
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam.le)
        _ ≤ ∑ σ : Fin m → Fin p → Bool,
              Real.exp (lam * ∑ r : Fin p,
                (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Real.exp_nonneg _
    have hmgf_r : ∀ r : Fin p,
        (∑ s : Fin m → Bool,
            Real.exp (lam * (∑ i : Fin m, signReal (s i) * (w i * Dpos i r)) ^ 2)) / (2 : ℝ) ^ m ≤
          Real.exp (lam * (∑ i : Fin m, (w i * Dpos i r) ^ 2) +
            2 * lam ^ 2 * (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2) := by
      intro r
      set vr2 : ℝ := ∑ i : Fin m, (w i * Dpos i r) ^ 2
      have hvr2_nn : 0 ≤ vr2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2lv : 2 * lam * vr2 ≤ 1 / 2 := by
        have h1 : 2 * lam * vr2 ≤ 2 * lam * vmax2 := mul_le_mul_of_nonneg_left (hv_le r) (by positivity)
        have h2 : 2 * lam * vmax2 = δ / 2 := by dsimp only [lam]; field_simp [ne_of_gt hvmax]; ring
        linarith
      have hmgf := rademacher_sq_mgf (fun i => w i * Dpos i r) hlam.le (by linarith)
      refine hmgf.trans ?_
      have h12pos : 0 < 1 - 2 * lam * vr2 := by linarith
      have hlog : -(1 / 2 : ℝ) * Real.log (1 - 2 * lam * vr2) ≤
          lam * vr2 + 2 * lam ^ 2 * vr2 ^ 2 := by
        have hx_nn : 0 ≤ 2 * lam * vr2 := by positivity
        have hnl := neg_half_log_one_sub_le (x := 2 * lam * vr2) (by linarith) (by linarith)
        rw [abs_of_nonneg hx_nn] at hnl
        have hden : (1 / 2 : ℝ) ≤ 1 - 2 * lam * vr2 := by linarith
        have hfrac : (2 * lam * vr2) ^ 2 / (4 * (1 - 2 * lam * vr2)) ≤ 2 * lam ^ 2 * vr2 ^ 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (lam * vr2)]
        linarith [show 2 * lam * vr2 / 2 = lam * vr2 by ring]
      have hsqrt_eq : (Real.sqrt (1 - 2 * lam * vr2))⁻¹ =
          Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * lam * vr2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h12pos.le, Real.rpow_def_of_pos h12pos]
        congr 1; ring
      rw [hsqrt_eq]
      exact Real.exp_le_exp.mpr hlog
    have hprod_bd :
        (∑ σ : Fin m → Fin p → Bool,
          Real.exp (lam * ∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2)) /
          (2 : ℝ) ^ (m * p) ≤
        Real.exp (lam + 2 * lam ^ 2 * vmax2) := by
      rw [hfactor lam]
      calc ∏ r : Fin p,
              ((∑ s : Fin m → Bool,
                Real.exp (lam * (∑ i : Fin m, signReal (s i) * (w i * Dpos i r)) ^ 2)) / (2 : ℝ) ^ m)
          ≤ ∏ r : Fin p, Real.exp (lam * (∑ i : Fin m, (w i * Dpos i r) ^ 2) +
              2 * lam ^ 2 * (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2) :=
              prod_le_prod_of_nonneg (fun r _ => div_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity))
                (fun r _ => hmgf_r r)
        _ = Real.exp (∑ r : Fin p, (lam * (∑ i : Fin m, (w i * Dpos i r) ^ 2) +
              2 * lam ^ 2 * (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2)) := by rw [Real.exp_sum]
        _ ≤ Real.exp (lam + 2 * lam ^ 2 * vmax2) := by
              apply Real.exp_le_exp.mpr
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv_sum, mul_one]
              nlinarith
    have hdiv := div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m * p))
    rw [mul_div_assoc] at hdiv
    have hcomb : Real.exp (lam * (1 + δ)) * (((Finset.univ.filter fun σ =>
        δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ) / (2 : ℝ) ^ (m * p)) ≤
        Real.exp (lam + 2 * lam ^ 2 * vmax2) := hdiv.trans hprod_bd
    have hle := (le_div_iff₀' (Real.exp_pos (lam * (1 + δ)))).mpr hcomb
    refine hle.trans ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    dsimp only [lam]
    have hvne : vmax2 ≠ 0 := ne_of_gt hvmax
    have heq : δ / (4 * vmax2) + 2 * (δ / (4 * vmax2)) ^ 2 * vmax2 - δ / (4 * vmax2) * (1 + δ) =
        -δ ^ 2 / (8 * vmax2) := by field_simp [hvne]; ring
    linarith
  -- Lower tail: `λ = δ / (3 vmax2)`
  have hlo : ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ).card : ℝ) / (2 : ℝ) ^ (m * p) ≤
      Real.exp (-δ ^ 2 / (8 * vmax2)) := by
    let lam : ℝ := δ / (3 * vmax2)
    have hlam : 0 < lam := by positivity
    have hmarkov : Real.exp (-lam * (1 - δ)) *
        ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
          w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ).card : ℝ) ≤
        ∑ σ : Fin m → Fin p → Bool,
          Real.exp (-lam * ∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) := by
      calc Real.exp (-lam * (1 - δ)) *
              ((Finset.univ.filter fun σ =>
                w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ).card : ℝ)
          = ∑ _σ ∈ Finset.univ.filter (fun σ =>
              w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ),
              Real.exp (-lam * (1 - δ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ =>
              w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ),
              Real.exp (-lam * ∑ r : Fin p,
                (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) := by
              refine Finset.sum_le_sum fun σ hσ => ?_
              have hmem := (Finset.mem_filter.mp hσ).2
              rw [hquad_sub σ] at hmem
              exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ σ : Fin m → Fin p → Bool,
              Real.exp (-lam * ∑ r : Fin p,
                (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Real.exp_nonneg _
    have hprod_bd :
        (∑ σ : Fin m → Fin p → Bool,
          Real.exp (-lam * ∑ r : Fin p, (∑ i : Fin m, signReal (σ i r) * (w i * Dpos i r)) ^ 2)) /
          (2 : ℝ) ^ (m * p) ≤
        Real.exp (-lam + (3 / 2 : ℝ) * lam ^ 2 * vmax2) := by
      rw [hfactor (-lam)]
      calc ∏ r : Fin p,
              ((∑ s : Fin m → Bool,
                Real.exp (-lam * (∑ i : Fin m, signReal (s i) * (w i * Dpos i r)) ^ 2)) / (2 : ℝ) ^ m)
          ≤ ∏ r : Fin p, Real.exp (-lam * (∑ i : Fin m, (w i * Dpos i r) ^ 2) +
              (3 / 2 : ℝ) * lam ^ 2 * (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2) :=
              prod_le_prod_of_nonneg (fun r _ => div_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity))
                (fun r _ => rademacher_neg_sq_mgf (fun i => w i * Dpos i r) hlam.le)
        _ = Real.exp (∑ r : Fin p, (-lam * (∑ i : Fin m, (w i * Dpos i r) ^ 2) +
              (3 / 2 : ℝ) * lam ^ 2 * (∑ i : Fin m, (w i * Dpos i r) ^ 2) ^ 2)) := by
              rw [Real.exp_sum]
        _ ≤ Real.exp (-lam + (3 / 2 : ℝ) * lam ^ 2 * vmax2) := by
              apply Real.exp_le_exp.mpr
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv_sum, mul_one]
              nlinarith
    have hdiv := div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m * p))
    rw [mul_div_assoc] at hdiv
    have hle := (le_div_iff₀' (Real.exp_pos (-lam * (1 - δ)))).mpr (hdiv.trans hprod_bd)
    refine hle.trans ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    dsimp only [lam]
    have hvne : vmax2 ≠ 0 := ne_of_gt hvmax
    have heq : -(δ / (3 * vmax2)) + 3 / 2 * (δ / (3 * vmax2)) ^ 2 * vmax2 -
        -(δ / (3 * vmax2)) * (1 - δ) = -δ ^ 2 / (6 * vmax2) := by field_simp [hvne]; ring
    rw [heq]
    have : δ ^ 2 / (8 * vmax2) ≤ δ ^ 2 / (6 * vmax2) :=
      div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
    rw [neg_div, neg_div]; linarith
  -- Combine upper and lower tails
  have hsub : (Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        δ ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w|) ⊆
      (Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w) ∪
      (Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hσ ⊢
    rcases le_abs.mp hσ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hcard : ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
      δ ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w|).card : ℝ) ≤
      ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ) +
      ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc _ ≤ (((Finset.univ.filter fun σ =>
          δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ) +
        ((Finset.univ.filter fun σ =>
          w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ).card : ℝ)) / (2 : ℝ) ^ (m * p) :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = ((Finset.univ.filter fun σ =>
          δ ≤ w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w).card : ℝ) / (2 : ℝ) ^ (m * p) +
        ((Finset.univ.filter fun σ =>
          w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w ≤ -δ).card : ℝ) / (2 : ℝ) ^ (m * p) :=
        add_div _ _ _
    _ ≤ Real.exp (-δ ^ 2 / (8 * vmax2)) + Real.exp (-δ ^ 2 / (8 * vmax2)) := add_le_add hup hlo
    _ = 2 * Real.exp (-δ ^ 2 / (8 * vmax2)) := by ring

/-- Operator-norm concentration over finite signs `σ : Fin m → Fin p → Bool` via a `1/4`-net. -/
private lemma rademacher_gram_opNorm_tail {p m : ℕ} (hp : 4 ≤ p)
    (hm_le : (m : ℝ) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ)))
    (Dpos : Fin m → Fin p → ℝ) (hunit : ∀ i : Fin m, Dpos i ∈ unitSphere p)
    (hcoord : ∀ i : Fin m, ∀ r : Fin p, (p : ℝ) * Dpos i r ^ 2 ≤ 10 * Real.log (p : ℝ)) :
    ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        (1 / 4 : ℝ) < opNorm (gramMat (signFlipRows σ Dpos) - 1)).card : ℝ) / (2 : ℝ) ^ (m * p) ≤
      2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : (Finset.univ.filter fun σ : Fin 0 → Fin p → Bool =>
        (1 / 4 : ℝ) < opNorm (gramMat (signFlipRows σ Dpos) - 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _
      push Not
      have h0 : opNorm (gramMat (signFlipRows σ Dpos) - 1) = 0 := by
        unfold opNorm
        have hset : {r : ℝ | ∃ v ∈ unitSphere 0,
            r = euclidNorm ((gramMat (signFlipRows σ Dpos) - 1).mulVec v)} = ∅ := by
          ext r; simp [unitSphere, euclidNorm, euclidNormSq]
        rw [hset, Real.sSup_empty]
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  obtain ⟨𝒩, h𝒩_sph, h𝒩_card, h𝒩_cov⟩ := exists_quarter_net hm_pos
  have hsub : (Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        (1 / 4 : ℝ) < opNorm (gramMat (signFlipRows σ Dpos) - 1)) ⊆
      𝒩.biUnion fun w => Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        (1 / 8 : ℝ) ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w| := by
    intro σ hσ
    have hgt := (Finset.mem_filter.mp hσ).2
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_le] at hnot
    have hE_herm : (gramMat (signFlipRows σ Dpos) - 1).IsHermitian := by
      have hg : (gramMat (signFlipRows σ Dpos)).IsHermitian := by
        unfold gramMat
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      exact hg.sub Matrix.isHermitian_one
    have hle := opNorm_le_two_mul_net hm_pos hE_herm h𝒩_sph h𝒩_cov (t := 1 / 8)
      fun w hw => (hnot w hw).le
    linarith
  let vmax2 : ℝ := 10 * Real.log (p : ℝ) / (p : ℝ)
  have hvmax : 0 < vmax2 := by positivity
  have hcoord' : ∀ i : Fin m, ∀ r : Fin p, Dpos i r ^ 2 ≤ vmax2 := fun i r => by
    dsimp only [vmax2]
    rw [le_div_iff₀ hp_pos, mul_comm]
    exact hcoord i r
  have hcard_le : ((Finset.univ.filter fun σ : Fin m → Fin p → Bool =>
        (1 / 4 : ℝ) < opNorm (gramMat (signFlipRows σ Dpos) - 1)).card : ℝ) / (2 : ℝ) ^ (m * p) ≤
      (𝒩.card : ℝ) * (2 * Real.exp (-(1 / 8 : ℝ) ^ 2 / (8 * vmax2))) := by
    have h1 : ((Finset.univ.filter fun σ =>
          (1 / 4 : ℝ) < opNorm (gramMat (signFlipRows σ Dpos) - 1)).card : ℝ) ≤
        ∑ w ∈ 𝒩, ((Finset.univ.filter fun σ =>
          (1 / 8 : ℝ) ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc _ ≤ (∑ w ∈ 𝒩, ((Finset.univ.filter fun σ =>
            (1 / 8 : ℝ) ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w|).card : ℝ)) /
            (2 : ℝ) ^ (m * p) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = ∑ w ∈ 𝒩, (((Finset.univ.filter fun σ =>
            (1 / 8 : ℝ) ≤ |w ⬝ᵥ (gramMat (signFlipRows σ Dpos) - 1).mulVec w|).card : ℝ) /
            (2 : ℝ) ^ (m * p)) := Finset.sum_div _ _ _
      _ ≤ ∑ _w ∈ 𝒩, (2 * Real.exp (-(1 / 8 : ℝ) ^ 2 / (8 * vmax2))) :=
          Finset.sum_le_sum fun w hw =>
            rademacher_gram_dir_tail Dpos hunit hvmax hcoord' (h𝒩_sph w hw) (by norm_num) (by norm_num)
      _ = (𝒩.card : ℝ) * (2 * Real.exp (-(1 / 8 : ℝ) ^ 2 / (8 * vmax2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine hcard_le.trans ?_
  have hN_le : (𝒩.card : ℝ) ≤ Real.exp (2.2 * (m : ℝ)) :=
    (by exact_mod_cast h𝒩_card : (𝒩.card : ℝ) ≤ (9 : ℝ) ^ m).trans (nine_pow_le_exp_two_point_two m)
  have hexp_eq : -(1 / 8 : ℝ) ^ 2 / (8 * vmax2) = -(p : ℝ) / (5120 * Real.log (p : ℝ)) := by
    dsimp only [vmax2]
    field_simp [ne_of_gt hp_pos, ne_of_gt hlog_pos]; ring
  calc (𝒩.card : ℝ) * (2 * Real.exp (-(1 / 8 : ℝ) ^ 2 / (8 * vmax2)))
      ≤ Real.exp (2.2 * (m : ℝ)) * (2 * Real.exp (-(p : ℝ) / (5120 * Real.log (p : ℝ)))) := by
          rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hN_le (by positivity)
    _ = 2 * Real.exp (2.2 * (m : ℝ) - (p : ℝ) / (5120 * Real.log (p : ℝ))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have h22 : 2.2 * (m : ℝ) ≤ 2.2 * ((p : ℝ) / (20000 * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hm_le (by norm_num)
          have hpos : 0 < (p : ℝ) / Real.log (p : ℝ) := by positivity
          have hnum : (2.2 / 20000 - 1 / 5120 : ℝ) ≤ -(1 / 12000 : ℝ) := by norm_num
          have hl : 2.2 * ((p : ℝ) / (20000 * Real.log (p : ℝ))) -
              (p : ℝ) / (5120 * Real.log (p : ℝ)) =
              (2.2 / 20000 - 1 / 5120 : ℝ) * ((p : ℝ) / Real.log (p : ℝ)) := by ring
          have hr : -(p : ℝ) / (12000 * Real.log (p : ℝ)) =
              -(1 / 12000 : ℝ) * ((p : ℝ) / Real.log (p : ℝ)) := by ring
          nlinarith

/-! ## 3. Lemma 3.2 on `atomsMeasure` -/

/-- Sign-flip map on all `k` atoms preserves `atomsMeasure p k`. -/
private lemma atomsMeasure_measurePreserving_signFlip {p k : ℕ} (hp : 0 < p)
    (σ : Fin k → Fin p → Bool) :
    MeasurePreserving (signFlipRows σ) (atomsMeasure p k) (atomsMeasure p k) := by
  have hcoord : ∀ i : Fin k, MeasurePreserving
      (fun d : Fin p → ℝ => fun r => signReal (σ i r) * d r) (sphereMeasure p) (sphereMeasure p) := by
    intro i
    let O : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun r => signReal (σ i r))
    have hO : Oᵀ * O = 1 := by
      ext r s
      simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs
        rw [Finset.sum_eq_single r (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ r) h)]
        simp only [↓reduceIte]; simpa [sq] using signReal_sq (σ i r)
      · rw [if_neg hrs]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases har : a = r
        · subst har; simp [hrs]
        · simp [har]
    have heq : (fun d : Fin p → ℝ => O.mulVec d) = fun d r => signReal (σ i r) * d r := by
      funext d r; simp [O, Matrix.mulVec_diagonal]
    rw [← heq]
    exact sphereMeasure_measurePreserving_orth hp hO
  have hmeas : Measurable (signFlipRows σ) :=
    measurable_pi_iff.mpr fun i => (hcoord i).measurable.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  unfold atomsMeasure
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : signFlipRows σ ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i => (fun d : Fin p → ℝ => fun r => signReal (σ i r) * d r) ⁻¹' (s i) := by
    ext D; rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (hcoord i).measurable (hs i), (hcoord i).map_eq]

/-- Diagonal quadratic forms are invariant under coordinate sign flips. -/
private lemma atomScore_diagonal_signFlip {p k : ℕ} (σ : Fin k → Fin p → Bool)
    (D : Fin k → Fin p → ℝ) (μ : Fin p → ℝ) (i : Fin k) :
    atomScore (signFlipRows σ D) (Matrix.diagonal μ) i = atomScore D (Matrix.diagonal μ) i := by
  simp only [atomScore, signFlipRows, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc signReal (σ i r) * D i r * (μ r * (signReal (σ i r) * D i r))
      = signReal (σ i r) ^ 2 * (D i r * (μ r * D i r)) := by ring
    _ = D i r * (μ r * D i r) := by rw [signReal_sq, one_mul]

/-- Restriction of a full sign array `σ : Fin k → Fin p → Bool` to `S` has uniform fibers of size
    `2 ^ ((k - S.card) * p)`. -/
private lemma signFlip_card_restrict_avg {p k : ℕ} (S : Finset (Fin k))
    (f : (Fin S.card → Fin p → Bool) → ℝ) :
    (∑ σ : Fin k → Fin p → Bool, f (fun a => σ (S.orderEmbOfFin rfl a))) / (2 : ℝ) ^ (k * p) =
      (∑ τ : Fin S.card → Fin p → Bool, f τ) / (2 : ℝ) ^ (S.card * p) := by
  let e : (Fin k → Fin p → Bool) ≃
      (Fin S.card → Fin p → Bool) × (Fin Sᶜ.card → Fin p → Bool) :=
    { toFun := fun σ => (fun a => σ (S.orderEmbOfFin rfl a), fun b => σ (Sᶜ.orderEmbOfFin rfl b))
      invFun := fun p' i =>
        if hi : i ∈ S then p'.1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
        else p'.2 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩)
      left_inv := fun σ => funext fun i => by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
          have hval : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
          rw [hval]
        · simp only [hi, ↓reduceDIte]
          have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          have hval : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩) = i :=
            congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, hic⟩)
          rw [hval]
      right_inv := fun ⟨τ₁, τ₂⟩ => Prod.ext
        (funext fun a => by
          have hmem := Finset.orderEmbOfFin_mem S rfl a
          simp only [hmem, ↓reduceDIte]
          have hidx : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl a, hmem⟩ = a := by
            apply (S.orderIsoOfFin rfl).injective
            rw [(S.orderIsoOfFin rfl).apply_symm_apply]; exact Subtype.ext rfl
          rw [hidx])
        (funext fun b => by
          have hmem : Sᶜ.orderEmbOfFin rfl b ∉ S :=
            Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl b)
          simp only [hmem, ↓reduceDIte]
          have hidx : (Sᶜ.orderIsoOfFin rfl).symm ⟨Sᶜ.orderEmbOfFin rfl b,
              Finset.mem_compl.mpr hmem⟩ = b := by
            apply (Sᶜ.orderIsoOfFin rfl).injective
            rw [(Sᶜ.orderIsoOfFin rfl).apply_symm_apply]; exact Subtype.ext rfl
          rw [hidx]) }
  have hsum : ∑ σ : Fin k → Fin p → Bool, f (fun a => σ (S.orderEmbOfFin rfl a)) =
      (2 : ℝ) ^ (Sᶜ.card * p) * ∑ τ : Fin S.card → Fin p → Bool, f τ := by
    rw [← Equiv.sum_comp e.symm]
    have hfun : ∀ p' : (Fin S.card → Fin p → Bool) × (Fin Sᶜ.card → Fin p → Bool),
        f (fun a => e.symm p' (S.orderEmbOfFin rfl a)) = f p'.1 := fun p' => by
      have h1 : (fun a => e.symm p' (S.orderEmbOfFin rfl a)) = (e (e.symm p')).1 := rfl
      rw [h1, e.apply_symm_apply]
    simp_rw [hfun, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
  have hcard : S.card + Sᶜ.card = k := by
    simpa [Fintype.card_fin] using Finset.card_add_card_compl S
  rw [hsum, show k * p = S.card * p + Sᶜ.card * p by rw [← add_mul, hcard], pow_add]
  have h2a : (2 : ℝ) ^ (S.card * p) ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (Sᶜ.card * p) ≠ 0 := by positivity
  field_simp [h2a, h2b]

/-- **Lemma 3.2 (diagonal case):** For a diagonal symmetric matrix `diag(μ)`, `p ≥ 4`, `1 ≤ k ≤ p²`,
    threshold `τ`, and `M ≤ p / (20000 log p)`, the event that the thresholded top set
    `S = {i : τ ≤ d_iᵀ diag(μ) d_i}` has `|S| ≤ M` and `‖D_+ D_+ᵀ - I_m‖_op > 1/4` has probability
    at most `√5 / p + 2 exp(-p / (12000 log p))`. -/
private lemma topGram_concentration_diag {p k : ℕ} (hp : 4 ≤ p) (hkp : k ≤ p ^ 2)
    (μ : Fin p → ℝ) (τ : ℝ)
    {M : ℕ} (hM_le : (M : ℝ) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ))) :
    atomsMeasure p k {D : Fin k → Fin p → ℝ |
      let S := Finset.univ.filter fun i : Fin k => τ ≤ atomScore D (Matrix.diagonal μ) i
      S.card ≤ M ∧
        (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)} ≤
      ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  let GoodCoord : Set (Fin k → Fin p → ℝ) :=
    {D | (∀ i : Fin k, D i ∈ unitSphere p) ∧
      ∀ i : Fin k, ∀ r : Fin p, (p : ℝ) * D i r ^ 2 ≤ 10 * Real.log (p : ℝ)}
  let E : Set (Fin k → Fin p → ℝ) :=
    {D | let S := Finset.univ.filter fun i : Fin k => τ ≤ atomScore D (Matrix.diagonal μ) i
      S.card ≤ M ∧
        (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)}
  let Egood : Set (Fin k → Fin p → ℝ) := E ∩ GoodCoord
  have hGoodCoord_meas : MeasurableSet GoodCoord := by
    have h1 : MeasurableSet {D : Fin k → Fin p → ℝ | ∀ i : Fin k, D i ∈ unitSphere p} := by
      rw [show {D : Fin k → Fin p → ℝ | ∀ i : Fin k, D i ∈ unitSphere p} =
          ⋂ i : Fin k, (fun D : Fin k → Fin p → ℝ => euclidNorm (D i)) ⁻¹' {1} by
        ext D; simp [unitSphere]]
      exact MeasurableSet.iInter fun i =>
        ((euclidNorm_continuous p).measurable.comp (measurable_pi_apply i)) (measurableSet_singleton 1)
    have h2 : MeasurableSet {D : Fin k → Fin p → ℝ |
        ∀ i : Fin k, ∀ r : Fin p, (p : ℝ) * D i r ^ 2 ≤ 10 * Real.log (p : ℝ)} := by
      rw [show {D : Fin k → Fin p → ℝ |
          ∀ i : Fin k, ∀ r : Fin p, (p : ℝ) * D i r ^ 2 ≤ 10 * Real.log (p : ℝ)} =
          ⋂ i : Fin k, ⋂ r : Fin p,
            {D : Fin k → Fin p → ℝ | (p : ℝ) * D i r ^ 2 ≤ 10 * Real.log (p : ℝ)} by
        ext D; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun r =>
        measurableSet_le (measurable_const.mul (((measurable_pi_apply r).comp
          (measurable_pi_apply i)).pow_const 2)) measurable_const
    exact h1.inter h2
  -- Show `E` is measurable by decomposing over all `S : Finset (Fin k)`
  have hE_meas : MeasurableSet E := by
    have hrew : E = ⋃ S : Finset (Fin k),
        ({D : Fin k → Fin p → ℝ | (∀ i, i ∈ S ↔ τ ≤ atomScore D (Matrix.diagonal μ) i)} ∩
          {D | S.card ≤ M ∧
            (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)}) := by
      ext D
      simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨Finset.univ.filter (fun i => τ ≤ atomScore D (Matrix.diagonal μ) i), ?_, h⟩
        intro i; simp
      · rintro ⟨S, hiff, h⟩
        have hS : Finset.univ.filter (fun i => τ ≤ atomScore D (Matrix.diagonal μ) i) = S := by
          ext i; simp [hiff i]
        revert h
        generalize Finset.univ.filter (fun i => τ ≤ atomScore D (Matrix.diagonal μ) i) = S' at hS ⊢
        subst hS; exact id
    rw [hrew]
    refine MeasurableSet.iUnion fun S => MeasurableSet.inter ?_ ?_
    · have hset : {D : Fin k → Fin p → ℝ | ∀ i, i ∈ S ↔ τ ≤ atomScore D (Matrix.diagonal μ) i} =
          ⋂ i : Fin k, if i ∈ S then {D | τ ≤ atomScore D (Matrix.diagonal μ) i}
            else {D | atomScore D (Matrix.diagonal μ) i < τ} := by
        ext D; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall_congr' fun i => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      rw [hset]
      refine MeasurableSet.iInter fun i => ?_
      have hsc : Measurable (fun D : Fin k → Fin p → ℝ => atomScore D (Matrix.diagonal μ) i) := by
        have hcont : Continuous (fun d : Fin p → ℝ => d ⬝ᵥ (Matrix.diagonal μ).mulVec d) :=
          Continuous.dotProduct continuous_id (continuous_const.matrix_mulVec continuous_id)
        exact hcont.measurable.comp (measurable_pi_apply i)
      split_ifs
      · exact measurableSet_le measurable_const hsc
      · exact measurableSet_lt hsc measurable_const
    · by_cases hSM : S.card ≤ M
      · simp only [hSM, true_and]
        have hmat_cont : Continuous (fun D : Fin k → Fin p → ℝ =>
            gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1) := by
          have hrows : Continuous (fun D : Fin k → Fin p → ℝ =>
              rowsMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a))) :=
            continuous_pi fun a => continuous_pi fun r =>
              (continuous_apply r).comp (continuous_apply (S.orderEmbOfFin rfl a))
          exact (hrows.matrix_mul hrows.matrix_transpose).sub continuous_const
        exact measurableSet_lt measurable_const ((opNorm_continuous S.card).comp hmat_cont).measurable
      · simp [hSM]
  have hEgood_meas : MeasurableSet Egood := hE_meas.inter hGoodCoord_meas
  -- Part A: bound `GoodCoordᶜ` by `√5 / p`
  have hBadCoord : atomsMeasure p k GoodCoordᶜ ≤ ENNReal.ofReal (Real.sqrt 5 / (p : ℝ)) := by
    have hsub : GoodCoordᶜ ⊆
        {D : Fin k → Fin p → ℝ | ¬ ∀ i : Fin k, D i ∈ unitSphere p} ∪
        ⋃ i : Fin k, ⋃ r : Fin p,
          {D : Fin k → Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * D i r ^ 2} := by
      intro D hD
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le,
        not_not] at hnot
      exact hD ⟨hnot.1, fun i r => (hnot.2 i r).le⟩
    have hnull : atomsMeasure p k {D : Fin k → Fin p → ℝ | ¬ ∀ i : Fin k, D i ∈ unitSphere p} = 0 :=
      ae_iff.mp (atomsMeasure_ae_mem_unitSphere hp0)
    have hcoord_ir : ∀ (i : Fin k) (r : Fin p),
        atomsMeasure p k {D : Fin k → Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * D i r ^ 2} ≤
          ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) := by
      intro i r
      have hev := measurePreserving_eval (fun _ : Fin k => sphereMeasure p) i
      have hpre : {D : Fin k → Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * D i r ^ 2} =
          Function.eval i ⁻¹'
            {d : Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (Pi.single r (1 : ℝ) ⬝ᵥ d) ^ 2} := by
        ext D; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, single_dotProduct, one_mul]
      rw [hpre]
      unfold atomsMeasure
      have hset_meas : MeasurableSet
          {d : Fin p → ℝ | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * (Pi.single r (1 : ℝ) ⬝ᵥ d) ^ 2} :=
        measurableSet_le measurable_const
          (measurable_const.mul (((Continuous.dotProduct continuous_const continuous_id).pow 2).measurable))
      rw [hev.measure_preimage hset_meas.nullMeasurableSet]
      refine (spherical_coord_sq_tail hp0 (piSingle_one_mem_unitSphere r) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hexp : Real.exp (-2 * (10 * Real.log (p : ℝ)) / 5) = ((p : ℝ) ^ 4)⁻¹ := by
        rw [show -2 * (10 * Real.log (p : ℝ)) / 5 = -(4 * Real.log (p : ℝ)) by ring,
          Real.exp_neg, show (4 : ℝ) * Real.log (p : ℝ) = ((4 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hpR]
      rw [hexp, div_eq_mul_inv]
    calc atomsMeasure p k GoodCoordᶜ
        ≤ atomsMeasure p k {D | ¬ ∀ i, D i ∈ unitSphere p} +
            atomsMeasure p k (⋃ i : Fin k, ⋃ r : Fin p,
              {D | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * D i r ^ 2}) :=
            (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 0 + ∑ i : Fin k, ∑ r : Fin p,
            atomsMeasure p k {D | 10 * Real.log (p : ℝ) ≤ (p : ℝ) * D i r ^ 2} := by
            rw [hnull]
            refine add_le_add_right ?_ 0
            exact (measure_iUnion_fintype_le _ _).trans
              (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : Fin k, ∑ _r : Fin p, ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) ^ 4) := by
            rw [zero_add]
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => hcoord_ir i r
      _ = ENNReal.ofReal ((k : ℝ) * (p : ℝ) * (Real.sqrt 5 / (p : ℝ) ^ 4)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.sqrt 5 / (p : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hkpR : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hkp
            have h1 : (k : ℝ) * (p : ℝ) * (Real.sqrt 5 / (p : ℝ) ^ 4) ≤
                (p : ℝ) ^ 2 * (p : ℝ) * (Real.sqrt 5 / (p : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkpR hpR.le) (by positivity)
            have h2 : (p : ℝ) ^ 2 * (p : ℝ) * (Real.sqrt 5 / (p : ℝ) ^ 4) =
                Real.sqrt 5 / (p : ℝ) := by field_simp [ne_of_gt hpR]
            linarith
  -- Part B: bound `Egood` by `2 exp(-p / (12000 log p))` via finite sign-flip averaging
  have hEgood_le : atomsMeasure p k Egood ≤
      ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) := by
    have hinv : ∀ σ : Fin k → Fin p → Bool,
        atomsMeasure p k Egood = ∫⁻ D, Egood.indicator 1 (signFlipRows σ D) ∂(atomsMeasure p k) := by
      intro σ
      have hmp := atomsMeasure_measurePreserving_signFlip (k := k) hp0 σ
      have h1 := hmp.measure_preimage hEgood_meas.nullMeasurableSet
      rw [← h1]
      have hpre : signFlipRows σ ⁻¹' Egood = (fun D => Egood.indicator 1 (signFlipRows σ D)) ⁻¹' {1} := by
        ext D; simp [Set.indicator]
      rw [← lintegral_indicator_one (hmp.measurable hEgood_meas)]
      refine lintegral_congr fun D => ?_
      by_cases hD : signFlipRows σ D ∈ Egood <;> simp [Set.indicator, hD]
    have havg_eq : atomsMeasure p k Egood =
        ∫⁻ D, (ENNReal.ofReal (((2 : ℝ) ^ (k * p))⁻¹) *
            ∑ σ : Fin k → Fin p → Bool, Egood.indicator 1 (signFlipRows σ D))
          ∂(atomsMeasure p k) := by
      have hsum_eq : ∑ _σ : Fin k → Fin p → Bool, atomsMeasure p k Egood =
          ∫⁻ D, (∑ σ : Fin k → Fin p → Bool, Egood.indicator 1 (signFlipRows σ D))
            ∂(atomsMeasure p k) := by
        have hlin := lintegral_finset_sum (μ := atomsMeasure p k) (s := Finset.univ)
          (f := fun (σ : Fin k → Fin p → Bool) (D : Fin k → Fin p → ℝ) =>
            Egood.indicator (1 : (Fin k → Fin p → ℝ) → ENNReal) (signFlipRows σ D))
          (fun σ _ => (measurable_const.indicator hEgood_meas).comp
            (atomsMeasure_measurePreserving_signFlip (k := k) hp0 σ).measurable)
        rw [hlin]
        exact Finset.sum_congr rfl fun σ _ => hinv σ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
        show (2 ^ p) ^ k = 2 ^ (k * p) by rw [← pow_mul, mul_comm]] at hsum_eq
      have hlin_c := lintegral_const_mul (μ := atomsMeasure p k)
        (ENNReal.ofReal (((2 : ℝ) ^ (k * p))⁻¹))
        (f := fun D : Fin k → Fin p → ℝ =>
          ∑ σ : Fin k → Fin p → Bool, Egood.indicator (1 : (Fin k → Fin p → ℝ) → ENNReal) (signFlipRows σ D))
        (Finset.measurable_sum _ fun σ _ =>
          (measurable_const.indicator hEgood_meas).comp
            (atomsMeasure_measurePreserving_signFlip (k := k) hp0 σ).measurable)
      rw [hlin_c, ← hsum_eq, ← mul_assoc]
      have hmul1 : ENNReal.ofReal (((2 : ℝ) ^ (k * p))⁻¹) * ((2 ^ (k * p) : ℕ) : ENNReal) = 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
      rw [hmul1, one_mul]
    rw [havg_eq]
    have hpt_le : ∀ D : Fin k → Fin p → ℝ,
        ENNReal.ofReal (((2 : ℝ) ^ (k * p))⁻¹) *
            ∑ σ : Fin k → Fin p → Bool, Egood.indicator 1 (signFlipRows σ D) ≤
          ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) := by
      intro D
      let S := Finset.univ.filter fun i : Fin k => τ ≤ atomScore D (Matrix.diagonal μ) i
      by_cases hD_good : D ∈ GoodCoord ∧ S.card ≤ M
      · obtain ⟨⟨hunit, hcoord⟩, hSM⟩ := hD_good
        have hS_eq : ∀ σ : Fin k → Fin p → Bool,
            Finset.univ.filter (fun i : Fin k => τ ≤ atomScore (signFlipRows σ D) (Matrix.diagonal μ) i) = S := by
          intro σ; ext i; simp [S, atomScore_diagonal_signFlip]
        have hGood_inv : ∀ σ : Fin k → Fin p → Bool, signFlipRows σ D ∈ GoodCoord := by
          intro σ
          refine ⟨fun i => ?_, fun i r => ?_⟩
          · rw [mem_unitSphere_iff]
            have h1 := mem_unitSphere_iff.mp (hunit i)
            unfold euclidNormSq at h1 ⊢
            convert h1 using 1
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [signFlipRows, mul_pow, signReal_sq, one_mul]
          · simp only [signFlipRows, mul_pow, signReal_sq, one_mul]
            exact hcoord i r
        let Dpos : Fin S.card → Fin p → ℝ := fun a => D (S.orderEmbOfFin rfl a)
        have hind_eq : ∀ σ : Fin k → Fin p → Bool,
            Egood.indicator (1 : (Fin k → Fin p → ℝ) → ENNReal) (signFlipRows σ D) =
              ENNReal.ofReal (if (1 / 4 : ℝ) < opNorm
                (gramMat (signFlipRows (fun a => σ (S.orderEmbOfFin rfl a)) Dpos) - 1)
                then 1 else 0) := by
          intro σ
          have hmem_iff : signFlipRows σ D ∈ Egood ↔
              (1 / 4 : ℝ) < opNorm
                (gramMat (signFlipRows (fun a => σ (S.orderEmbOfFin rfl a)) Dpos) - 1) := by
            have hrows_eq : (fun a : Fin S.card => signFlipRows σ D (S.orderEmbOfFin rfl a)) =
                signFlipRows (fun a => σ (S.orderEmbOfFin rfl a)) Dpos := by
              funext a r; rfl
            simp only [Egood, E, Set.mem_inter_iff, Set.mem_ofPred_eq, hGood_inv σ, and_true]
            have hS' := hS_eq σ
            generalize Finset.univ.filter (fun i : Fin k => τ ≤ atomScore (signFlipRows σ D) (Matrix.diagonal μ) i) = S' at hS' ⊢
            subst hS'
            simp only [hSM, true_and, hrows_eq]
          by_cases h : signFlipRows σ D ∈ Egood
          · rw [Set.indicator_of_mem h, Pi.one_apply, if_pos (hmem_iff.mp h), ENNReal.ofReal_one]
          · rw [Set.indicator_of_notMem h, if_neg (mt hmem_iff.mpr h), ENNReal.ofReal_zero]
        simp_rw [hind_eq]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_eq_div, signFlip_card_restrict_avg S (fun τ' =>
          if (1 / 4 : ℝ) < opNorm (gramMat (signFlipRows τ' Dpos) - 1) then (1 : ℝ) else 0),
          Finset.sum_boole]
        exact rademacher_gram_opNorm_tail hp
          ((by exact_mod_cast hSM : (S.card : ℝ) ≤ (M : ℝ)).trans hM_le)
          Dpos (fun a => hunit _) (fun a r => hcoord _ r)
      · -- For `D ∉ GoodCoord ∨ M < S.card`, every sign flip also fails `Egood`
        have hzero : ∀ σ : Fin k → Fin p → Bool,
            Egood.indicator (1 : (Fin k → Fin p → ℝ) → ENNReal) (signFlipRows σ D) = 0 := by
          intro σ
          apply Set.indicator_of_notMem
          intro ⟨hE, hG⟩
          apply hD_good
          have hS_eq : Finset.univ.filter (fun i : Fin k =>
              τ ≤ atomScore (signFlipRows σ D) (Matrix.diagonal μ) i) = S := by
            ext i; simp [S, atomScore_diagonal_signFlip]
          have hG0 : D ∈ GoodCoord := by
            refine ⟨fun i => ?_, fun i r => ?_⟩
            · rw [mem_unitSphere_iff]
              have h1 := mem_unitSphere_iff.mp (hG.1 i)
              unfold euclidNormSq at h1 ⊢
              convert h1 using 1
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [signFlipRows, mul_pow, signReal_sq, one_mul]
            · have h1 := hG.2 i r
              simpa only [signFlipRows, mul_pow, signReal_sq, one_mul] using h1
          exact ⟨hG0, by simpa [E, hS_eq] using hE.1⟩
        simp_rw [hzero, Finset.sum_const_zero, mul_zero]
        exact zero_le'
    calc ∫⁻ D, _ ∂(atomsMeasure p k)
        ≤ ∫⁻ _D, ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ))))
            ∂(atomsMeasure p k) := lintegral_mono hpt_le
      _ = ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) := by
            rw [lintegral_const, measure_univ, mul_one]
  have hsub_E : E ⊆ Egood ∪ GoodCoordᶜ := fun D hD => by
    by_cases hG : D ∈ GoodCoord
    · exact Or.inl ⟨hD, hG⟩
    · exact Or.inr hG
  calc atomsMeasure p k E
      ≤ atomsMeasure p k (Egood ∪ GoodCoordᶜ) := measure_mono hsub_E
    _ ≤ atomsMeasure p k Egood + atomsMeasure p k GoodCoordᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) +
          ENNReal.ofReal (Real.sqrt 5 / (p : ℝ)) := add_le_add hEgood_le hBadCoord
    _ = ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) +
          2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]

/-- **Lemma 3.2 (general symmetric matrix `Ĝ`):**
    For `p ≥ 4`, `k ≤ p²`, symmetric `Ĝ`, threshold `τ`, and `M ≤ p / (20000 log p)`,
    the event that `I_+ = {i : τ ≤ d_iᵀ Ĝ d_i}` satisfies `|I_+| ≤ M` and
    `‖D_+ D_+ᵀ - I_m‖_op > 1/4` has probability at most
    `√5 / p + 2 exp(-p / (12000 log p))`. -/
theorem topGram_concentration {p k : ℕ} (hp : 4 ≤ p) (hkp : k ≤ p ^ 2)
    (Ghat : Matrix (Fin p) (Fin p) ℝ) (hGhat : Ghat.IsHermitian) (τ : ℝ)
    {M : ℕ} (hM_le : (M : ℝ) ≤ (p : ℝ) / (20000 * Real.log (p : ℝ))) :
    atomsMeasure p k {D : Fin k → Fin p → ℝ |
      let S := Finset.univ.filter fun i : Fin k => τ ≤ atomScore D Ghat i
      S.card ≤ M ∧
        (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)} ≤
      ENNReal.ofReal (Real.sqrt 5 / (p : ℝ) + 2 * Real.exp (-(p : ℝ) / (12000 * Real.log (p : ℝ)))) := by
  have hp0 : 0 < p := by omega
  obtain ⟨U, μ, hUTU, hUUT, hspec⟩ := isHermitian_spectral_decomp hGhat
  let rotD : (Fin k → Fin p → ℝ) → (Fin k → Fin p → ℝ) := fun D i => Uᵀ.mulVec (D i)
  have hU_orth : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hUUT
  have hmp : MeasurePreserving rotD (atomsMeasure p k) (atomsMeasure p k) :=
    atomsMeasure_measurePreserving_orth hp0 hU_orth
  have hscore_eq : ∀ (D : Fin k → Fin p → ℝ) (i : Fin k),
      atomScore (rotD D) (Matrix.diagonal μ) i = atomScore D Ghat i := by
    intro D i
    simp only [atomScore, rotD, hspec]
    calc Uᵀ.mulVec (D i) ⬝ᵥ (Matrix.diagonal μ).mulVec (Uᵀ.mulVec (D i))
        = (D i ᵥ* U) ⬝ᵥ (Matrix.diagonal μ * Uᵀ).mulVec (D i) := by
            rw [← Matrix.mulVec_mulVec (D i) (Matrix.diagonal μ) Uᵀ, Matrix.mulVec_transpose]
      _ = D i ⬝ᵥ (U * (Matrix.diagonal μ * Uᵀ)).mulVec (D i) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = D i ⬝ᵥ (U * Matrix.diagonal μ * Uᵀ).mulVec (D i) := by rw [Matrix.mul_assoc]
  have hgram_eq : ∀ (D : Fin k → Fin p → ℝ) (S : Finset (Fin k)),
      gramMat (fun a : Fin S.card => rotD D (S.orderEmbOfFin rfl a)) =
        gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) := by
    intro D S
    ext a b
    simp only [gramMat, Matrix.mul_apply, Matrix.transpose_apply, rowsMat, Matrix.of_apply, rotD]
    change (Uᵀ.mulVec (D (S.orderEmbOfFin rfl a))) ⬝ᵥ (Uᵀ.mulVec (D (S.orderEmbOfFin rfl b))) =
      D (S.orderEmbOfFin rfl a) ⬝ᵥ D (S.orderEmbOfFin rfl b)
    calc Uᵀ.mulVec (D (S.orderEmbOfFin rfl a)) ⬝ᵥ Uᵀ.mulVec (D (S.orderEmbOfFin rfl b))
        = (D (S.orderEmbOfFin rfl a) ᵥ* U) ⬝ᵥ Uᵀ.mulVec (D (S.orderEmbOfFin rfl b)) := by
            rw [Matrix.mulVec_transpose]
      _ = D (S.orderEmbOfFin rfl a) ⬝ᵥ (U * Uᵀ).mulVec (D (S.orderEmbOfFin rfl b)) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = D (S.orderEmbOfFin rfl a) ⬝ᵥ D (S.orderEmbOfFin rfl b) := by
            rw [hUUT, Matrix.one_mulVec]
  let Ediag : Set (Fin k → Fin p → ℝ) :=
    {D | let S := Finset.univ.filter fun i : Fin k => τ ≤ atomScore D (Matrix.diagonal μ) i
      S.card ≤ M ∧
        (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)}
  have hpre : {D : Fin k → Fin p → ℝ |
      let S := Finset.univ.filter fun i : Fin k => τ ≤ atomScore D Ghat i
      S.card ≤ M ∧
        (1 / 4 : ℝ) < opNorm (gramMat (fun a : Fin S.card => D (S.orderEmbOfFin rfl a)) - 1)} =
      rotD ⁻¹' Ediag := by
    ext D
    simp only [Set.mem_preimage, Ediag, Set.mem_ofPred_eq]
    have hS : Finset.univ.filter (fun i : Fin k => τ ≤ atomScore (rotD D) (Matrix.diagonal μ) i) =
        Finset.univ.filter (fun i : Fin k => τ ≤ atomScore D Ghat i) := by
      ext i; simp [hscore_eq]
    generalize hS_def : Finset.univ.filter (fun i : Fin k => τ ≤ atomScore D Ghat i) = S at hS ⊢
    generalize Finset.univ.filter (fun i : Fin k => τ ≤ atomScore (rotD D) (Matrix.diagonal μ) i) = S' at hS ⊢
    subst hS
    simp only [hgram_eq]
  rw [hpre]
  have hle : atomsMeasure p k (rotD ⁻¹' Ediag) ≤ atomsMeasure p k Ediag := by
    calc atomsMeasure p k (rotD ⁻¹' Ediag)
        ≤ (Measure.map rotD (atomsMeasure p k)) Ediag :=
            Measure.le_map_apply hmp.measurable.aemeasurable Ediag
      _ = atomsMeasure p k Ediag := by rw [hmp.map_eq]
  exact hle.trans (topGram_concentration_diag hp hkp μ τ hM_le)

end OverICARecoveryThreshold
