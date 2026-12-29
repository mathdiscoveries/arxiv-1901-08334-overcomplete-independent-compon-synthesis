/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import OverICARecoveryThreshold.GaussianMoments

/-!
# Corollaries and Part 1 Uniform-to-Infimum Reduction

Proves:
- `probU_le_one` and `probU_nonneg`: basic bounds `0 ≤ U_a(p, k) ≤ 1`.
- `recoveryRange_nonempty_eventually` proves eventual nonemptiness using `p + 1` as the witness.
- `part1_of_uniform_bound`: derives all three clauses of **C3** (`part1_unique_recovery`)
  from a uniform recovery lower bound `∀ ε > 0, ∃ p₀, ∀ p ≥ p₀, ∀ k ∈ recoveryRange law p,
  1 - ε ≤ probU law p k`.
- `corollary2_of_parts`: derives **C8** (`corollary2_threshold_orders`) from C3 and C6,
  proving the exact threshold ratio and `ε → 0⁺` limit unconditionally.
- `corollary3_of_parts`: derives **C9** (`corollary3_separation`) from C3 and C6,
  proving integer existence in `[C₁ p log p, c₂ p (log p)²]` and its range bounds
  unconditionally.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open Filter Topology MeasureTheory

/-! ## Basic bounds on `probU` and `lawProb` -/

lemma lawProb_nonneg (law : ObjectiveLaw) (p k : ℕ)
    (E : (Fin k → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ → Prop) :
    0 ≤ lawProb law p k E := by
  cases law <;> exact ENNReal.toReal_nonneg

lemma lawProb_le_one (law : ObjectiveLaw) (p k : ℕ)
    (E : (Fin k → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ → Prop) :
    lawProb law p k E ≤ 1 := by
  cases law
  · simp only [lawProb]
    calc (jointGaussMeasure p k _).toReal
        ≤ (jointGaussMeasure p k Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp [measure_univ]
  · simp only [lawProb]
    calc (jointRankOneMeasure p k _).toReal
        ≤ (jointRankOneMeasure p k Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp [measure_univ]

lemma probU_nonneg (law : ObjectiveLaw) (p k : ℕ) : 0 ≤ probU law p k :=
  lawProb_nonneg law p k _

lemma probU_le_one (law : ObjectiveLaw) (p k : ℕ) : probU law p k ≤ 1 :=
  lawProb_le_one law p k _

/-! ## Eventual nonemptiness and Part 1 uniform-to-infimum reduction -/

lemma recoveryRange_nonempty_eventually (law : ObjectiveLaw) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → (recoveryRange law p).Nonempty := by
  let B : ℕ := Nat.ceil (Real.exp (2 * 10 ^ 5 : ℝ))
  refine ⟨B + 3, fun p hp => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  have hexp_le : Real.exp (2 * 10 ^ 5 : ℝ) ≤ (p : ℝ) := by
    have h1 : Real.exp (2 * 10 ^ 5 : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
    have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : B ≤ p)
    linarith
  have hlog : (2 * 10 ^ 5 : ℝ) ≤ Real.log (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mpr hexp_le
  have hpow : (2 * 10 ^ 5 : ℝ) ≤ Real.log (p : ℝ) ^ law.a := by
    cases law
    · simpa [ObjectiveLaw.a] using hlog
    · simp only [ObjectiveLaw.a]; nlinarith
  refine ⟨p + 1, Nat.lt_succ_self p, ?_⟩
  have hrc : (2 : ℝ) ≤ recConst * Real.log (p : ℝ) ^ law.a := by
    unfold recConst; linarith
  have hp1 : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by push_cast; linarith
  calc ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := hp1
    _ ≤ (recConst * Real.log (p : ℝ) ^ law.a) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hrc (le_of_lt hp_pos)
    _ = recConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a := by ring

/-- Uniform Part 1 recovery implies all three clauses of **C3** (`part1_unique_recovery`). -/
theorem part1_of_uniform_bound (law : ObjectiveLaw)
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → ∀ k ∈ recoveryRange law p,
      1 - ε ≤ probU law p k) :
    ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange law p).Nonempty) ∧
      Tendsto (fun p : ℕ => ⨅ k : recoveryRange law p, probU law p k) atTop (𝓝 1) ∧
      ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange law p) →
        Tendsto (fun p => probU law p (kseq p)) atTop (𝓝 1) := by
  obtain ⟨p₀, hp₀⟩ := recoveryRange_nonempty_eventually law
  refine ⟨p₀, hp₀, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨p₁, hp₁⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨max p₀ p₁, fun p hp => ?_⟩
    have hne : Nonempty (recoveryRange law p) := (hp₀ p (le_of_max_le_left hp)).to_subtype
    have hbdd : BddBelow (Set.range fun k : recoveryRange law p => probU law p k) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact probU_nonneg law p k⟩
    have hlo : 1 - ε / 2 ≤ ⨅ k : recoveryRange law p, probU law p k :=
      le_ciInf fun k => hp₁ p (le_of_max_le_right hp) k.1 k.2
    have hhi : (⨅ k : recoveryRange law p, probU law p k) ≤ 1 := by
      obtain ⟨k₀, hk₀⟩ := hp₀ p (le_of_max_le_left hp)
      exact (ciInf_le hbdd ⟨k₀, hk₀⟩).trans (probU_le_one law p k₀)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro kseq hkseq
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨p₁, hp₁⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨max p₀ p₁, fun p hp => ?_⟩
    have hlo := hp₁ p (le_of_max_le_right hp) (kseq p) (hkseq p (le_of_max_le_left hp))
    have hhi := probU_le_one law p (kseq p)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ## C8: Corollary 2 (`corollary2_threshold_orders`) -/

/-- Exact threshold ratio and limit clauses of **C8** (`corollary2_threshold_orders`). -/
lemma corollary2_ratio_and_limit :
    (∀ ε : ℝ, 0 < ε → ε < 2 → ∀ p : ℕ, 2 ≤ p →
      recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 / ((2 - ε) * (p : ℝ) * Real.log (p : ℝ)) =
          Real.log (p : ℝ) / (10 ^ 5 * (2 - ε)) ∧
        ((2 - ε) * (p : ℝ) * Real.log (p : ℝ) < recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 ↔
          10 ^ 5 * (2 - ε) < Real.log (p : ℝ))) ∧
    Tendsto (fun ε : ℝ => 10 ^ 5 * (2 - ε)) (𝓝[>] 0) (𝓝 (2 * 10 ^ 5)) := by
  refine ⟨fun ε _hε0 hε2 p hp => ?_, ?_⟩
  · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have h2e_pos : 0 < 2 - ε := by linarith
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have hlogne : Real.log (p : ℝ) ≠ 0 := ne_of_gt hlog_pos
    have h2ene : 2 - ε ≠ 0 := ne_of_gt h2e_pos
    constructor
    · unfold recConst
      field_simp [hpne, hlogne, h2ene]
    · unfold recConst
      have hplog_pos : 0 < (p : ℝ) * Real.log (p : ℝ) := mul_pos hp_pos hlog_pos
      have h105 : (0 : ℝ) < 10 ^ 5 := by positivity
      constructor
      · intro h
        have h1 : (2 - ε) < (1 / 10 ^ 5 : ℝ) * Real.log (p : ℝ) := by
          nlinarith
        linarith
      · intro h
        have h1 : (2 - ε) < (1 / 10 ^ 5 : ℝ) * Real.log (p : ℝ) := by
          linarith
        nlinarith
  · have hcont : Continuous (fun ε : ℝ => (10 : ℝ) ^ 5 * (2 - ε)) := by fun_prop
    have hlim : Tendsto (fun ε : ℝ => (10 : ℝ) ^ 5 * (2 - ε)) (𝓝[>] 0) (𝓝 ((10 : ℝ) ^ 5 * (2 - 0))) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [sub_zero, mul_comm] using hlim

/-- Derives **C8** (`corollary2_threshold_orders`) from C3 and C6. -/
theorem corollary2_of_parts
    (hC3 : ∀ law : ObjectiveLaw,
      ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange law p).Nonempty) ∧
        Tendsto (fun p : ℕ => ⨅ k : recoveryRange law p, probU law p k) atTop (𝓝 1) ∧
        ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange law p) →
          Tendsto (fun p => probU law p (kseq p)) atTop (𝓝 1))
    (hC6 : ∀ (law : ObjectiveLaw) {p k : ℕ}, 2 ^ 64 ≤ p →
      failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (k : ℝ) → 2 * k ≤ p * (p + 1) →
      1 - 1 / (p : ℝ) ≤ lawProb law p k StrictPDBeatsAtoms ∧ probR law p k ≤ 1 / (p : ℝ)) :
    (∀ law : ObjectiveLaw, ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange law p).Nonempty) ∧
      ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange law p) →
        Tendsto (fun p => probU law p (kseq p)) atTop (𝓝 1)) ∧
    (∀ law : ObjectiveLaw, ∀ p k : ℕ, 2 ^ 64 ≤ p →
      failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (k : ℝ) → 2 * k ≤ p * (p + 1) →
        probR law p k ≤ 1 / (p : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 2 → ∀ p : ℕ, 2 ≤ p →
      recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 / ((2 - ε) * (p : ℝ) * Real.log (p : ℝ)) =
          Real.log (p : ℝ) / (10 ^ 5 * (2 - ε)) ∧
        ((2 - ε) * (p : ℝ) * Real.log (p : ℝ) < recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 ↔
          10 ^ 5 * (2 - ε) < Real.log (p : ℝ))) ∧
    Tendsto (fun ε : ℝ => 10 ^ 5 * (2 - ε)) (𝓝[>] 0) (𝓝 (2 * 10 ^ 5)) :=
  ⟨fun law => let ⟨p₀, hne, _, h⟩ := hC3 law; ⟨p₀, hne, h⟩,
   fun law _p _k hp hk hkp => (hC6 law hp hk hkp).2,
   corollary2_ratio_and_limit.1,
   corollary2_ratio_and_limit.2⟩

/-! ## C9: Corollary 3 (`corollary3_separation`) -/

private lemma sep_log_bounds {p : ℕ} (hlog : failConst / recConst + 1 ≤ Real.log (p : ℝ)) :
    2 ^ 64 ≤ p ∧
    1 < recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 - failConst * (p : ℝ) * Real.log (p : ℝ) ∧
    2 * (recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) ≤ (p : ℝ) * ((p : ℝ) + 1) := by
  have hL_ge : (10 ^ 6 : ℝ) ≤ Real.log (p : ℝ) := by
    unfold failConst recConst at hlog; norm_num at hlog; linarith
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0; simp at hL_pos
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hp64 : 2 ^ 64 ≤ p := by
    by_contra hlt
    push Not at hlt
    have hltR : (p : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast hlt
    have hlog_lt : Real.log (p : ℝ) < Real.log ((2 : ℝ) ^ 64) :=
      Real.log_lt_log hpR_pos hltR
    have hlog64 : Real.log ((2 : ℝ) ^ 64) = 64 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    linarith
  have hwidth : 1 < recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 -
      failConst * (p : ℝ) * Real.log (p : ℝ) := by
    have hfac : recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 -
        failConst * (p : ℝ) * Real.log (p : ℝ) =
        recConst * (p : ℝ) * Real.log (p : ℝ) * (Real.log (p : ℝ) - failConst / recConst) := by
      unfold recConst; field_simp
    rw [hfac]
    have h1 : (1 : ℝ) ≤ Real.log (p : ℝ) - failConst / recConst := by linarith
    have h2 : (1 : ℝ) < recConst * (p : ℝ) * Real.log (p : ℝ) := by
      have hp_big : (10 ^ 6 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : 10 ^ 6 ≤ 2 ^ 64) hp64)
      unfold recConst
      nlinarith
    nlinarith
  have hquad : 2 * (recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) ≤ (p : ℝ) * ((p : ℝ) + 1) := by
    have hexp := pow_div_factorial_le_exp (le_of_lt hL_pos) 3
    rw [Real.exp_log hpR_pos] at hexp
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac3] at hexp
    have hlog2_le_p : 2 * recConst * Real.log (p : ℝ) ^ 2 ≤ (p : ℝ) := by
      have h1 : 2 * recConst * Real.log (p : ℝ) ^ 2 ≤ Real.log (p : ℝ) ^ 3 / 6 := by
        unfold recConst; nlinarith [sq_nonneg (Real.log (p : ℝ))]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog2_le_p (le_of_lt hpR_pos)
    nlinarith
  exact ⟨hp64, hwidth, hquad⟩

lemma sep_interval_exists_nat {p : ℕ} (hlog : failConst / recConst + 1 ≤ Real.log (p : ℝ)) :
    ∃ k : ℕ, failConst * (p : ℝ) * Real.log (p : ℝ) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2 := by
  obtain ⟨_, hwidth, _⟩ := sep_log_bounds hlog
  refine ⟨⌈failConst * (p : ℝ) * Real.log (p : ℝ)⌉₊, Nat.le_ceil _, ?_⟩
  have hL_nn : 0 ≤ Real.log (p : ℝ) := by
    unfold failConst recConst at hlog; norm_num at hlog; linarith
  have hnn : 0 ≤ failConst * (p : ℝ) * Real.log (p : ℝ) := by
    unfold failConst; positivity
  have hlt := Nat.ceil_lt_add_one hnn
  linarith

/-- Derives **C9** (`corollary3_separation`) from C3 and C6. -/
theorem corollary3_of_parts
    (hC3 : ∀ law : ObjectiveLaw,
      ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange law p).Nonempty) ∧
        Tendsto (fun p : ℕ => ⨅ k : recoveryRange law p, probU law p k) atTop (𝓝 1) ∧
        ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange law p) →
          Tendsto (fun p => probU law p (kseq p)) atTop (𝓝 1))
    (hC6 : ∀ (law : ObjectiveLaw) {p k : ℕ}, 2 ^ 64 ≤ p →
      failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (k : ℝ) → 2 * k ≤ p * (p + 1) →
      1 - 1 / (p : ℝ) ≤ lawProb law p k StrictPDBeatsAtoms ∧ probR law p k ≤ 1 / (p : ℝ)) :
    (∀ p : ℕ, failConst / recConst + 1 ≤ Real.log (p : ℝ) →
      ∃ k : ℕ, failConst * (p : ℝ) * Real.log (p : ℝ) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) ∧
    ∀ kseq : ℕ → ℕ, (∀ p : ℕ, failConst / recConst + 1 ≤ Real.log (p : ℝ) →
        failConst * (p : ℝ) * Real.log (p : ℝ) ≤ (kseq p : ℝ) ∧
          (kseq p : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) →
      (∀ p : ℕ, failConst / recConst + 1 ≤ Real.log (p : ℝ) →
        probR .gaussian p (kseq p) ≤ 1 / (p : ℝ)) ∧
      Tendsto (fun p => probU .rankOne p (kseq p)) atTop (𝓝 1) := by
  refine ⟨fun _p hlog => sep_interval_exists_nat hlog, fun kseq hkseq => ⟨?_, ?_⟩⟩
  · intro p hlog
    obtain ⟨hp64, _, hquad⟩ := sep_log_bounds hlog
    obtain ⟨hlo, hhi⟩ := hkseq p hlog
    have h2k : 2 * kseq p ≤ p * (p + 1) := by
      have hR : ((2 * kseq p : ℕ) : ℝ) ≤ ((p * (p + 1) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    exact (hC6 .gaussian hp64 (by simpa [ObjectiveLaw.a] using hlo) h2k).2
  · obtain ⟨p₀, hne, _, hseq⟩ := hC3 .rankOne
    let P1 : ℕ := max p₀ (Nat.ceil (Real.exp (failConst / recConst + 1)) + 2)
    let kseq' : ℕ → ℕ := fun p =>
      if hp : P1 ≤ p then kseq p
      else if hp0 : p₀ ≤ p then (hne p hp0).choose
      else 0
    have hkseq'_mem : ∀ p, p₀ ≤ p → kseq' p ∈ recoveryRange .rankOne p := by
      intro p hp0
      dsimp only [kseq']
      split_ifs with hp1
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hlog : failConst / recConst + 1 ≤ Real.log (p : ℝ) := by
          rw [Real.le_log_iff_exp_le hp_pos]
          have h1 : Real.exp (failConst / recConst + 1) ≤
              (Nat.ceil (Real.exp (failConst / recConst + 1)) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (Real.exp (failConst / recConst + 1)) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (le_trans (by omega : Nat.ceil _ ≤ P1) hp1)
          linarith
        obtain ⟨hlo, hhi⟩ := hkseq p hlog
        refine ⟨?_, by simpa [ObjectiveLaw.a] using hhi⟩
        have hgt1 : (1 : ℝ) < failConst * Real.log (p : ℝ) := by
          unfold failConst recConst at hlog; unfold failConst; norm_num at hlog ⊢; nlinarith
        have hpk : (p : ℝ) < (kseq p : ℝ) := by nlinarith
        exact_mod_cast hpk
      · exact (hne p hp0).choose_spec
    have htend := hseq kseq' hkseq'_mem
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop P1] with p hp
    simp [kseq', hp]

end OverICARecoveryThreshold
