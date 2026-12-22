/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.Corollaries
public import OverICARecoveryThreshold.Example
public import OverICARecoveryThreshold.FailureWitness
public import OverICARecoveryThreshold.GaussianRecovery
public import OverICARecoveryThreshold.GaussianScoreScale
public import OverICARecoveryThreshold.Program
public import OverICARecoveryThreshold.RankOneProjection
public import OverICARecoveryThreshold.RankOneRecovery
public import OverICARecoveryThreshold.SimplexAndBoundary

/-!
# Main theorem assembly for `OverICARecoveryThreshold`

Assembles the four combined theorems across both objective laws (`C3`, `C8`, `C9`, `C10`)
from the law-specific recovery, failure, and dual-certificate modules, while re-exporting
the remaining eleven compared theorems (`C1`, `C2`, `C4`, `C5`, `C6`, `C7`, `C11`, `C12`,
`C13`, `C14`, `C15`).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open Filter Topology

/-- **C3** (Main theorem, Part 1). For each law `a ∈ {1, 2}` there is `p₀(a)` such that the
    integer interval `p < k ≤ c_a p (log p)^a` is nonempty for all `p ≥ p₀(a)`,
    `inf_{p < k ≤ c_a p (log p)^a} U_a(p,k) → 1` as `p → ∞`, and equivalently
    `U_a(p, k(p)) → 1` for every integer sequence `k(p)` on `p ≥ p₀(a)` in this interval. -/
theorem part1_unique_recovery (law : ObjectiveLaw) :
    ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange law p).Nonempty) ∧
      Tendsto (fun p : ℕ => ⨅ k : recoveryRange law p, probU law p k) atTop (𝓝 1) ∧
      ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange law p) →
        Tendsto (fun p => probU law p (kseq p)) atTop (𝓝 1) := by
  cases law
  · exact part1_unique_recovery_gaussian
  · exact part1_unique_recovery_rankOne

/-- **C8** (Corollary 2). The two-sided threshold orders `p log p` (`a = 1`) and `p (log p)²`
    (`a = 2`) in the sense of Parts 1 and 2 with constants `10⁻⁵` and `2⁴⁴` (including nonemptiness
    of `recoveryRange law p` for all `p ≥ p₀`); and, relative to the `(2 - ε) p log p` benchmark of
    Theorem 2.1 of `arXiv:1901.08334v1`, for fixed `0 < ε < 2` and `p ≥ 2`, the ratio of the
    rank-one upper endpoint `c_2 p (log p)²` to `(2 - ε) p log p` is `10⁻⁵ log p / (2 - ε)`, the
    endpoint exceeds `(2 - ε) p log p` exactly when `log p > 10⁵ (2 - ε)`, and
    `10⁵ (2 - ε) → 2·10⁵` as `ε → 0⁺`. -/
theorem corollary2_threshold_orders :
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
  corollary2_of_parts part1_unique_recovery (fun law {_p _k} hp hk hkp => part2_failure law hp hk hkp)

/-- **C9** (Corollary 3). For each integer `p` with `log p ≥ C_1/c_2 + 1` the interval
    `[C_1 p log p, c_2 p (log p)²]` contains an integer; and for every integer sequence `k(p)`
    in this interval on these dimensions, `R_1(p, k(p)) ≤ 1/p` and `U_2(p, k(p)) → 1`. -/
theorem corollary3_separation :
    (∀ p : ℕ, failConst / recConst + 1 ≤ Real.log (p : ℝ) →
      ∃ k : ℕ, failConst * (p : ℝ) * Real.log (p : ℝ) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) ∧
    ∀ kseq : ℕ → ℕ, (∀ p : ℕ, failConst / recConst + 1 ≤ Real.log (p : ℝ) →
        failConst * (p : ℝ) * Real.log (p : ℝ) ≤ (kseq p : ℝ) ∧
          (kseq p : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ 2) →
      (∀ p : ℕ, failConst / recConst + 1 ≤ Real.log (p : ℝ) →
        probR .gaussian p (kseq p) ≤ 1 / (p : ℝ)) ∧
      Tendsto (fun p => probU .rankOne p (kseq p)) atTop (𝓝 1) :=
  corollary3_of_parts part1_unique_recovery (fun law {_p _k} hp hk hkp => part2_failure law hp hk hkp)

/-- **C10** (Dual statements). For `p < k ≤ c_a p (log p)^a`, with probability tending to one
    there is a symmetric `Y ∈ W^⊥` such that `T = Π_W(G_sym) + Y` has largest eigenvalue `s_max`
    with eigenspace `ℝ d_{i*}`; for the Gaussian law such a `T` can be chosen as a measurable
    function of `(D, G)` (defined arbitrarily on exceptional outcomes). -/
theorem dual_certificate_exists (law : ObjectiveLaw) (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange law p) :
    Tendsto (fun p => lawProb law p (kseq p) HasDualCertificate) atTop (𝓝 1) ∧
    (law = .gaussian →
      ∃ T : (p : ℕ) → (Fin (kseq p) → Fin p → ℝ) × (Fin p → Fin p → ℝ) →
          Matrix (Fin p) (Fin p) ℝ,
        (∀ p, Measurable (T p)) ∧
        Tendsto (fun p => (jointGaussMeasure p (kseq p)
          {x | IsDualCertificate x.1 (Matrix.of x.2) (T p x)}).toReal) atTop (𝓝 1)) := by
  cases law
  · obtain ⟨h1, h2⟩ := dual_certificate_exists_gaussian kseq hk
    exact ⟨h1, fun _ => h2⟩
  · exact ⟨dual_certificate_exists_rankOne kseq hk, fun h => by cases h⟩

end OverICARecoveryThreshold
