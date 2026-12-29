/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Frozen statement: recovery threshold orders for the OverICA program (13)

Statement file for the population OverICA recovery problem (Podosinnikova, Perry, Wein, Bach,
d'Aspremont and Sontag, *Overcomplete Independent Component Analysis via SDP*,
AISTATS 2019, `arXiv:1901.08334v1`, §2.4.1 conjecture). The definitions repeat
`OverICARecoveryThreshold.Defs` verbatim. The theorems `C1`–`C15` follow the order
of the target: the formal setting (`C1`, `C2`), Part 1 (`C3`), the finite simplex
case (`C4`, `C5`), Part 2 (`C6`), Corollaries 1–3 (`C7`–`C9`), the dual statements
(`C10`–`C14`) and the exact `p = 5`, `k = 6` illustration (`C15`).
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ## Vectors, unit sphere, and matrix norms -/

/-- Squared Euclidean norm `‖v‖₂² = ∑_r v_r²` on `ℝ^p`. -/
def euclidNormSq {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ r : Fin p, (v r) ^ 2

/-- Euclidean norm `‖v‖₂ = √(∑_r v_r²)` on `ℝ^p`. -/
noncomputable def euclidNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq v)

/-- The unit Euclidean sphere `S^{p-1} = {v ∈ ℝ^p : ‖v‖₂ = 1}`. -/
def unitSphere (p : ℕ) : Set (Fin p → ℝ) :=
  {v : Fin p → ℝ | euclidNorm v = 1}

/-- Normalize nonzero vectors to unit length. Zero maps to `e₀` for `p > 0` and to zero for `p = 0`. -/
noncomputable def unitNormalize {p : ℕ} (g : Fin p → ℝ) : Fin p → ℝ :=
  if euclidNorm g = 0 then
    if hp : 0 < p then Pi.single ⟨0, hp⟩ 1 else 0
  else
    (euclidNorm g)⁻¹ • g

/-- Symmetric outer product `d dᵀ`, of rank one when `d ≠ 0`. -/
def rankOneMat {p : ℕ} (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b => d a * d b

/-- Frobenius inner product `⟨A, B⟩ = Tr(Aᵀ B)` on real `p × p` matrices. -/
def frobInner {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩`. -/
def frobNormSq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  frobInner A A

/-- Supremum of `vᵀ B v` over unit vectors, equal to the largest eigenvalue for
    symmetric `B` in positive dimension. -/
noncomputable def lambdaMax {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ unitSphere p, r = v ⬝ᵥ B.mulVec v}

/-! ## Objective symmetrization -/

/-- Symmetric part `G_sym = (G + Gᵀ) / 2` of `G ∈ ℝ^{p × p}`. -/
noncomputable def symPart {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((1 : ℝ) / 2) • (G + Gᵀ)

/-! ## Program (13): atom span, spectrahedron, scores, and recovery -/

/-- Subspace `W = span{d_1 d_1ᵀ, ..., d_k d_kᵀ}` spanned by the rank-one atoms. -/
def atomSpan {p k : ℕ} (D : Fin k → Fin p → ℝ) :
    Submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  Submodule.span ℝ (Set.range (fun i : Fin k => rankOneMat (D i)))

/-- Feasible spectrahedron `𝒦 = {B ∈ W : Tr(B) = 1, B ⪰ 0}` of Program (13). -/
def spectrahedron {p k : ℕ} (D : Fin k → Fin p → ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {B : Matrix (Fin p) (Fin p) ℝ | B ∈ atomSpan D ∧ B.trace = 1 ∧ B.PosSemidef}

/-- Atom score `s_i = d_iᵀ G d_i`. -/
def atomScore {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) (i : Fin k) : ℝ :=
  D i ⬝ᵥ G.mulVec (D i)

/-- Largest atom score `s_max = max_i s_i` (a finite supremum; `0` when `k = 0`). -/
noncomputable def sMax {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ⨆ i : Fin k, atomScore D G i

/-- Optimal value `OPT(D, G) = sup_{B ∈ 𝒦} ⟨G, B⟩` of Program (13). -/
noncomputable def programOpt {p k : ℕ} (D : Fin k → Fin p → ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup ((fun B => frobInner G B) '' spectrahedron D)

/-- Some atom scores at least as highly as every feasible matrix.
    For unit directions this means an atom maximizes the objective, allowing ties. -/
def RecoversAnAtom {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ j : Fin k, ∀ B ∈ spectrahedron D, frobInner G B ≤ frobInner G (rankOneMat (D j))

/-- `B` is the unique maximizer of `⟨G, ·⟩` over `𝒦`. -/
def IsUniqueMaximizer {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  B ∈ spectrahedron D ∧ ∀ B' ∈ spectrahedron D, B' ≠ B → frobInner G B' < frobInner G B

/-- Program (13) uniquely recovers the top atom: there is a unique index `i*` with
    `s_{i*} = s_max`, and `d_{i*} d_{i*}ᵀ` is the unique maximizer of Program (13). -/
def UniquelyRecoversTop {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  ∃ i : Fin k, atomScore D G i = sMax D G ∧ (∀ j : Fin k, atomScore D G j = sMax D G → j = i) ∧
    IsUniqueMaximizer D G (rankOneMat (D i))

/-- Some positive definite feasible point beats every atom: `∃ B ∈ 𝒦, B ≻ 0, ⟨G, B⟩ > s_max`. -/
def StrictPDBeatsAtoms {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  ∃ B ∈ spectrahedron D, B.PosDef ∧ sMax D G < frobInner G B

/-! ## Frobenius projection, score matches, and dual certificates -/

/-- `P` is the Frobenius orthogonal projection of `X` onto `W`. -/
def IsFrobProjection {p k : ℕ} (D : Fin k → Fin p → ℝ) (X P : Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  P ∈ atomSpan D ∧ ∀ A ∈ atomSpan D, frobInner (X - P) A = 0

/-- Frobenius orthogonal projection `Π_W(X)` onto the atom span `W` (it exists and is unique
    since `W` is finite-dimensional). -/
noncomputable def frobProj {p k : ℕ} (D : Fin k → Fin p → ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  open Classical in
  if h : ∃ P, IsFrobProjection D X P then h.choose else 0

/-- `T` is a score match for `(D, G)`: `T` is symmetric and `d_iᵀ T d_i = s_i` for every `i`. -/
def IsScoreMatch {p k : ℕ} (D : Fin k → Fin p → ℝ) (G T : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  T.IsHermitian ∧ ∀ i : Fin k, D i ⬝ᵥ T.mulVec (D i) = atomScore D G i

/-- Every Rayleigh quotient is at most `s` and the solutions to `T v = s v` form `ℝ d`.
    For symmetric `T` and nonzero `d` this makes `s` the largest eigenvalue. -/
def HasTopEigenspace {p : ℕ} (T : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (d : Fin p → ℝ) : Prop :=
  (∀ v : Fin p → ℝ, v ⬝ᵥ T.mulVec v ≤ s * (v ⬝ᵥ v)) ∧
    ∀ v : Fin p → ℝ, T.mulVec v = s • v ↔ ∃ c : ℝ, v = c • d

/-- For some top index `i*`, `T = Π_W(G_sym) + Y` with symmetric `Y ∈ W^⊥` and
    `HasTopEigenspace T s_max (D i*)`. For unit directions this gives largest eigenvalue
    `s_max` with eigenspace `ℝ d_{i*}`. -/
def IsDualCertificate {p k : ℕ} (D : Fin k → Fin p → ℝ) (G T : Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  ∃ i : Fin k, atomScore D G i = sMax D G ∧
    (∃ Y : Matrix (Fin p) (Fin p) ℝ, Y.IsHermitian ∧ (∀ A ∈ atomSpan D, frobInner Y A = 0) ∧
      T = frobProj D (symPart G) + Y) ∧
    HasTopEigenspace T (sMax D G) (D i)

/-- A dual certificate for `(D, G)` exists. -/
def HasDualCertificate {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  ∃ T : Matrix (Fin p) (Fin p) ℝ, IsDualCertificate D G T

/-! ## Probability laws -/

/-- Standard multivariate Gaussian law `𝒩(0, I_p)` on `ℝ^p`. -/
noncomputable def stdGauss (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi (fun _ : Fin p => gaussianReal 0 1)

/-- Pushforward of `stdGauss p` by `unitNormalize`. For `p > 0` this is the uniform
    probability measure on `S^{p-1}` used in Appendix D.1.1. -/
noncomputable def sphereMeasure (p : ℕ) : Measure (Fin p → ℝ) :=
  (stdGauss p).map unitNormalize

/-- Product law of `k` i.i.d. uniform atoms `d_1, ..., d_k ~ Unif(S^{p-1})`. -/
noncomputable def atomsMeasure (p k : ℕ) : Measure (Fin k → Fin p → ℝ) :=
  Measure.pi (fun _ : Fin k => sphereMeasure p)

/-- Law of a `p × p` matrix `G` with i.i.d. `𝒩(0, 1)` entries (row-major `Fin p → Fin p → ℝ`). -/
noncomputable def gaussMatMeasure (p : ℕ) : Measure (Fin p → Fin p → ℝ) :=
  Measure.pi (fun _ : Fin p => stdGauss p)

/-- Joint law of independent `(D, G)`: `D ~ Unif(S^{p-1})^k`, `G` with i.i.d. `𝒩(0,1)` entries. -/
noncomputable def jointGaussMeasure (p k : ℕ) :
    Measure ((Fin k → Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
  (atomsMeasure p k).prod (gaussMatMeasure p)

/-- Joint law of independent `(D, u)`: `D ~ Unif(S^{p-1})^k`, `u ~ Unif(S^{p-1})`. -/
noncomputable def jointRankOneMeasure (p k : ℕ) :
    Measure ((Fin k → Fin p → ℝ) × (Fin p → ℝ)) :=
  (atomsMeasure p k).prod (sphereMeasure p)

/-- The two objective laws: Gaussian (`a = 1`) and rank one `G = uuᵀ` (`a = 2`). -/
inductive ObjectiveLaw
  | gaussian
  | rankOne

/-- The exponent `a ∈ {1, 2}` attached to an objective law. -/
def ObjectiveLaw.a : ObjectiveLaw → ℕ
  | .gaussian => 1
  | .rankOne => 2

/-- Probability of an event `E(D, G)` under the joint law of `(D, G)` for the given objective law
    (`G` Gaussian, or `G = uuᵀ` with `u` uniform). -/
noncomputable def lawProb (law : ObjectiveLaw) (p k : ℕ)
    (E : (Fin k → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ → Prop) : ℝ :=
  match law with
  | .gaussian => (jointGaussMeasure p k {x | E x.1 (Matrix.of x.2)}).toReal
  | .rankOne => (jointRankOneMeasure p k {x | E x.1 (rankOneMat x.2)}).toReal

/-- `U_a(p,k)`: probability that Program (13) uniquely recovers the top atom. -/
noncomputable def probU (law : ObjectiveLaw) (p k : ℕ) : ℝ :=
  lawProb law p k UniquelyRecoversTop

/-- `R_a(p,k)`: probability that Program (13) recovers an atom, ties permitted. -/
noncomputable def probR (law : ObjectiveLaw) (p k : ℕ) : ℝ :=
  lawProb law p k RecoversAnAtom

/-- Recovery constant `c_a = 10⁻⁵` (both laws). -/
noncomputable def recConst : ℝ := 1 / 10 ^ 5

/-- Failure constant `C_a = 2⁴⁴` (both laws). -/
noncomputable def failConst : ℝ := 2 ^ 44

/-- The integer interval `p < k ≤ c_a p (log p)^a`. -/
def recoveryRange (law : ObjectiveLaw) (p : ℕ) : Set ℕ :=
  {k : ℕ | p < k ∧ (k : ℝ) ≤ recConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a}

/-- `σ² = Var_d(dᵀ G d)` for a uniform direction `d ~ Unif(S^{p-1})`, with `G` held fixed. -/
noncomputable def sphereScoreVar {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  variance (fun d : Fin p → ℝ => d ⬝ᵥ G.mulVec d) (sphereMeasure p)

/-- Convergence to zero in probability along `p` for random variables `X p` on varying
    probability spaces: `Pr(|X_p| ≥ ε) → 0` for every `ε > 0`. -/
def TendstoZeroInProb {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] (μ : ∀ p, Measure (Ω p))
    (X : ∀ p, Ω p → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun p => (μ p {ω | ε ≤ |X p ω|}).toReal) Filter.atTop (nhds 0)

/-! ## The exact `p = 5`, `k = 6` illustration -/

/-- In zero-based indexing the directions in `ℝ⁵` are `d_i = e_i` for `0 ≤ i < 5` and `d_5 = j / √5`. -/
noncomputable def exAtoms : Fin 6 → Fin 5 → ℝ :=
  fun i r => if (i : ℕ) < 5 then (if (r : ℕ) = (i : ℕ) then 1 else 0) else 1 / Real.sqrt 5

/-- `u = (-1, -1, -1, 1, 1)ᵀ / √5`. -/
noncomputable def exU : Fin 5 → ℝ :=
  fun r => (if (r : ℕ) < 3 then -1 else 1) / Real.sqrt 5

/-- `B = (6 I₅ - j jᵀ) / 25`. -/
noncomputable def exB : Matrix (Fin 5) (Fin 5) ℝ :=
  ((1 : ℝ) / 25) • ((6 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) - Matrix.of fun _ _ => 1)

/-! ## Compared theorems (claim ids `C1`–`C15`, for Program (13) of arXiv:1901.08334v1) -/

open Filter Topology

/-- **C1** (formal setting). For `p ≥ 2` and `1 ≤ k ≤ p(p+1)/2`, the atoms `A_i = d_i d_iᵀ` of
    `k` i.i.d. uniform unit vectors are linearly independent almost surely. -/
theorem atoms_linearIndependent_ae {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hkp : 2 * k ≤ p * (p + 1)) :
    ∀ᵐ D ∂(atomsMeasure p k), LinearIndependent ℝ (fun i : Fin k => rankOneMat (D i)) := by
  sorry

/-- **C2** (Program (13)). For unit atoms `d_1, ..., d_k` (`k ≥ 1`) and any objective `G`:
    every atom lies in `𝒦`; `⟨G, B⟩ = ⟨G_sym, B⟩` on `𝒦`; `s_i = ⟨G, A_i⟩`; the maximum of
    Program (13) is attained, so `OPT(D, G) = max_{B ∈ 𝒦} ⟨G, B⟩`; `OPT(D, G) = OPT(D, G_sym)`;
    `OPT(D, G) ≥ s_max`; and recovering an atom is equivalent to `OPT(D, G) = s_max`. -/
theorem program13_setting {p k : ℕ} (hk : 1 ≤ k) (D : Fin k → Fin p → ℝ)
    (hD : ∀ i, D i ∈ unitSphere p) (G : Matrix (Fin p) (Fin p) ℝ) :
    (∀ i, rankOneMat (D i) ∈ spectrahedron D) ∧
    (∀ B ∈ spectrahedron D, frobInner G B = frobInner (symPart G) B) ∧
    (∀ i, atomScore D G i = frobInner G (rankOneMat (D i))) ∧
    (∃ B ∈ spectrahedron D, (∀ B' ∈ spectrahedron D, frobInner G B' ≤ frobInner G B) ∧
      programOpt D G = frobInner G B) ∧
    programOpt D G = programOpt D (symPart G) ∧
    sMax D G ≤ programOpt D G ∧
    (RecoversAnAtom D G ↔ programOpt D G = sMax D G) := by
  sorry

/-- **C3** (Main theorem, Part 1). For each law `a ∈ {1, 2}` there is `p₀(a)` such that the
    integer interval `p < k ≤ c_a p (log p)^a` is nonempty for all `p ≥ p₀(a)`,
    `inf_{p < k ≤ c_a p (log p)^a} U_a(p,k) → 1` as `p → ∞`, and equivalently
    `U_a(p, k(p)) → 1` for every integer sequence `k(p)` on `p ≥ p₀(a)` in this interval. -/
theorem part1_unique_recovery (law : ObjectiveLaw) :
    ∃ p₀ : ℕ, (∀ p, p₀ ≤ p → (recoveryRange law p).Nonempty) ∧
      Tendsto (fun p : ℕ => ⨅ k : recoveryRange law p, probU law p k) atTop (𝓝 1) ∧
      ∀ kseq : ℕ → ℕ, (∀ p, p₀ ≤ p → kseq p ∈ recoveryRange law p) →
        Tendsto (fun p => probU law p (kseq p)) atTop (𝓝 1) := by
  sorry

/-- **C4** (Finite simplex case). For every `p ≥ 2` and `1 ≤ k ≤ p`, almost surely the atoms
    are affinely independent and `𝒦` is their convex hull (the atom simplex), and
    `U_a(p,k) = 1` under either law. -/
theorem finite_simplex_case {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    (∀ᵐ D ∂(atomsMeasure p k),
      AffineIndependent ℝ (fun i : Fin k => rankOneMat (D i)) ∧
      spectrahedron D = convexHull ℝ (Set.range fun i : Fin k => rankOneMat (D i))) ∧
    ∀ law : ObjectiveLaw, probU law p k = 1 := by
  sorry

/-- **C5** (Finite simplex case, boundary). For every `p ≥ 2` at `k = p + 1`,
    `R_a(p, p + 1) < 1` under either law. -/
theorem boundary_k_eq_p_add_one (law : ObjectiveLaw) {p : ℕ} (hp : 2 ≤ p) :
    probR law p (p + 1) < 1 := by
  sorry

/-- **C6** (Main theorem, Part 2). For every integer `p ≥ 2⁶⁴` and every integer
    `C_a p (log p)^a ≤ k ≤ p(p+1)/2`,
    `Pr{∃ B ∈ 𝒦, B ≻ 0, ⟨G, B⟩ > s_max} ≥ 1 - 1/p` and `R_a(p,k) ≤ 1/p`. -/
theorem part2_failure (law : ObjectiveLaw) {p k : ℕ} (hp : 2 ^ 64 ≤ p)
    (hk : failConst * (p : ℝ) * Real.log (p : ℝ) ^ law.a ≤ (k : ℝ))
    (hkp : 2 * k ≤ p * (p + 1)) :
    1 - 1 / (p : ℝ) ≤ lawProb law p k StrictPDBeatsAtoms ∧ probR law p k ≤ 1 / (p : ℝ) := by
  sorry

/-- **C7** (Corollary 1). For fixed `0 < α < 1/2` and `k(p) = ⌊α p²⌋`, `R_a(p, k(p)) ≤ 1/p` for all
    sufficiently large `p`; at `p = 2^m`, `k = 2^{2m-3} = p²/8` (`m ≥ 64`) the failure probability
    `1 - R_a` is at least `1 - 2^{-m}`; and both versions of the conjecture (`k ≤ p²/4` and
    `k < p²/4`, recovery with probability tending to one) are false, for either law. -/
theorem corollary1_quadratic_regime (law : ObjectiveLaw) :
    (∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∀ᶠ p : ℕ in atTop, probR law p ⌊α * (p : ℝ) ^ 2⌋₊ ≤ 1 / (p : ℝ)) ∧
    (∀ m : ℕ, 64 ≤ m →
      8 * 2 ^ (2 * m - 3) = (2 ^ m) ^ 2 ∧
      1 - 1 / (2 : ℝ) ^ m ≤ 1 - probR law (2 ^ m) (2 ^ (2 * m - 3))) ∧
    (¬ ∀ kseq : ℕ → ℕ, (∀ᶠ p in atTop, 1 ≤ kseq p ∧ 4 * kseq p ≤ p ^ 2) →
      Tendsto (fun p => probR law p (kseq p)) atTop (𝓝 1)) ∧
    (¬ ∀ kseq : ℕ → ℕ, (∀ᶠ p in atTop, 1 ≤ kseq p ∧ 4 * kseq p < p ^ 2) →
      Tendsto (fun p => probR law p (kseq p)) atTop (𝓝 1)) := by
  sorry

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
    Tendsto (fun ε : ℝ => 10 ^ 5 * (2 - ε)) (𝓝[>] 0) (𝓝 (2 * 10 ^ 5)) := by
  sorry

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
      Tendsto (fun p => probU .rankOne p (kseq p)) atTop (𝓝 1) := by
  sorry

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
  sorry

/-- **C11** (Dual statements, `a = 1`). For `p < k ≤ c_1 p log p`, with
    `Δ = s_max - Tr(G)/p` and `σ² = Var_d(dᵀ G d | G)`, `Δ² / (σ² · 2 log k) → 1` in
    probability. -/
theorem dual_gaussian_gap_ratio (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .gaussian p) :
    TendstoZeroInProb (fun p => jointGaussMeasure p (kseq p)) (fun p x =>
      (sMax x.1 (Matrix.of x.2) - (Matrix.of x.2).trace / (p : ℝ)) ^ 2 /
        (sphereScoreVar (Matrix.of x.2) * (2 * Real.log (kseq p : ℝ))) - 1) := by
  sorry

/-- **C12** (Dual statements, `a = 2`). For `p < k ≤ c_2 p (log p)²`,
    `p uᵀ Π_W(uuᵀ) u = 2k/p + k/(p+k) + o_Pr(1)`, and a measurable matrix `T(D, u)` satisfies
    the dual certificate conditions with probability tending to one and `uᵀ T u = o_Pr((log p)/p)`. -/
theorem dual_rankOne_estimates (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p in atTop, kseq p ∈ recoveryRange .rankOne p) :
    TendstoZeroInProb (fun p => jointRankOneMeasure p (kseq p)) (fun p x =>
      (p : ℝ) * (x.2 ⬝ᵥ (frobProj x.1 (rankOneMat x.2)).mulVec x.2) -
        2 * (kseq p : ℝ) / (p : ℝ) - (kseq p : ℝ) / ((p : ℝ) + (kseq p : ℝ))) ∧
    ∃ T : (p : ℕ) → (Fin (kseq p) → Fin p → ℝ) × (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ,
      (∀ p, Measurable (T p)) ∧
      Tendsto (fun p => (jointRankOneMeasure p (kseq p)
        {x | IsDualCertificate x.1 (rankOneMat x.2) (T p x)}).toReal) atTop (𝓝 1) ∧
      TendstoZeroInProb (fun p => jointRankOneMeasure p (kseq p)) (fun p x =>
        (x.2 ⬝ᵥ (T p x).mulVec x.2) / (Real.log (p : ℝ) / (p : ℝ))) := by
  sorry

/-- **C13** (Dual statements, `a = 2`). For symmetric `G` (in particular `G = uuᵀ`), `Π_W(G)` is
    the minimum Frobenius norm score match: it is a score match, and every other score match has
    strictly larger Frobenius norm. -/
theorem minNorm_scoreMatch {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (hG : G.IsHermitian) :
    IsScoreMatch D G (frobProj D G) ∧
    ∀ T, IsScoreMatch D G T → T ≠ frobProj D G → frobNormSq (frobProj D G) < frobNormSq T := by
  sorry

/-- **C14** (Dual statements, `a = 2`). For fixed `ε > 0` and `k ≥ (1 + ε) p log p` within
    `p < k ≤ c_2 p (log p)²`, the minimum Frobenius norm score match `Π_W(uuᵀ)` has largest
    eigenvalue strictly above `s_max` with probability tending to one. -/
theorem dual_rankOne_projection_fails (ε : ℝ) (hε : 0 < ε) (kseq : ℕ → ℕ)
    (hk : ∀ᶠ p : ℕ in atTop, (1 + ε) * (p : ℝ) * Real.log (p : ℝ) ≤ (kseq p : ℝ) ∧
      kseq p ∈ recoveryRange .rankOne p) :
    Tendsto (fun p => (jointRankOneMeasure p (kseq p)
      {x | sMax x.1 (rankOneMat x.2) < lambdaMax (frobProj x.1 (rankOneMat x.2))}).toReal)
      atTop (𝓝 1) := by
  sorry

/-- **C15** (Exact finite-dimensional illustration). At `p = 5`, `k = 6 < 25/4`, with
    `d_i = e_i` (`1 ≤ i ≤ 5`), `d_6 = j/√5`, `u = (-1,-1,-1,1,1)ᵀ/√5` and `G = uuᵀ`,
    the six directions and `u` are unit vectors, the six matrices `d_i d_iᵀ` are linearly independent,
    `B = (6 I₅ - j jᵀ)/25` satisfies
    `B ∈ 𝒦` and `B ≻ 0`, `⟨G, B⟩ = 29/125 > 1/5 = max_i d_iᵀ G d_i`, and hence Program (13) does
    not recover an atom. -/
theorem example_p5_k6 :
    (6 : ℝ) < 5 ^ 2 / 4 ∧ (∀ i, exAtoms i ∈ unitSphere 5) ∧ exU ∈ unitSphere 5 ∧
    LinearIndependent ℝ (fun i : Fin 6 => rankOneMat (exAtoms i)) ∧
    exB ∈ spectrahedron exAtoms ∧ exB.PosDef ∧
    frobInner (rankOneMat exU) exB = 29 / 125 ∧
    sMax exAtoms (rankOneMat exU) = 1 / 5 ∧ (1 : ℝ) / 5 < 29 / 125 ∧
    ¬ RecoversAnAtom exAtoms (rankOneMat exU) := by
  sorry

end OverICARecoveryThreshold
