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
# Domain definitions: recovery thresholds for the OverICA program (13)

Vectors, the unit sphere, matrix norms, the atom span `W`, the feasible
spectrahedron `𝒦` of Program (13), the atom scores `s_i`, the two recovery
notions (recovery allowing ties, unique recovery of the top atom), the
Frobenius projection `Π_W`, score matches and dual certificates, the two
objective laws (Gaussian `a = 1`, rank one `a = 2`), the probabilities
`U_a(p,k)` and `R_a(p,k)`, the constants `c_a = 10⁻⁵`, `C_a = 2⁴⁴`, and the
data of the exact `p = 5`, `k = 6` illustration.

The vector, norm, normalization and measure definitions up to `muOp` and the
measures `stdGauss`, `sphereMeasure`, `atomsMeasure`, `gaussMatMeasure`,
`jointGaussMeasure`, `jointRankOneMeasure` are copied from the reference
package `OvercompleteICASDP.Defs` (same bodies, renamed namespace).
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

/-- Spectral (operator) norm `‖A‖_op = sup_{v ∈ S^{p-1}} ‖A v‖₂`. -/
noncomputable def opNorm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ unitSphere p, r = euclidNorm (A.mulVec v)}

/-- Smallest Rayleigh quotient `λ_min(B) = inf_{v ∈ S^{p-1}} vᵀ B v`. -/
noncomputable def lambdaMin {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ unitSphere p, r = v ⬝ᵥ B.mulVec v}

/-- Supremum of `vᵀ B v` over unit vectors, equal to the largest eigenvalue for
    symmetric `B` in positive dimension. -/
noncomputable def lambdaMax {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ unitSphere p, r = v ⬝ᵥ B.mulVec v}

/-! ## Objective symmetrization and spectral parameters (used by the copied libraries) -/

/-- Symmetric part `G_sym = (G + Gᵀ) / 2` of `G ∈ ℝ^{p × p}`. -/
noncomputable def symPart {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((1 : ℝ) / 2) • (G + Gᵀ)

/-- Predicate stating that `G_sym` is not a scalar multiple of the identity matrix `I_p`. -/
def NonScalarSym {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ¬ ∃ c : ℝ, symPart G = c • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Trace-free symmetric part `G̃ = G_sym - (Tr(G) / p) I_p`. -/
noncomputable def traceFreePart {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  symPart G - (G.trace / (p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Spherical quadratic-form standard deviation `σ_G = √((2 / (p(p + 2))) ‖G̃‖_F²)`. -/
noncomputable def sigmaG {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Real.sqrt (2 / ((p : ℝ) * ((p : ℝ) + 2)) * frobNormSq (traceFreePart G))

/-- Normalized trace-free objective `Ĝ = G̃ / σ_G`. -/
noncomputable def normG {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (sigmaG G)⁻¹ • traceFreePart G

/-- Negative spectral magnitude `μ_-(Ĝ) = max(0, -λ_min(Ĝ))`. -/
noncomputable def muNeg {p : ℕ} (Ghat : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  max 0 (-lambdaMin Ghat)

/-- Operator norm spectral parameter `μ(Ĝ) = ‖Ĝ‖_op`. -/
noncomputable def muOp {p : ℕ} (Ghat : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  opNorm Ghat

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

end OverICARecoveryThreshold
