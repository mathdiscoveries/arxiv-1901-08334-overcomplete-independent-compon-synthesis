/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OverICARecoveryThreshold.Program
public import OverICARecoveryThreshold.GaussianMoments

/-!
# Two-stage strict dual certificate (Lemma 2.2)

Proves:
- For positive semidefinite `S` and `B`, `frobInner_posSemidef_nonneg` gives `⟨S, B⟩ ≥ 0`.
  If also `tr B = 1`, `ker S = ℝ d` for a unit vector `d` and `⟨S, B⟩ = 0`,
  `eq_rankOneMat_of_frobInner_zero` gives `B = d dᵀ`.
- **Lemma 2.2(a)** (`unique_recovery_and_dual_cert_of_slack`): given unit atoms
  `D i ∈ unitSphere p`, a strictly top-scoring index `i*`
  (`∀ j ≠ i*, s_j < s_{i*}`), and a PSD slack `S` with `ker S = ℝ d_{i*}` and
  `d_iᵀ S d_i = s_{i*} - s_i`, implies both `UniquelyRecoversTop D G` and
  `IsDualCertificate D G (s_{i*} I - S)`.
- **Lemma 2.2(b)** (`twoStageSlack_props`): given a strictly top-scoring index
  `i* ∈ I_+`, biorthogonal dual rows on `I_+`, an orthonormal basis `Q` of
  the complement of the top span, `γ > 0` and `R_bulk ≻ 0` solving the scaled
  bulk gap equations, the two-stage construction `S = S_top + γ Q R_bulk Qᵀ` supplies
  the three slack properties (PSD, `ker S = ℝ d_{i*}`, and exact atom-gap interpolation) used
  by Lemma 2.2(a).

The orthonormal complement `Q` enters Lemma 2.2(b) as a hypothesis; no
Gram–Schmidt construction is made in this file.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix

/-! ## PSD complementarity and Lemma 2.2(a) -/

private lemma posSemidef_spectral_sum {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) :
    ∃ (U : Matrix (Fin p) (Fin p) ℝ) (μ : Fin p → ℝ),
      Uᵀ * U = 1 ∧ (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r = B.trace) ∧
      B = ∑ r : Fin p, μ r • rankOneMat (fun a => U a r) := by
  obtain ⟨U, μ, hUTU, hUUT, hBU⟩ := isHermitian_spectral_decomp hB.isHermitian
  have hμ_nonneg : ∀ r : Fin p, 0 ≤ μ r := by
    intro r
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (U.mulVec (Pi.single r 1))
    simp only [star_trivial] at hq
    have heval : U.mulVec (Pi.single r 1) ⬝ᵥ B.mulVec (U.mulVec (Pi.single r 1)) = μ r := by
      have hkey : ∀ x y : Fin p → ℝ, U *ᵥ x ⬝ᵥ U *ᵥ y = x ⬝ᵥ y := by
        intro x y
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU,
          Matrix.one_mulVec]
      have hmul : U * Matrix.diagonal μ * Uᵀ * U = U * Matrix.diagonal μ := by
        rw [Matrix.mul_assoc, hUTU, Matrix.mul_one]
      rw [hBU, Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, hkey,
        single_dotProduct, Matrix.mulVec_diagonal, Pi.single_eq_same, one_mul, mul_one]
    linarith
  have hsum_eq : B = ∑ r : Fin p, μ r • rankOneMat (fun a => U a r) := by
    ext a b
    conv_lhs => rw [hBU, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have htr : ∑ r : Fin p, μ r = B.trace := by
    have hUcol : ∀ r : Fin p, euclidNormSq (fun a => U a r) = 1 := by
      intro r
      have h := congr_fun (congr_fun hUTU r) r
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simpa [euclidNormSq, sq] using h
    conv_rhs => rw [hsum_eq]
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.trace_smul, rankOneMat_trace, hUcol r, smul_eq_mul, mul_one]
  exact ⟨U, μ, hUTU, hμ_nonneg, htr, hsum_eq⟩

lemma frobInner_posSemidef_nonneg {p : ℕ} {S B : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hB : B.PosSemidef) : 0 ≤ frobInner S B := by
  obtain ⟨U, μ, _, hμ, _, hsum⟩ := posSemidef_spectral_sum hB
  rw [hsum, frobInner_sum_right]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [frobInner_smul_right, frobInner_rankOneMat]
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (fun a => U a r)
  simp only [star_trivial] at hq
  exact mul_nonneg (hμ r) hq

lemma eq_rankOneMat_of_frobInner_zero {p : ℕ} {S B : Matrix (Fin p) (Fin p) ℝ}
    {d : Fin p → ℝ} (hd : d ∈ unitSphere p)
    (hS : S.PosSemidef) (hker : ∀ v, S.mulVec v = 0 ↔ ∃ c : ℝ, v = c • d)
    (hB : B.PosSemidef) (hBtr : B.trace = 1) (hzero : frobInner S B = 0) :
    B = rankOneMat d := by
  obtain ⟨U, μ, hUTU, hμ, htr, hsum⟩ := posSemidef_spectral_sum hB
  rw [hsum, frobInner_sum_right] at hzero
  have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin p)),
      0 ≤ frobInner S (μ r • rankOneMat (fun a => U a r)) := by
    intro r _
    rw [frobInner_smul_right, frobInner_rankOneMat]
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (fun a => U a r)
    simp only [star_trivial] at hq
    exact mul_nonneg (hμ r) hq
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero
  have hcol_norm : ∀ r : Fin p, euclidNormSq (fun a => U a r) = 1 := by
    intro r
    have h := congr_fun (congr_fun hUTU r) r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [euclidNormSq, sq] using h
  have hterm_eq : ∀ r : Fin p, μ r • rankOneMat (fun a => U a r) = μ r • rankOneMat d := by
    intro r
    by_cases hμ0 : μ r = 0
    · simp [hμ0]
    · have h0 := hterm_zero r (Finset.mem_univ r)
      rw [frobInner_smul_right, frobInner_rankOneMat, mul_eq_zero] at h0
      have hq0 : (fun a => U a r) ⬝ᵥ S.mulVec (fun a => U a r) = 0 :=
        h0.resolve_left hμ0
      have hSv0 := posSemidef_mulVec_eq_zero_of_quadForm_eq_zero hS hq0
      obtain ⟨c, hc⟩ := (hker _).mp hSv0
      have hc2 : c ^ 2 = 1 := by
        have h1 := hcol_norm r
        rw [hc, euclidNormSq_smul, mem_unitSphere_iff.mp hd, mul_one] at h1
        exact h1
      have hrm : rankOneMat (fun a => U a r) = rankOneMat d := by
        ext a b
        rw [hc]
        simp only [rankOneMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        calc c * d a * (c * d b) = c ^ 2 * (d a * d b) := by ring
          _ = d a * d b := by rw [hc2, one_mul]
      rw [hrm]
  rw [hsum]
  calc ∑ r : Fin p, μ r • rankOneMat (fun a => U a r)
      = ∑ r : Fin p, μ r • rankOneMat d := Finset.sum_congr rfl fun r _ => hterm_eq r
    _ = (∑ r : Fin p, μ r) • rankOneMat d := Finset.sum_smul.symm
    _ = rankOneMat d := by rw [htr, hBtr, one_smul]

/-- **Lemma 2.2(a)**: given unit atoms (`∀ i, D i ∈ unitSphere p`), a strictly
    top-scoring index `iStar` (`∀ j ≠ iStar, atomScore D G j < atomScore D G iStar`),
    and a PSD slack `S` with kernel `ℝ d_{i*}` and exact atom-gap interpolation
    `d_iᵀ S d_i = s_{i*} - s_i`, implies both unique recovery of the top atom
    (`UniquelyRecoversTop D G`) and that `T = s_{i*} I - S` is a valid dual
    certificate (`IsDualCertificate D G T`). -/
theorem unique_recovery_and_dual_cert_of_slack {p k : ℕ}
    {D : Fin k → Fin p → ℝ} (hD : ∀ i, D i ∈ unitSphere p)
    {G S : Matrix (Fin p) (Fin p) ℝ} {iStar : Fin k}
    (htop_strict : ∀ j : Fin k, j ≠ iStar → atomScore D G j < atomScore D G iStar)
    (hS : S.PosSemidef)
    (hker : ∀ v, S.mulVec v = 0 ↔ ∃ c : ℝ, v = c • D iStar)
    (hinterp : ∀ i : Fin k, D i ⬝ᵥ S.mulVec (D i) = atomScore D G iStar - atomScore D G i) :
    UniquelyRecoversTop D G ∧
    IsDualCertificate D G (atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - S) := by
  have hsmax : atomScore D G iStar = sMax D G := by
    haveI : Nonempty (Fin k) := ⟨iStar⟩
    unfold sMax
    refine le_antisymm (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) iStar) ?_
    refine ciSup_le fun j => ?_
    by_cases hj : j = iStar
    · subst hj; exact le_rfl
    · exact le_of_lt (htop_strict j hj)
  have huniq_idx : ∀ j : Fin k, atomScore D G j = sMax D G → j = iStar := by
    intro j hj
    by_contra hne
    linarith [htop_strict j hne]
  have hlin : ∀ B ∈ atomSpan D,
      frobInner G B - atomScore D G iStar * B.trace + frobInner S B = 0 := by
    intro B hB
    refine Submodule.span_induction
      (p := fun M _ => frobInner G M - atomScore D G iStar * M.trace + frobInner S M = 0)
      ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨i, rfl⟩
      rw [frobInner_rankOneMat, frobInner_rankOneMat, rankOneMat_trace,
        mem_unitSphere_iff.mp (hD i), mul_one, hinterp i]
      unfold atomScore
      ring
    · simp [frobInner]
    · intro x y _ _ hx hy
      rw [frobInner_add_right, Matrix.trace_add, frobInner_add_right]
      linarith
    · intro c x _ hx
      rw [frobInner_smul_right, Matrix.trace_smul, smul_eq_mul, frobInner_smul_right]
      calc c * frobInner G x - atomScore D G iStar * (c * x.trace) + c * frobInner S x
          = c * (frobInner G x - atomScore D G iStar * x.trace + frobInner S x) := by ring
        _ = 0 := by rw [hx, mul_zero]
  have huniq_max : IsUniqueMaximizer D G (rankOneMat (D iStar)) := by
    refine ⟨rankOneMat_mem_spectrahedron hD iStar, fun B hB hBne => ?_⟩
    have hrel := hlin B hB.1
    rw [hB.2.1, mul_one] at hrel
    have hSB_nn : 0 ≤ frobInner S B := frobInner_posSemidef_nonneg hS hB.2.2
    have hSB_pos : 0 < frobInner S B := by
      refine lt_of_le_of_ne hSB_nn fun h0 => ?_
      exact hBne (eq_rankOneMat_of_frobInner_zero (hD iStar) hS hker hB.2.2 hB.2.1 h0.symm)
    rw [frobInner_rankOneMat]
    change frobInner G B < atomScore D G iStar
    linarith
  have hT_cert : IsDualCertificate D G
      (atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - S) := by
    set T := atomScore D G iStar • (1 : Matrix (Fin p) (Fin p) ℝ) - S
    refine ⟨iStar, hsmax, ?_, ?_⟩
    · refine ⟨T - frobProj D (symPart G), ?_, ?_, by abel⟩
      · have hT_herm : T.IsHermitian :=
          (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hS.isHermitian
        exact hT_herm.sub (frobProj_isHermitian D (symPart G))
      · intro A hA
        have h1 := hlin A hA
        have hTA : frobInner T A = frobInner G A := by
          dsimp [T]
          rw [frobInner_sub_left, frobInner_smul_left, frobInner_one_left]
          linarith
        rw [frobInner_sub_left, hTA, frobProj_symPart, ← frobInner_sub_left]
        exact frobProj_orth_atomSpan D G hA
    · rw [← hsmax]
      refine ⟨?_, ?_⟩
      · intro v
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 v
        simp only [star_trivial] at hq
        dsimp [T]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linarith
      · intro v
        dsimp [T]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          sub_eq_self]
        exact hker v
  exact ⟨⟨iStar, hsmax, huniq_idx, huniq_max⟩, hT_cert⟩

/-! ## Lemma 2.2(b): two-stage slack construction -/

/-- **Lemma 2.2(b)**: given `I₊` with `iStar ∈ I₊`, a strictly top-scoring
    index `iStar` (`∀ j ≠ iStar, atomScore D G j < atomScore D G iStar`), dual
    vectors `b` satisfying `b_i · d_j = δ_{ij}` on `I₊`, an orthonormal matrix
    `Q` whose range is `V_top^⊥` (meaning `Qᵀ Q = 1`, `Qᵀ d_i = 0` for
    `i ∈ I₊`, and every `v` with `Qᵀ v = 0` lies in `span {d_i | i ∈ I₊}`),
    `γ > 0`, and `R_bulk ≻ 0` solving the bulk interpolation equations, the
    two-stage slack `S = S_top + γ Q R_bulk Qᵀ` supplies the three slack
    properties of Lemma 2.2(a) (`S.PosSemidef`, `ker S = ℝ d_{i*}`, and exact
    atom-gap interpolation). -/
theorem twoStageSlack_props {p k q : ℕ}
    {D : Fin k → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    {iStar : Fin k} (Ipos : Finset (Fin k)) (hiStar : iStar ∈ Ipos)
    (htop_strict : ∀ j : Fin k, j ≠ iStar → atomScore D G j < atomScore D G iStar)
    (b : Fin k → Fin p → ℝ)
    (hb_dual : ∀ i ∈ Ipos, ∀ j ∈ Ipos, b i ⬝ᵥ D j = if i = j then 1 else 0)
    (Q : Matrix (Fin p) (Fin q) ℝ)
    (hQ_orth : Qᵀ * Q = 1)
    (hQ_top : ∀ i ∈ Ipos, Qᵀ.mulVec (D i) = 0)
    (hQ_ker : ∀ v : Fin p → ℝ, Qᵀ.mulVec v = 0 →
      ∃ α : Fin k → ℝ, v = ∑ i ∈ Ipos, α i • D i)
    {γ : ℝ} (hγ : 0 < γ)
    {Rbulk : Matrix (Fin q) (Fin q) ℝ} (hR : Rbulk.PosDef)
    (hbulk_fit : ∀ j : Fin k, j ∉ Ipos →
      (Qᵀ.mulVec (D j)) ⬝ᵥ (γ • Rbulk).mulVec (Qᵀ.mulVec (D j)) =
        atomScore D G iStar - atomScore D G j -
          D j ⬝ᵥ (∑ i ∈ Ipos.erase iStar,
            (atomScore D G iStar - atomScore D G i) • rankOneMat (b i)).mulVec (D j)) :
    let Stop := ∑ i ∈ Ipos.erase iStar,
      (atomScore D G iStar - atomScore D G i) • rankOneMat (b i)
    let S := Stop + γ • (Q * Rbulk * Qᵀ)
    S.PosSemidef ∧
    (∀ v : Fin p → ℝ, S.mulVec v = 0 ↔ ∃ c : ℝ, v = c • D iStar) ∧
    (∀ i : Fin k, D i ⬝ᵥ S.mulVec (D i) = atomScore D G iStar - atomScore D G i) := by
  intro Stop S
  have hStop_quad : ∀ v : Fin p → ℝ,
      v ⬝ᵥ Stop.mulVec v =
        ∑ i ∈ Ipos.erase iStar, (atomScore D G iStar - atomScore D G i) * (b i ⬝ᵥ v) ^ 2 := by
    intro v
    dsimp [Stop]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [sq]
    simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have hStop_psd : Stop.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · dsimp [Stop]
      have hzero : (0 : Matrix (Fin p) (Fin p) ℝ).IsHermitian := Matrix.isHermitian_zero
      refine Finset.sum_induction _ (fun M : Matrix (Fin p) (Fin p) ℝ => M.IsHermitian) (fun _ _ hx hy => hx.add hy) hzero ?_
      intro i _
      exact (rankOneMat_isHermitian (b i)).smul (IsSelfAdjoint.all _)
    · intro v
      simp only [star_trivial]
      rw [hStop_quad]
      refine Finset.sum_nonneg fun i hi => ?_
      have hne : i ≠ iStar := (Finset.mem_erase.mp hi).1
      exact mul_nonneg (le_of_lt (sub_pos.mpr (htop_strict i hne))) (sq_nonneg _)
  have hSbulk_quad : ∀ v : Fin p → ℝ,
      v ⬝ᵥ (γ • (Q * Rbulk * Qᵀ)).mulVec v =
        (Qᵀ.mulVec v) ⬝ᵥ (γ • Rbulk).mulVec (Qᵀ.mulVec v) := by
    intro v
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Q,
      ← Matrix.mulVec_transpose Q v]
  have hSbulk_psd : (γ • (Q * Rbulk * Qᵀ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · have hRsym : Rbulkᵀ = Rbulk := by simpa [Matrix.IsHermitian] using hR.isHermitian
      have hsym : (Q * Rbulk * Qᵀ).IsHermitian := by
        show (Q * Rbulk * Qᵀ)ᴴ = Q * Rbulk * Qᵀ
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hRsym, Matrix.mul_assoc]
      exact hsym.smul (IsSelfAdjoint.all γ)
    · intro v
      simp only [star_trivial]
      rw [hSbulk_quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 (Qᵀ.mulVec v)
      simp only [star_trivial] at hq
      exact mul_nonneg (le_of_lt hγ) hq
  have hS_psd : S.PosSemidef := hStop_psd.add hSbulk_psd
  have hker : ∀ v : Fin p → ℝ, S.mulVec v = 0 ↔ ∃ c : ℝ, v = c • D iStar := by
    intro v
    constructor
    · intro hv
      have hq0 : v ⬝ᵥ S.mulVec v = 0 := by rw [hv, dotProduct_zero]
      have hq_split : v ⬝ᵥ S.mulVec v =
          v ⬝ᵥ Stop.mulVec v + v ⬝ᵥ (γ • (Q * Rbulk * Qᵀ)).mulVec v := by
        dsimp [S]
        rw [Matrix.add_mulVec, dotProduct_add]
      have h1_nn : 0 ≤ v ⬝ᵥ Stop.mulVec v := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hStop_psd).2 v
      have h2_nn : 0 ≤ v ⬝ᵥ (γ • (Q * Rbulk * Qᵀ)).mulVec v := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSbulk_psd).2 v
      have h1_zero : v ⬝ᵥ Stop.mulVec v = 0 := by linarith
      have h2_zero : v ⬝ᵥ (γ • (Q * Rbulk * Qᵀ)).mulVec v = 0 := by linarith
      have hQv : Qᵀ.mulVec v = 0 := by
        by_contra hne
        rw [hSbulk_quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h2_zero
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hne
        simp only [star_trivial] at hpos
        nlinarith
      obtain ⟨α, hα⟩ := hQ_ker v hQv
      rw [hStop_quad] at h1_zero
      have hterm_nn : ∀ i ∈ Ipos.erase iStar,
          0 ≤ (atomScore D G iStar - atomScore D G i) * (b i ⬝ᵥ v) ^ 2 := by
        intro i hi
        exact mul_nonneg (le_of_lt (sub_pos.mpr (htop_strict i (Finset.mem_erase.mp hi).1)))
          (sq_nonneg _)
      have hterm_0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h1_zero
      have hα_zero : ∀ i ∈ Ipos, i ≠ iStar → α i = 0 := by
        intro i hi hne
        have h0 := hterm_0 i (Finset.mem_erase.mpr ⟨hne, hi⟩)
        have hgap : 0 < atomScore D G iStar - atomScore D G i := sub_pos.mpr (htop_strict i hne)
        have hbv0 : b i ⬝ᵥ v = 0 := by
          rcases mul_eq_zero.mp h0 with h1 | h2
          · linarith
          · exact sq_eq_zero_iff.mp h2
        have hbv_eq : b i ⬝ᵥ v = α i := by
          rw [hα, dotProduct_sum]
          calc ∑ j ∈ Ipos, b i ⬝ᵥ (α j • D j)
              = ∑ j ∈ Ipos, α j * (b i ⬝ᵥ D j) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [dotProduct_smul, smul_eq_mul]
            _ = ∑ j ∈ Ipos, α j * (if i = j then 1 else 0) :=
                  Finset.sum_congr rfl fun j hj => by rw [hb_dual i hi j hj]
            _ = α i := by simp [hi]
        linarith
      refine ⟨α iStar, ?_⟩
      rw [hα]
      rw [Finset.sum_eq_single iStar]
      · intro j hj hne; rw [hα_zero j hj hne, zero_smul]
      · intro hni; exact absurd hiStar hni
    · rintro ⟨c, rfl⟩
      have hq0 : (c • D iStar) ⬝ᵥ S.mulVec (c • D iStar) = 0 := by
        dsimp [S]
        rw [Matrix.add_mulVec, dotProduct_add, hStop_quad, hSbulk_quad]
        have hQ0 : Qᵀ.mulVec (c • D iStar) = 0 := by
          rw [Matrix.mulVec_smul, hQ_top iStar hiStar, smul_zero]
        rw [hQ0, Matrix.mulVec_zero, dotProduct_zero, add_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : i ≠ iStar := (Finset.mem_erase.mp hi).1
        have hi_mem : i ∈ Ipos := (Finset.mem_erase.mp hi).2
        rw [dotProduct_smul, smul_eq_mul, hb_dual i hi_mem iStar hiStar, if_neg hne,
          mul_zero, zero_pow two_ne_zero, mul_zero]
      exact posSemidef_mulVec_eq_zero_of_quadForm_eq_zero hS_psd hq0
  have hinterp : ∀ i : Fin k, D i ⬝ᵥ S.mulVec (D i) = atomScore D G iStar - atomScore D G i := by
    intro i
    dsimp [S]
    rw [Matrix.add_mulVec, dotProduct_add, hSbulk_quad]
    by_cases hi : i ∈ Ipos
    · rw [hQ_top i hi, Matrix.mulVec_zero, dotProduct_zero, add_zero, hStop_quad]
      by_cases his : i = iStar
      · rw [his, sub_self]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ iStar := (Finset.mem_erase.mp hj).1
        rw [hb_dual j (Finset.mem_erase.mp hj).2 iStar hiStar, if_neg hne, zero_pow two_ne_zero,
          mul_zero]
      · rw [Finset.sum_eq_single i]
        · rw [hb_dual i hi i hi, if_pos rfl, one_pow, mul_one]
        · intro j hj hji
          rw [hb_dual j (Finset.mem_erase.mp hj).2 i hi, if_neg hji, zero_pow two_ne_zero, mul_zero]
        · intro hni
          exact absurd (Finset.mem_erase.mpr ⟨his, hi⟩) hni
    · rw [hbulk_fit i hi]
      ring
  exact ⟨hS_psd, hker, hinterp⟩

end OverICARecoveryThreshold
