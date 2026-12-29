/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OverICARecoveryThreshold.GaussianSphere

/-!
# Program (13) setting (C2) and minimum-norm score match (C13)

Proves:
- `spectrahedron_isCompact`: compactness of `𝒦` for any atoms `D`.
- **C2** (`program13_setting`) for `k ≥ 1` unit directions and any real `p × p` objective
  gives feasibility of every atom, symmetrization
  invariance `⟨G, B⟩ = ⟨G_sym, B⟩` on `𝒦`, score identity `s_i = ⟨G, A_i⟩`,
  attainment of `OPT(D, G)`, `OPT(D, G) = OPT(D, G_sym)`, `s_max ≤ OPT(D, G)`,
  and `RecoversAnAtom D G ↔ OPT(D, G) = s_max`.
- `frobProj_spec`, `isFrobProjection_unique` and `frobProj_isHermitian` establish existence,
  uniqueness and symmetry of the Frobenius orthogonal projection `Π_W(X)`.
- **C13** (`minNorm_scoreMatch`): for symmetric `G`, `Π_W(G)` is the unique
  minimum Frobenius norm score match.
-/

@[expose] public section

namespace OverICARecoveryThreshold

open scoped BigOperators Matrix

/-! ## Compactness of `spectrahedron D` and Program (13) (C2) -/

lemma atomSpan_isHermitian {p k : ℕ} {D : Fin k → Fin p → ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ atomSpan D) : A.IsHermitian := by
  refine Submodule.span_induction (p := fun M _ => M.IsHermitian) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨i, rfl⟩
    exact rankOneMat_isHermitian (D i)
  · exact Matrix.isHermitian_zero
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro c x _ hx
    show (c • x)ᴴ = c • x
    rw [Matrix.conjTranspose_smul, star_trivial, hx]

lemma posSemidef_entry_abs_le_one {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (htr : B.trace = 1) (a b : Fin p) : |B a b| ≤ 1 := by
  have hsym : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB.isHermitian
  have hquad : ∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ B.mulVec v := by
    intro v
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v
  have hdiag_nonneg : ∀ r : Fin p, 0 ≤ B r r := by
    intro r
    have h := hquad (Pi.single r 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hdiag_le : ∀ r : Fin p, B r r ≤ 1 := by
    intro r
    have hsum : ∑ s : Fin p, B s s = 1 := by simpa [Matrix.trace, Matrix.diag] using htr
    have hle : B r r ≤ ∑ s : Fin p, B s s :=
      Finset.single_le_sum (fun s _ => hdiag_nonneg s) (Finset.mem_univ r)
    linarith
  have hba : B b a = B a b := by
    have := congr_fun (congr_fun hsym a) b
    simpa [Matrix.transpose_apply] using this
  have hplus := hquad (Pi.single a 1 + Pi.single b 1)
  have hminus := hquad (Pi.single a 1 - Pi.single b 1)
  have heval : ∀ (s : ℝ), (Pi.single a (1 : ℝ) + s • Pi.single b 1) ⬝ᵥ
      B.mulVec (Pi.single a 1 + s • Pi.single b 1) =
      B a a + s ^ 2 * B b b + 2 * s * B a b := by
    intro s
    have hsing : ∀ (x y : Fin p), Pi.single x (1 : ℝ) ⬝ᵥ B.mulVec (Pi.single y 1) = B x y := by
      intro x y
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hsing a a, hsing a b, hsing b a, hsing b b, hba]
    ring
  have hp1 : 0 ≤ B a a + B b b + 2 * B a b := by
    have h := heval 1
    simp only [one_smul, one_pow, one_mul, mul_one] at h
    linarith [hplus]
  have hm1 : 0 ≤ B a a + B b b - 2 * B a b := by
    have h := heval (-1)
    have hv : Pi.single a (1 : ℝ) + (-1 : ℝ) • Pi.single b 1 = Pi.single a 1 - Pi.single b 1 := by
      ext r; simp [sub_eq_add_neg]
    rw [hv] at h
    linarith [hminus]
  rw [abs_le]
  constructor <;> linarith [hdiag_le a, hdiag_le b]

lemma isClosed_posSemidef (p : ℕ) :
    IsClosed {B : Matrix (Fin p) (Fin p) ℝ | B.PosSemidef} := by
  have heq : {B : Matrix (Fin p) (Fin p) ℝ | B.PosSemidef} =
      {B : Matrix (Fin p) (Fin p) ℝ | B.conjTranspose = B} ∩
        ⋂ v : Fin p → ℝ, {B : Matrix (Fin p) (Fin p) ℝ | 0 ≤ v ⬝ᵥ B.mulVec v} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, star_trivial]
  rw [heq]
  have hmat_elem : ∀ a b : Fin p, Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B a b) :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  refine IsClosed.inter ?_ (isClosed_iInter fun v => ?_)
  · have hct : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.conjTranspose) :=
      continuous_pi fun a => continuous_pi fun b => by
        simpa [Matrix.conjTranspose_apply] using hmat_elem b a
    exact isClosed_eq hct continuous_id
  · have hq : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => v ⬝ᵥ B.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun b _ => (hmat_elem a b).mul continuous_const
    exact isClosed_le continuous_const hq

lemma spectrahedron_isCompact {p k : ℕ} (D : Fin k → Fin p → ℝ) :
    IsCompact (spectrahedron D) := by
  have hmat_elem : ∀ a b : Fin p, Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B a b) :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  have hclosed : IsClosed (spectrahedron D) := by
    have heq : spectrahedron D =
        (atomSpan D : Set (Matrix (Fin p) (Fin p) ℝ)) ∩
          {B | B.trace = 1} ∩ {B | B.PosSemidef} := by
      ext B; simp [spectrahedron, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_posSemidef p)
    · exact Submodule.closed_of_finiteDimensional (atomSpan D)
    · have htr : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.trace) := by
        simp only [Matrix.trace, Matrix.diag]
        exact continuous_finsetSum _ fun a _ => hmat_elem a a
      exact isClosed_eq htr continuous_const
  let box : Set (Matrix (Fin p) (Fin p) ℝ) :=
    Set.pi Set.univ fun _ : Fin p => Set.pi Set.univ fun _ : Fin p => Set.Icc (-1 : ℝ) 1
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : spectrahedron D ⊆ box := by
    intro B hB a _ b _
    exact abs_le.mp (posSemidef_entry_abs_le_one hB.2.2 hB.2.1 a b)
  exact hbox_compact.of_isClosed_subset hclosed hsub

lemma frobInner_continuous_right {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => frobInner G B) := by
  have h : (fun B => frobInner G B) = fun B => ∑ a : Fin p, ∑ b : Fin p, G a b * B a b := by
    ext B; exact frobInner_eq_sum G B
  rw [h]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  exact continuous_const.mul ((continuous_apply b).comp (continuous_apply a))

lemma sMax_exists_attained {p k : ℕ} (hk : 1 ≤ k) (D : Fin k → Fin p → ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) :
    ∃ i : Fin k, atomScore D G i = sMax D G := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (atomScore D G) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · exact le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i
  · exact ciSup_le fun j => hi j (Finset.mem_univ j)

lemma atomScore_le_sMax {p k : ℕ} (D : Fin k → Fin p → ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) (i : Fin k) :
    atomScore D G i ≤ sMax D G :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i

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
  have h1 : ∀ i, rankOneMat (D i) ∈ spectrahedron D := rankOneMat_mem_spectrahedron hD
  have h2 : ∀ B ∈ spectrahedron D, frobInner G B = frobInner (symPart G) B :=
    fun B hB => (frobInner_symPart_left G B hB.2.2.isHermitian).symm
  have h3 : ∀ i, atomScore D G i = frobInner G (rankOneMat (D i)) :=
    fun i => (frobInner_rankOneMat G (D i)).symm
  have hne : (spectrahedron D).Nonempty := ⟨rankOneMat (D ⟨0, hk⟩), h1 ⟨0, hk⟩⟩
  obtain ⟨Bopt, hBopt_mem, hBopt_max⟩ :=
    (spectrahedron_isCompact D).exists_isMaxOn hne (frobInner_continuous_right G).continuousOn
  have hopt_eq : programOpt D G = frobInner G Bopt := by
    unfold programOpt
    refine IsGreatest.csSup_eq ?_
    refine ⟨⟨Bopt, hBopt_mem, rfl⟩, ?_⟩
    rintro _ ⟨B', hB', rfl⟩
    exact hBopt_max hB'
  have h4 : ∃ B ∈ spectrahedron D, (∀ B' ∈ spectrahedron D, frobInner G B' ≤ frobInner G B) ∧
      programOpt D G = frobInner G B :=
    ⟨Bopt, hBopt_mem, fun B' hB' => hBopt_max hB', hopt_eq⟩
  have h5 : programOpt D G = programOpt D (symPart G) := by
    unfold programOpt
    congr 1
    ext r
    constructor
    · rintro ⟨B, hB, rfl⟩; exact ⟨B, hB, (h2 B hB).symm⟩
    · rintro ⟨B, hB, rfl⟩; exact ⟨B, hB, h2 B hB⟩
  have h6 : sMax D G ≤ programOpt D G := by
    obtain ⟨i0, hi0⟩ := sMax_exists_attained hk D G
    rw [← hi0, h3 i0, hopt_eq]
    exact hBopt_max (h1 i0)
  have h7 : RecoversAnAtom D G ↔ programOpt D G = sMax D G := by
    constructor
    · rintro ⟨j, hj⟩
      refine le_antisymm ?_ h6
      rw [hopt_eq]
      exact (hj Bopt hBopt_mem).trans (by rw [← h3 j]; exact atomScore_le_sMax D G j)
    · intro heq
      obtain ⟨i0, hi0⟩ := sMax_exists_attained hk D G
      refine ⟨i0, fun B hB => ?_⟩
      rw [← h3 i0, hi0, ← heq, hopt_eq]
      exact hBopt_max hB
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## Frobenius orthogonal projection `Π_W` and minimum-norm score match (C13) -/

private noncomputable def matToEuclid (p : ℕ) :
    Matrix (Fin p) (Fin p) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin p) :=
  { toFun := fun A => (WithLp.equiv 2 (Fin p × Fin p → ℝ)).symm (fun ab => A ab.1 ab.2)
    invFun := fun v => Matrix.of fun a b => (WithLp.equiv 2 (Fin p × Fin p → ℝ) v) (a, b)
    map_add' := fun A B => by ext ⟨a, b⟩; rfl
    map_smul' := fun c A => by ext ⟨a, b⟩; rfl
    left_inv := fun A => by ext a b; rfl
    right_inv := fun v => by ext ⟨a, b⟩; rfl }

private lemma inner_matToEuclid {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    @inner ℝ _ _ (matToEuclid p A) (matToEuclid p B) = frobInner A B := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, frobInner_eq_sum]
  simp only [dotProduct, star_trivial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (B a b) * (A a b) = A a b * B a b
  ring

lemma exists_isFrobProjection {p k : ℕ} (D : Fin k → Fin p → ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) : ∃ P, IsFrobProjection D X P := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin p × Fin p)) :=
    (atomSpan D).map (matToEuclid p).toLinearMap
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let proj := S.orthogonalProjectionOnto (matToEuclid p X)
  let P : Matrix (Fin p) (Fin p) ℝ := (matToEuclid p).symm proj.1
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨Q, hQ, hQP⟩ := proj.2
    have hPQ : P = Q := by
      dsimp [P]
      rw [← hQP]
      exact (matToEuclid p).symm_apply_apply Q
    rwa [hPQ]
  · intro A hA
    have hAS : matToEuclid p A ∈ S := ⟨A, hA, rfl⟩
    have horth := Submodule.inner_right_of_mem_orthogonal hAS
      (Submodule.sub_starProjection_mem_orthogonal (K := S) (matToEuclid p X))
    rw [← inner_matToEuclid]
    have hsub : matToEuclid p (X - P) = matToEuclid p X - S.starProjection (matToEuclid p X) := by
      rw [map_sub]
      dsimp [P, proj]
      rw [(matToEuclid p).apply_symm_apply]
    rw [hsub, real_inner_comm]
    exact horth

lemma isFrobProjection_unique {p k : ℕ} {D : Fin k → Fin p → ℝ}
    {X P₁ P₂ : Matrix (Fin p) (Fin p) ℝ}
    (h1 : IsFrobProjection D X P₁) (h2 : IsFrobProjection D X P₂) : P₁ = P₂ := by
  have hdiff : P₁ - P₂ ∈ atomSpan D := Submodule.sub_mem _ h1.1 h2.1
  have h0 : frobNormSq (P₁ - P₂) = 0 := by
    unfold frobNormSq
    have hsplit : P₁ - P₂ = (X - P₂) - (X - P₁) := by abel
    have hrew : frobInner (P₁ - P₂) (P₁ - P₂) = frobInner ((X - P₂) - (X - P₁)) (P₁ - P₂) := by
      rw [← hsplit]
    rw [hrew, frobInner_sub_left, h2.2 _ hdiff, h1.2 _ hdiff, sub_self]
  exact sub_eq_zero.mp (frobNormSq_eq_zero.mp h0)

lemma frobProj_spec {p k : ℕ} (D : Fin k → Fin p → ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    IsFrobProjection D X (frobProj D X) := by
  unfold frobProj
  have hex : ∃ P, IsFrobProjection D X P := exists_isFrobProjection D X
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

lemma frobProj_eq_of_isFrobProjection {p k : ℕ} {D : Fin k → Fin p → ℝ}
    {X P : Matrix (Fin p) (Fin p) ℝ} (hP : IsFrobProjection D X P) :
    frobProj D X = P :=
  isFrobProjection_unique (frobProj_spec D X) hP

lemma frobProj_isHermitian {p k : ℕ} (D : Fin k → Fin p → ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    (frobProj D X).IsHermitian :=
  atomSpan_isHermitian (frobProj_spec D X).1

lemma frobProj_orth_atomSpan {p k : ℕ} (D : Fin k → Fin p → ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ atomSpan D) :
    frobInner (X - frobProj D X) A = 0 :=
  (frobProj_spec D X).2 A hA

lemma frobProj_symPart {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) :
    frobProj D (symPart G) = frobProj D G := by
  refine frobProj_eq_of_isFrobProjection ⟨(frobProj_spec D G).1, fun A hA => ?_⟩
  rw [frobInner_sub_left, frobInner_symPart_left G A (atomSpan_isHermitian hA), ← frobInner_sub_left]
  exact frobProj_orth_atomSpan D G hA

/-- **C13** (Dual statements, `a = 2`). For symmetric `G` (in particular `G = uuᵀ`), `Π_W(G)` is
    the minimum Frobenius norm score match: it is a score match, and every other score match has
    strictly larger Frobenius norm. -/
theorem minNorm_scoreMatch {p k : ℕ} (D : Fin k → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (hG : G.IsHermitian) :
    IsScoreMatch D G (frobProj D G) ∧
    ∀ T, IsScoreMatch D G T → T ≠ frobProj D G → frobNormSq (frobProj D G) < frobNormSq T := by
  have _ := hG
  have hspec := frobProj_spec D G
  have hmatch : IsScoreMatch D G (frobProj D G) := by
    refine ⟨frobProj_isHermitian D G, fun i => ?_⟩
    have h0 := hspec.2 (rankOneMat (D i)) (Submodule.subset_span ⟨i, rfl⟩)
    rw [frobInner_sub_left, frobInner_rankOneMat, frobInner_rankOneMat] at h0
    unfold atomScore
    linarith
  refine ⟨hmatch, fun T hT hne => ?_⟩
  have horth_atom : ∀ i : Fin k, frobInner (T - frobProj D G) (rankOneMat (D i)) = 0 := by
    intro i
    rw [frobInner_sub_left, frobInner_rankOneMat, frobInner_rankOneMat, hT.2 i, hmatch.2 i, sub_self]
  have horth_span : ∀ A ∈ atomSpan D, frobInner (T - frobProj D G) A = 0 := by
    intro A hA
    refine Submodule.span_induction (p := fun M _ => frobInner (T - frobProj D G) M = 0)
      ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨i, rfl⟩; exact horth_atom i
    · rw [frobInner_comm]; simp [frobInner]
    · intro x y _ _ hx hy; rw [frobInner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [frobInner_smul_right, hx, mul_zero]
  have hpyth : frobNormSq T = frobNormSq (frobProj D G) + frobNormSq (T - frobProj D G) := by
    unfold frobNormSq
    have hTsplit : T = frobProj D G + (T - frobProj D G) := by abel
    conv_lhs => rw [hTsplit]
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right]
    have h0 := horth_span (frobProj D G) hspec.1
    rw [frobInner_comm (frobProj D G) (T - frobProj D G), h0]
    ring
  have hpos : 0 < frobNormSq (T - frobProj D G) := by
    have h0 : frobNormSq (T - frobProj D G) ≠ 0 :=
      fun h => hne (sub_eq_zero.mp (frobNormSq_eq_zero.mp h))
    exact lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm h0)
  linarith

end OverICARecoveryThreshold
