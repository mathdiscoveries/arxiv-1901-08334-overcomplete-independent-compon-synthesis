# Recovery threshold orders for OverICA

For population Program (13) of Podosinnikova et al. (`arXiv:1901.08334v1`), take $k$ independent uniform directions on $S^{p-1}$ with $p\ge 2$. Independently of these directions, draw $G$ with i.i.d. standard Gaussian entries ($a=1$) or set $G=uu^\top$ with $u$ uniform on the same sphere ($a=2$). Under either law this pure-kernel Lean 4 formalization refutes the quadratic recovery conjecture in both forms, $k\le p^2/4$ and $k<p^2/4$. The threshold orders are $\Theta(p\log p)$ for $a=1$ and $\Theta(p(\log p)^2)$ for $a=2$.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Compared Theorems (`C1`–`C15`)

All 15 compared theorems declared in `Challenge.lean` (which intentionally holds Palomar Comparator `sorry` placeholders) are proved unconditionally in `Solution.lean` and the `OverICARecoveryThreshold` library with zero `sorry` placeholders in `Solution.lean` and the library, zero `native_decide`, zero external hypotheses, and only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). `OverICARecoveryThreshold/Verify.lean` runs explicitly listed `#print axioms` queries across the library theorems and lemmas.

| Claim | Lean theorem (`OverICARecoveryThreshold.*`) | Summary |
|---|---|---|
| C1 | `atoms_linearIndependent_ae` | For $p \ge 2$ and $1 \le k \le p(p+1)/2$, $k$ independent uniform unit directions $d_i$ give linearly independent matrices $d_i d_i^\top$ almost surely. |
| C2 | `program13_setting` | For $k \ge 1$ unit directions and any real $p \times p$ objective, the atoms are feasible, symmetrization preserves the objective on the feasible set, the optimum is attained and at least $s_{\max}$, and recovery allowing ties is equivalent to $\operatorname{OPT}=s_{\max}$. |
| C3 | `part1_unique_recovery` | Part 1: uniform unique top-atom recovery $\inf_{p < k \le 10^{-5} p (\log p)^a} U_a(p, k) \to 1$ as $p \to \infty$ (with nonempty range for $p \ge p_0(a)$). |
| C4 | `finite_simplex_case` | For $p\ge 2$ and $1\le k\le p$, with independent uniform unit directions, $\mathcal K$ is almost surely the atom simplex and $U_a(p,k)=1$ under either independent objective law. |
| C5 | `boundary_k_eq_p_add_one` | For every $p \ge 2$ at $k = p + 1$, $R_a(p, p + 1) < 1$ under either law. |
| C6 | `part2_failure` | Part 2: for $p \ge 2^{64}$ and $2^{44} p (\log p)^a \le k \le p(p+1)/2$, a strictly positive definite feasible $B \succ 0$ beats $s_{\max}$ with probability $\ge 1 - 1/p$ and $R_a(p, k) \le 1/p$. |
| C7 | `corollary1_quadratic_regime` | For every $0 < \alpha < 1/2$, $R_a(p, \lfloor \alpha p^2 \rfloor) \le 1/p$ eventually; failure probability $\ge 1 - 2^{-m}$ at $p = 2^m$, $k = p^2/8$ ($m \ge 64$); refutes both $k \le p^2/4$ and $k < p^2/4$. |
| C8 | `corollary2_threshold_orders` | Two-sided threshold orders $p \log p$ and $p (\log p)^2$ with constants $10^{-5}$ and $2^{44}$, and exact comparison against the $(2 - \varepsilon) p \log p$ benchmark of Theorem 2.1 of `arXiv:1901.08334v1`. |
| C9 | `corollary3_separation` | For $\log p \ge C_1/c_2 + 1$, $[C_1 p \log p, c_2 p (\log p)^2]$ contains an integer and separates Gaussian failure ($R_1 \le 1/p$) from rank-one unique recovery ($U_2 \to 1$). |
| C10 | `dual_certificate_exists` | Under either sampling law above, along integer sequences $k=k(p)$ eventually satisfying $p<k\le 10^{-5}p(\log p)^a$, a dual certificate $T=\Pi_W(G_{\mathrm{sym}})+Y$ with symmetric $Y\in W^\perp$, top eigenvalue $s_{\max}$ and eigenspace $\mathbb R d_{i^*}$ for a top index $i^*$ exists with probability tending to one. For $a=1$ the choice can be measurable. |
| C11 | `dual_gaussian_gap_ratio` | For $p<k$ eventually in the Gaussian recovery range, the Gaussian gap ratio $\Delta^2 / (\sigma^2 \cdot 2 \log k) \to 1$ in probability. |
| C12 | `dual_rankOne_estimates` | Along sequences eventually satisfying $p < k \le 10^{-5} p (\log p)^2$, the rank-one projection estimate $p u^\top \Pi_W(u u^\top) u = 2k/p + k/(p+k) + o_{\Pr}(1)$ and a measurable matrix $T(D,u)$ that is a dual certificate with probability tending to one and satisfies $u^\top T u = o_{\Pr}((\log p)/p)$. |
| C13 | `minNorm_scoreMatch` | For symmetric $G$, $\Pi_W(G)$ is the unique minimum Frobenius norm score match. |
| C14 | `dual_rankOne_projection_fails` | For $\varepsilon > 0$ and $(1 + \varepsilon) p \log p \le k \le 10^{-5} p (\log p)^2$, $\lambda_{\max}(\Pi_W(u u^\top)) > s_{\max}$ with probability tending to $1$. |
| C15 | `example_p5_k6` | Exact deterministic non-recovery witness at $p = 5$, $k = 6 < 25/4$ with $\langle G, B \rangle = 29/125 > 1/5 = s_{\max}$. |

## Building and Checking

Requires Lean 4 (`v4.35.0`, see `lean-toolchain`) and Mathlib (`v4.35.0`):

```sh
lake build
lake env lean OverICARecoveryThreshold/Verify.lean
lake env lean OverICARecoveryThreshold/Sanity.lean
```

## Prior Work

- Anastasia Podosinnikova, Amelia Perry, Alexander S. Wein, Francis Bach, Alexandre d'Aspremont, and David Sontag, *Overcomplete Independent Component Analysis via SDP*, AISTATS 2019 (PMLR 89:2583–2592), [arXiv:1901.08334v1](https://arxiv.org/abs/1901.08334).
- Aaron Potechin, Paxton Turner, Prayaag Venkat, and Alexander S. Wein, *Near-optimal fitting of ellipsoids to random points*, COLT 2023, [arXiv:2208.09493v4](https://arxiv.org/abs/2208.09493).
- Jun-Ting Hsieh, Pravesh K. Kothari, Aaron Potechin, and Jeff Xu, *Ellipsoid Fitting Up to a Constant*, [arXiv:2307.05954v1](https://arxiv.org/abs/2307.05954).
- Madhur Tulsiani and June Wu, *Ellipsoid fitting up to constant via empirical covariance estimation*, [arXiv:2307.10941v2](https://arxiv.org/abs/2307.10941).
- Theodor Misiakiewicz and Garrett G. Wen, *The sharp SAT/UNSAT phase transition in random ellipsoid fitting*, [arXiv:2608.10184v1](https://arxiv.org/abs/2608.10184).
- Kexin Wang and Anna Seigal, *Identifiability of overcomplete independent component analysis*, [arXiv:2401.14709v1](https://arxiv.org/abs/2401.14709).
- Wenjun Xiao, Yinghao Fang, Hanxin Chen, Sihan Jia, Vince D. Calhoun, and Yuda Bi, *Identifiable but Hard to Estimate: Rotation in Equally Spaced Overcomplete ICA*, [arXiv:2611.11852v1](https://arxiv.org/abs/2611.11852).

## License

Apache-2.0 (see `LICENSE`).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
