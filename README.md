# Repeated orthonormal bases minimize p-frame energies

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 6 pages)](paper/energy.pdf) · [LaTeX source](paper/energy.tex) · [Lean proof](lean/README.md)

How should one place N unit vectors in d dimensions so that the sum of |⟨xᵢ, xⱼ⟩|^p over all i, j is as small as possible?

**Theorem.** Let N = kd + m with k ≥ 1 and 0 ≤ m < d, and let 0 < p ≤ 2k/(k + 1). For real or complex unit vectors the minimum is m(k + 1)² + (d − m)k².
It is attained only by an orthonormal basis, repeated as evenly as possible: m of its vectors are taken k + 1 times and the others k times, up to factors of absolute value one.

In particular this holds for p = 1 and all N ≥ d, which was [asked on MathOverflow](https://mathoverflow.net/q/272692) in 2017. The proof is elementary and takes one page.

**This theorem is not new.** It was first posted by Adrián Vázquez Velasco on December 12, 2026 ([note r045](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/a0afc4cb6/results/analysis-probability-and-optimization/r045-balanced-repetitions-and-frame-energies/PROOF.md)), in the same range of p, with the same cases of equality, also for matrices, and with essentially the same proof. The note also bounds the end of the range from both sides, and treats regular simplices and equiangular tight frames. Lluis Eriksson posted another proof, with the cases of equality, on December 20, 2026 ([working paper](https://airr.science/papers/ARR-2026-7QCCAGWWGY8PFT5E/versions/v1/)). For p = 1 it also has a stability estimate, and the bound for all matrices of rank at most d with ones on the diagonal, without a condition on the size of the entries. We found both only after the first versions of this paper were public. What this repository adds is a formal proof in Lean.

**Other known cases.** For all N ≥ d the statement was known if p is sufficiently small, depending on N and d: by a deduction from work of Lim and McCann ([arXiv:2007.08698](https://arxiv.org/abs/2007.08698), [arXiv:2007.13052](https://arxiv.org/abs/2007.13052)), and with an explicit bound by [mxym](https://github.com/mxym/math/blob/a883a03d70/research/shifted-small-power-simplex-etf/PROOF.md) (November 18, 2026, real vectors). Also known were: the case that d divides N, for p < 2 (Ehler and Okoudjou, [arXiv:1101.0140](https://arxiv.org/abs/1101.0140));
for N < 2d the case p = 1, and bounds for some larger p (Glazyrin and Park, [arXiv:1901.06096](https://arxiv.org/abs/1901.06096); Park, [arXiv:1902.09443](https://arxiv.org/abs/1902.09443)); and the case N = d + 1 completely (Xu and Xu, [arXiv:1907.10861](https://arxiv.org/abs/1907.10861)).
In the plane the range p ≤ log 3 / log 2 (Ben-Av, Chen, Goldberger, Kang and Okoudjou, [2024](https://par.nsf.gov/servlets/purl/10599362)), which is larger than the range here for k ≤ 3, and for N = 2k + 1 the range p < 2 − 8/N (mikkolaaks0, [in Lean, December 10, 2026](https://github.com/lefttosolve2/open-math-agents/pull/247596)), where ours is p ≤ 2 − 4/(N + 1). The paper gives the full account.
For d = 2 and p = 1 there is a proof by F. Petrov in an answer to the MathOverflow question. One of the two steps of our proof is contained in the proof of a lemma of Glazyrin and Park, and so is the other one for k = 1 and p = 1.

**What is open.** Park, and then Glazyrin and Park, conjectured that repeated bases are optimal exactly up to an exponent that depends only on k and tends to 2. The theorem, and with it the note of December 12, proves in all dimensions that the range tends to (0, 2). The exact end of the range is open, except in special cases, and so is its independence of d and m.

**What is formal.** Lean proves the theorem with all cases of equality, for real and for complex vectors, and the same lower bound for matrices of rank at most d with ones on the diagonal and entries of absolute value at most one. It also proves Corollary 1.2: for 0 < m < d there is an exact end p₀ of the range, with 2k/(k + 1) ≤ p₀ < 2. The statements are in [Statement.lean](lean/FrameEnergy/Statement.lean) and [TransitionStatement.lean](lean/FrameEnergy/TransitionStatement.lean), without proofs.

| Result in the paper | Lean theorem |
|---|---|
| Theorem 1.1 | `realTheorem`, `vectorTheorem` |
| The case p = 1, real vectors, bound only | `firstPowerTheorem` |
| Corollary 1.2, the end of the range | `realTransitionTheorem`, `vectorTransitionTheorem` |
| Theorem 3.1, the bound for matrices | `matrixTheorem`, `posSemidefTheorem` |

The remarks on quaternions and on larger p are not formal. More on the proof and how to check it: [lean/README.md](lean/README.md).

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE).
