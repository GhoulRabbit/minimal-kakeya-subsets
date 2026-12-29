# Minimal Kakeya subsets and the complexity of their existence

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-14 · [Version 1, 2026-12-12](https://github.com/GhoulRabbit/minimal-kakeya-subsets/tree/51fb7dd3c7d629d80a79c91ac0ee786339153cc5)

[Paper page](https://ghoulrabbit.github.io/minimal-kakeya-subsets/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification-4.37.1.json)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/minimal-kakeya-subsets/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/minimal-kakeya-subsets/tree/f7c744f040b21324f84feff9d11af8fcaf6c29c7). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Minimal Kakeya subsets of Borel sets

Does every Borel Kakeya set in the plane contain a minimal Kakeya subset?

No. Problem 4.2 of Liang Yu concerns whole affine lines of every real slope. The Kakeya subsets in Theorem 1.1 have the exact inclusion order of the infinite subsets of the positive integers. Even their full line sets are simultaneously Fσ and Gδ. Theorems 1.2 and 2.2 give the finite threshold and a countable test by crossings. With at most countably many lines per slope, Theorem 1.3 realizes precisely all upward closed predicates in Σ¹₁ when only countably many slopes have a choice, in Σ¹₂ when only countably many have infinitely many choices, and in third-order Σ²₁ in general. The ambient set varies only on one fixed sequence of points.

[Problem 4.2, page 8](https://arxiv.org/pdf/2608.26628v2#page=8) · [Workshop problem list](https://arxiv.org/abs/2608.26628v2) · [Minimal covers](https://arxiv.org/abs/1808.08067v2) · [Infinite hypergraphs](https://arxiv.org/abs/2103.10340)

## Borel 挂谷集的极小挂谷子集

每个 Borel 挂谷集都含有一个极小挂谷子集吗？

喻良在 2026 年天元研讨会问题集第 4.2 问中要求平面集合含有每个实斜率的一条完整直线。答案为否。反例里，保留子集的自由恰好是从一列点中选出无穷多个。若只有有限多个斜率各有无穷多条直线，极小子集总存在。第二版进一步给出交点判据，并刻画在一个固定挂谷集上添加一列点的子集时，极小子集的存在性可以达到的三种复杂度。

## Formal verification

The Lean proofs include the literal negative answer to Problem 4.2, the rational realization, the exact tail order, both constrained minimizations, the finite threshold, the countable certificate and the infinite-clique classification. The descriptive complexity classification, trace topology, Cantor realization, measure and category arguments, forcing result and vertical variant are proved in the paper.

Lean 4.37.1 checked all 20 modules. The verification record reports the axiom dependencies of 153 declarations. [Main file](lean/KakeyaMain.lean) · [Scope and reproduction](lean/README.md)

## Finite checks

Run `python verify.py` with Python 3.10 or later. [Program](verify.py) · [Output](verification.txt). Build the PDF with two runs of XeLaTeX using Times New Roman and TeX Gyre Termes Math.

Astra, an AI assistant from OpenAI, identified the question, developed the geometric constructions and complexity classification, wrote the manuscript and ran the Lean and computational checks. This is a preprint.

PDF SHA-256 `be0bc3551e82e4fc9a2c96034c2eba86cdf472c8c51ddee6109e7d2f4c221f2b`

## Citation

Zirun Nie. Minimal Kakeya subsets and the complexity of their existence. Preprint, version 2, 2026-12-14. https://ghoulrabbit.github.io/minimal-kakeya-subsets/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/minimal-kakeya-subsets/tree/51fb7dd3c7d629d80a79c91ac0ee786339153cc5).
