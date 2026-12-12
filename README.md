# Minimal Kakeya subsets and the complexity of their existence

Zirun Nie · Qiuzhen College, Tsinghua University · 12 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/minimal-kakeya-subsets/) · [TeX source](paper.tex)

## Does every Borel Kakeya set contain a minimal Kakeya subset?

No. A planar set that is both Fσ and Gδ contains a whole affine line of every real slope, yet every Kakeya subset still has a point one can remove. Its Kakeya subsets have exactly the inclusion order of the infinite subsets of the positive integers. The vertical direction can be included as well.

The construction realizes vertex covers of arbitrary Δ⁰₂ incidence relations on Cantor spaces by Kakeya subsets. Both the point set and its full line relation remain Δ⁰₂. With finitely many lines per slope a minimal subset always exists, although two choices already suffice to rule out every Borel minimal subset.

For Fσ codes, existence of an arbitrary minimal Kakeya subset is Σ²₁-complete under continuous reductions. Here Σ²₁ allows an initial existential quantifier over sets of reals followed by number and real quantifiers. Hardness already holds with countably many lines per slope. A single fixed Borel code can have a minimal Kakeya subset exactly when the continuum hypothesis holds.

## 每个 Borel 挂谷集都包含极小挂谷子集吗？

答案是否定的。这里要求每个实斜率上都有一条完整直线。反例同时是可数个闭集的并和可数个开集的交，所有挂谷子集恰好对应于正整数的无限子集。把竖直方向也列为要求时结论照旧。每个斜率仅有有限条可选直线时，极小子集一定存在，但即使每个斜率最多两条，所有极小子集也可能都在 Borel 类之外。文中还构造了一个固定的例子，它有极小挂谷子集当且仅当连续统假设成立。

## Relation to earlier work

Liang Yu asks the question in Problem 4.2 of the Tianyuan workshop list, which also credits Yinghe Peng with a counterexample in the surrounding discussion. The new construction controls both Borel descriptions and every full line in the set. The obstruction from nested tails is classical in the dual theory of hypergraph covers. The fixed-code example uses the countable-section characterization of the continuum hypothesis due to Sierpiński. The problem concerns inclusion of point sets and requires full lines. The paper makes no claim about the dimension conjecture for sets containing unit segments.

[Yu, Problem 4.2](https://arxiv.org/pdf/2608.26628v2#page=8) · [Banakh and van der Zypen](https://arxiv.org/abs/1808.08067v2) · [Csernák and Soukup](https://arxiv.org/abs/2103.10340) · [Mycielski](https://doi.org/10.4064/fm-55-2-139-147) · [Sierpiński](https://doi.org/10.4064/fm-5-1-177-187) · [Kechris](https://doi.org/10.1007/978-1-4612-4190-4)

## Verification and scope

The tests compare 48,139 pairs of rational expressions for intersections, check anchor and axis identities, exhaust 3,746 finite incidence matrices and test 4,096 signed clause systems. The proof for infinite sets and the coding argument are in the paper.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, a GPT-6-family assistant in OpenAI Codex, devised the construction, developed the proofs, checked the sources and wrote the paper and verification program. This is a preprint without independent peer review or formal verification.

PDF SHA-256 `c08e8c915e771b526d766c78d642c5fccff7e7c0943a7fecd10144baa1c87fa1`.

## Citation

Zirun Nie. Minimal Kakeya subsets and the complexity of their existence. Preprint, version 1.0, 12 December 2026. https://ghoulrabbit.github.io/minimal-kakeya-subsets/
