# Minimal Kakeya subsets in the real plane

The public theorem [Kakeya.Yu42](KakeyaMain.lean) negates Liang Yu's [Problem 4.2](https://arxiv.org/pdf/2608.26628v2#page=8). A line is the whole graph x ↦ ax+b for real a and b. MeasurableSet uses the canonical Borel measurable space on ℝ × ℝ. The conclusion quantifies over arbitrary subsets. The input uses no vertical slope.

## Correspondence with version 2

- Theorem 1.1. [KakeyaMain.lean](KakeyaMain.lean) proves the order statement, a removable marked point in every Kakeya subset, the regularity and multiplicity statements, and the counterexample. Natural numbers in the development start at zero.
- Theorem 1.2, Lemma 2.1 and Theorem 2.2. [KakeyaPins.lean](KakeyaPins.lean) proves constrained minimality by Zorn's lemma. [KakeyaThreshold.lean](KakeyaThreshold.lean) confines all further deletions to the image of the ordered pairs of distinct exceptional slopes and proves the finite threshold. [KakeyaJoints.lean](KakeyaJoints.lean) gives both directions of the countable deletion certificate.
- Theorem 3.1. The instance parameter is any binary predicate on the naturals. [KakeyaStages.lean](KakeyaStages.lean) meets the countably many requirements using [KakeyaFill.lean](KakeyaFill.lean) and [KakeyaExclude.lean](KakeyaExclude.lean). [KakeyaRecognition.lean](KakeyaRecognition.lean) and [KakeyaCovers.lean](KakeyaCovers.lean) identify all full lines and all Kakeya subsets. [KakeyaTheorem.lean](KakeyaTheorem.lean) collects common open and closed enclosures and the equivalence with minimal covers. The formal statement gives openness and both Gδ tests for the regular sets. Density, full measure and local closedness of the ordinary line graph follow by the arguments in the text.
- Proposition 4.1. [KakeyaClique.lean](KakeyaClique.lean) specifies a fixed incidence relation. Tuple indices outside the displayed ranges give redundant rows containing all vertices. [KakeyaReduction.lean](KakeyaReduction.lean) proves both the exact list of minimal subsets and the equivalence with an infinite clique, simultaneously for every graph on the natural numbers.

The classification of pointclasses in Theorem 1.3, completeness and uniformization, topology of the solution space, the Cantor realization and its applications, forcing, and the additional direction are outside these formal proofs. See the [paper](../paper.pdf) for the mathematical arguments.

## Lean 4.37.1

20 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following declaration now depends on `Classical.choice`.

* `Kakeya.vx_ne`

152 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/minimal-kakeya-subsets/tree/f7c744f040b21324f84feff9d11af8fcaf6c29c7).
