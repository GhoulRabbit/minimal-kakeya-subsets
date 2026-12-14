# Minimal Kakeya subsets in the real plane

The public theorem [Kakeya.Yu42](KakeyaMain.lean) negates Liang Yu's [Problem 4.2](https://arxiv.org/pdf/2608.26628v2#page=8). A line is the whole graph x ↦ ax+b for real a and b. MeasurableSet uses the canonical Borel measurable space on ℝ × ℝ. The conclusion quantifies over arbitrary subsets. The input uses no vertical slope.

## Correspondence with version 2

- Theorem 1.1. [KakeyaMain.lean](KakeyaMain.lean) proves the order statement, a removable marked point in every Kakeya subset, the regularity and multiplicity statements, and the counterexample. Natural numbers in the development start at zero.
- Theorem 1.2, Lemma 2.1 and Theorem 2.2. [KakeyaPins.lean](KakeyaPins.lean) proves constrained minimality by Zorn's lemma. [KakeyaThreshold.lean](KakeyaThreshold.lean) confines all further deletions to the image of the ordered pairs of distinct exceptional slopes and proves the finite threshold. [KakeyaJoints.lean](KakeyaJoints.lean) gives both directions of the countable deletion certificate.
- Theorem 3.1. The instance parameter is any binary predicate on the naturals. [KakeyaStages.lean](KakeyaStages.lean) meets the countably many requirements using [KakeyaFill.lean](KakeyaFill.lean) and [KakeyaExclude.lean](KakeyaExclude.lean). [KakeyaRecognition.lean](KakeyaRecognition.lean) and [KakeyaCovers.lean](KakeyaCovers.lean) identify all full lines and all Kakeya subsets. [KakeyaTheorem.lean](KakeyaTheorem.lean) collects common open and closed enclosures and the equivalence with minimal covers. The formal statement gives openness and both Gδ tests for the regular sets. Density, full measure and local closedness of the ordinary line graph follow by the arguments in the text.
- Proposition 4.1. [KakeyaClique.lean](KakeyaClique.lean) specifies a fixed incidence relation. Tuple indices outside the displayed ranges give redundant rows containing all vertices. [KakeyaReduction.lean](KakeyaReduction.lean) proves both the exact list of minimal subsets and the equivalence with an infinite clique, simultaneously for every graph on the natural numbers.

The classification of pointclasses in Theorem 1.3, completeness and uniformization, topology of the solution space, the Cantor realization and its applications, forcing, and the additional direction are outside these formal proofs. See the [paper](../paper.pdf) for the mathematical arguments.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 153 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

