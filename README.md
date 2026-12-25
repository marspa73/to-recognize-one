# To recognize one, we must count to two.

Marek Španěl · 24 December 2026

[Paper](To-Recognize-One.pdf) · [Lean proof](ToRecognizeOne.lean) · [LaTeX source](To-Recognize-One.tex) · [Verification](audit/README.md)

Can multiplication alone tell whether a multiset contains exactly one occurrence?

Take any nonempty set with a binary operation. Multiply two nonempty finite multisets by multiplying all pairs of occurrences and capping each resulting multiplicity at a positive integer *k*. Two is the least cap for which a single parameter-free first-order formula recognises the singletons in every such structure.

## Results

One formula of quantifier rank five works for all *k* ≥ 2. Rank four suffices under left or right cancellation or if some row or column has finite range. This includes every finite base. Rank three suffices in the presence of a left or right identity. These are upper bounds. Associativity is not required.

An isomorphism determines the cap. At caps of at least two, the given isomorphism restricts to an isomorphism of the original magmas.

On the semigroup {0, b, c} with *cc* = *c* and all other products zero, the least quantifier rank and the least total number of quantifiers can differ.

| Caps covered by one formula | Least rank | Fewest quantifiers |
| --- | ---: | ---: |
| 2 and 3, separately or together | 2 | 2 |
| Any one fixed cap ≥ 4 | 1 | 1 |
| 4 and 5 together | 1 | 2 |
| All caps ≥ 4 together | 1 | 2 |

At cap one, an automorphism interchanges {b} and {0, b}. On the seven-element commutative monoid constructed in the paper, both minima are two for caps two and three, separately and together.

## Check the proof

The [single Lean file](ToRecognizeOne.lean) is also embedded in the PDF. The [permanent link to this proof](https://github.com/marspa73/to-recognize-one/blob/ae5136c1495b684f5b1edaa25f1d43925af7fe42/ToRecognizeOne.lean) points to the exact source checked here. It imports only Lean's standard `Init` module. With Lean 4.19.0, run

```sh
lean -j1 -t0 -DwarningAsError=true ToRecognizeOne.lean
```

The main declarations are `ToRecognizeOne.recognition`, `rankFour`, `three`, `recovery`, `exactRank`, `quantifiers` and `seven` in the same namespace. The finite certificates are checked by the Lean kernel. The full check can take several minutes.

For a second check of the statements and the PDF attachment, follow the [verification guide](audit/README.md). A [recorded run](audit/replay.log) and [SHA-256 checksums](SHA256SUMS) are included.

## References

- S. M. Dudakov, [Problems of algorithmic decidability and axiomatizability of finite subset algebra for binary operations](https://doi.org/10.4213/im9579e), *Izvestiya: Mathematics* **89** (2025), 221–241, Lemma 16.
- L. Li, S. Tringali and C. Wang, [On the isomorphism problem for finite power semigroups](https://arxiv.org/abs/2612.29842v1), §4.

The manuscript is a preprint in preparation. Its reserved DOI is [10.5281/zenodo.25613490](https://doi.org/10.5281/zenodo.25613490). The DOI will be registered on publication.
