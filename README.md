# To recognize one, we must count to two.

Marek Španěl · 24 December 2026

[Paper](To-Recognize-One.pdf) · [Lean proof](ToRecognizeOne.lean) · [LaTeX source](To-Recognize-One.tex) · [Verification](audit/README.md) · [Index](index.json)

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

## From the page to the proof

The first column of links leads into the proof attached to the PDF. The second leads to the separate checks. Both point to the exact sources used for this draft.

| Claim | Proof | Check |
| --- | --- | --- |
| Capped convolution | [`H3.Convolution.coefficient`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L3000-L3021) | [`PaperAudit.bridge`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/Paper.lean#L103-L111) |
| Ranks 5, 4 and 3 | [`recognition`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L5056-L5064), [`rankFour`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L5129-L5151), [`three`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L7599-L7606) | [`Printed.bounds`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/Printed.lean#L96-L109) |
| Recovery of the cap and the base | [`recovery`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L5068-L5082) | [`PaperAudit.recovery`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/Paper.lean#L153-L188) |
| Three elements, both minima | [`quantifiers`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L6342-L6348) | [`Printed.threeLetters`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/Printed.lean#L133-L149) |
| The displayed formula | [`Economy.printed`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L6316-L6332) | [`QuantifierAudit.display`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/QuantifierAudit.lean#L78-L84) |
| Seven elements, both minima | [`seven`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L7620-L7646) | [`TableAudit.table`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/TableAudit.lean#L35-L44), [`Printed.sevenLetters`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/Printed.lean#L151-L166) |
| The swap at cap one | [`RankJump.iso`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/ToRecognizeOne.lean#L4897-L4928) | [`Exact.exactRanks`](https://github.com/marspa73/to-recognize-one/blob/25571995b4c9bdbd122cfd94d8e2117b25fa9ca3/audit/Exact.lean#L80-L105) |

The [index](index.json) maps the LaTeX lines to fully qualified Lean names. Each entry gives the file and line range. Follow `uses` to the next indexed dependencies in the elaborated statement or proof. Entries with an axiom report also list the axioms used.

## Check the proof

The [single Lean file](ToRecognizeOne.lean) is also embedded in the PDF. The [permanent link to this proof](https://github.com/marspa73/to-recognize-one/blob/ae5136c1495b684f5b1edaa25f1d43925af7fe42/ToRecognizeOne.lean) points to the exact source checked here. It imports only Lean's standard `Init` module. With Lean 4.19.0, run

```sh
lean -j1 -t0 -DwarningAsError=true ToRecognizeOne.lean
```

The finite certificates are checked by the Lean kernel. The full check can take several minutes.

For a second check of the statements and the PDF attachment, follow the [verification guide](audit/README.md). A [recorded run](audit/replay.log) and [SHA-256 checksums](SHA256SUMS) are included.

## Licences

The paper and its LaTeX source are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0). The [MIT License](LICENSE-MIT) covers the Lean proof, including the copy embedded in the PDF, the supplementary Lean files and the Python scripts.

## References

- S. M. Dudakov, [Problems of algorithmic decidability and axiomatizability of finite subset algebra for binary operations](https://doi.org/10.4213/im9579e), *Izvestiya: Mathematics* **89** (2025), 221–241, Lemma 16.
- L. Li, S. Tringali and C. Wang, [On the isomorphism problem for finite power semigroups](https://arxiv.org/abs/2612.29842v1), §4.

The manuscript is a preprint in preparation. Its reserved DOI is [10.5281/zenodo.25613490](https://doi.org/10.5281/zenodo.25613490). The DOI will be registered on publication.
