# To recognize one, we must count to two.

Marek Španěl · 24 December 2026

[Paper](To-Recognize-One.pdf) · [Lean proof](ToRecognizeOne.lean) · [LaTeX source](To-Recognize-One.tex) · [Verification](audit/README.md) · [Index](index.json)

> At cap one, a letter is either absent or present — *none* or *some*. Cap two adds a third value, *more*, and only then can multiplication always tell when a bag holds exactly one letter.
>
> Without “more” there is no “one”, only “some”.\
> *Even counting by ones takes two.*

Take a nonempty set with a binary operation and fix a positive integer *k*. Consider its nonempty finite multisets with each multiplicity at most *k*. To multiply two multisets, multiply all pairs of occurrences and cap each resulting multiplicity at *k*. Two is the least cap for which a single parameter-free first-order formula recognizes the singletons in every such structure.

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

The first column of links leads into the proof attached to the PDF. The second leads to the separate checks. Both point to the exact sources of this preprint.

| Claim | Proof | Check |
| --- | --- | --- |
| Capped convolution | [`H3.Convolution.coefficient`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L3002-L3023) | [`PaperAudit.bridge`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Paper.lean#L103-L111) |
| Ranks 5, 4 and 3 | [`recognition`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L5058-L5066), [`rankFour`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L5131-L5153), [`three`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L7733-L7740) | [`Printed.bounds`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Printed.lean#L96-L109) |
| Recovery of the cap and the base | [`recovery`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L5070-L5084) | [`PaperAudit.recovery`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Paper.lean#L153-L188) |
| Three elements, both minima | [`quantifiers`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L6361-L6367), [`joint23`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L6373-L6383) | [`Printed.threeLetters`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Printed.lean#L133-L149), [`Printed.joint23`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Printed.lean#L169-L182) |
| The displayed formula | [`Economy.printed`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L6335-L6351) | [`QuantifierAudit.display`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/QuantifierAudit.lean#L78-L84) |
| Seven elements, both minima | [`seven`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L7754-L7780) | [`TableAudit.table`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/TableAudit.lean#L35-L44), [`Printed.sevenLetters`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Printed.lean#L151-L166), [`Printed.adjoined`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Printed.lean#L257-L262) |
| The swap at cap one | [`RankJump.iso`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean#L4899-L4930) | [`Exact.exactRanks`](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/audit/Exact.lean#L80-L105) |

The [index](index.json) maps the LaTeX lines to fully qualified Lean names. Each entry gives the file and line range. Follow `uses` to the next indexed dependencies in the elaborated statement or proof. Entries with an axiom report also list the axioms used.

## Check the proof

The proof is embedded in the PDF. If your viewer does not show attachments, download the identical [Lean file](ToRecognizeOne.lean). The [permanent link to this proof](https://github.com/marspa73/to-recognize-one/blob/94a673b54509bb34b3218e1247cb68bf69663243/ToRecognizeOne.lean) points to the exact source checked here. It imports only Lean's standard `Init` module. With Lean 4.19.0, run

```sh
lean -j1 -t0 -DwarningAsError=true ToRecognizeOne.lean
```

The Lean kernel checks the finite certificates in small batches and verifies that they cover every case. On Linux x86_64 this command took 2 min 26 s and peaked at 1.44 GiB of resident memory. The full audit took 6 min 5 s and peaked at 1.69 GiB. See the [Linux timing reports and audit output](linux.log) and the [commands](audit/README.md).

For a second check of the statements and the PDF attachment, follow the [verification guide](audit/README.md). The [Windows audit output](audit/replay.log) matches the Linux output apart from the platform name. [SHA-256 checksums](SHA256SUMS) cover all other files.

## A note on AI

This one page grew out of two years of thinking with machines. I worked with all the leading AI models along the way. They typeset the paper and formalized the proof in Lean. Without them, that proof would not exist. I take full responsibility for the paper and the proof.

## Licences

The paper and its LaTeX source are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0). The [MIT License](LICENSE-MIT) covers the Lean proof, including the copy embedded in the PDF, the supplementary Lean files and the Python scripts.

## References

- S. M. Dudakov, [Problems of algorithmic decidability and axiomatizability of finite subset algebra for binary operations](https://doi.org/10.4213/im9579e), *Izvestiya: Mathematics* **89** (2025), 221–241, Lemma 16.
- L. Li, S. Tringali and C. Wang, [On the isomorphism problem for finite power semigroups](https://arxiv.org/abs/2612.29842v1), §4.

The preprint has DOI [10.5281/zenodo.25613490](https://doi.org/10.5281/zenodo.25613490). The Lean file calls it “reserved” because the proof was fixed before publication.
