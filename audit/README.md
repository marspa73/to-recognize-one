# Verifying the paper

The [proof](../ToRecognizeOne.lean) is self-contained. The files here check its connection to the printed model and replay the proof objects in a fresh Lean kernel environment.

From the repository root, use Lean 4.19.0, Python 3.12 and pypdf 6.10.0. The [Python requirements](requirements.txt) include the optional typesetting dependency. The first command below applies on systems with GNU coreutils.

```sh
sha256sum -c SHA256SUMS
python paper.py
python audit/verify.py
```

If Lean is not on your path, pass its full executable path to `audit/verify.py`. No network access is required once the dependencies are installed. Expect the complete verification to take several minutes. The last line should be `All checks passed.`

## What to inspect

| Question | Entry point |
| --- | --- |
| Is the carrier exactly the nonempty finite multisets with bounded counts? | [Domain](Domain.lean) |
| Is the product the printed convolution in any support order? Does the given isomorphism restrict to the base? | [Paper](Paper.lean) |
| Are the three formulas chosen before the cap and the magma? Are the minima exact in the printed model? | [Printed](Printed.lean) |
| Does the typed syntax have just one free input? | [Logic](Logic.lean), [Symmetry](Symmetry.lean), [Joint](Joint.lean) |
| Does the displayed formula have the claimed meaning and quantifier count? | [QuantifierAudit](QuantifierAudit.lean) |
| Do the identity case and the monoid example have the stated ranks? | [UnitAudit](UnitAudit.lean) |
| Does the monoid multiplication agree with all 49 products in the construction? | [TableAudit](TableAudit.lean) |

The [verifier](verify.py) extracts the proof from the supplied PDF, compares it byte for byte with the annotation and the standalone file, then compiles it with warnings treated as errors. It checks the axiom reports and runs [Kernel](Kernel.lean) starting from `Init`. The replay rejects new axioms and duplicate declarations. Generated unsafe or partial compiler code is excluded. The only logical axioms allowed in the reports are `propext`, `Classical.choice` and `Quot.sound`.

Fourteen changes to statements on temporary copies must fail at the expected proof steps. Independent finite calculations in [finite.py](finite.py), [additional.py](additional.py) and [seven.py](seven.py) read no Lean certificates. The mathematical lower bounds are proved in Lean.

## Rebuild the PDF

In a separate copy of the repository, use Tectonic 0.15.0 and pdfplumber 0.11.9 in addition to the dependencies above.

```sh
python paper.py --build
```

This typesets the page and embeds the original Lean source. A rebuilt PDF can have a different checksum due to timestamps. The verification script is pinned to the supplied PDF.
