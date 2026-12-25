# Verifying the paper

The [proof](../ToRecognizeOne.lean) is self-contained. The files here check its connection to the printed model and replay the proof objects in a fresh Lean kernel environment.

From the repository root, use Lean 4.19.0, Python 3.12 and pypdf 6.10.0. The [Python requirements](requirements.txt) include the optional typesetting dependency. The first command below applies on systems with GNU coreutils.

```sh
sha256sum -c SHA256SUMS
python paper.py
python audit/verify.py
```

If Lean is not on your path, pass its full executable path to `audit/verify.py`. No network access is required once the dependencies are installed. The last line should be `All checks passed.`

## Memory and time

The seven-letter proof uses one rule for large inputs. For each remaining choice of five counts, the kernel checks the two free counts in a separate reduction. It also verifies that the cases cover every input. The three-letter comparison tables are checked one row at a time. No native evaluator is needed.

On Linux x86_64, the standalone proof took 2 min 26 s with a 3 GiB virtual address limit. Its peak resident set was 1,512,688 KiB (1.44 GiB). With Python 3.12.3 the complete audit took 6 min 5 s with a 4 GiB virtual address limit per process. GNU time reported a maximum resident set size of 1,774,444 KiB (1.69 GiB). To reproduce the limits, use Bash subshells.

```sh
(ulimit -v 3145728 && /usr/bin/time -v lean -j1 -t0 -DwarningAsError=true ToRecognizeOne.lean)
(ulimit -v 4194304 && /usr/bin/time -v python3 -B -X utf8 -u audit/verify.py)
```

On Windows x86_64 the peak working set was 1,507 MiB for the proof and 1,618 MiB for the kernel replay. The two logs match after normalizing line endings and the Lean platform identifier. These figures are per-process measurements. A container needs additional space for the operating environment.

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
| Are the two minima attained together at caps 2 and 3 on the original three letters? | [Printed](Printed.lean), `joint23` |
| Do both minima hold on the literal disjoint union, including the lower bounds against every competing formula? | [Printed](Printed.lean), `renameBest` and `adjoined` |

The [verifier](verify.py) extracts the proof from the supplied PDF, compares it byte for byte with the annotation and the standalone file, then compiles it with warnings treated as errors. It checks the axiom reports and runs [Kernel](Kernel.lean) starting from `Init`. The replay rejects new axioms and duplicate declarations. Generated unsafe or partial compiler code is excluded. The only logical axioms allowed in the reports are `propext`, `Classical.choice` and `Quot.sound`. The [log](replay.log) records 428 axiom reports and the replay of 2,270 safe declarations in 18 modules.

Sixteen changes to statements on temporary copies must fail at the expected proof steps. The last two change the joint quantifier count from two to one for caps 2 and 3 on the three-letter semigroup and on the literal seven-letter monoid.

[additional.py](additional.py) and [seven.py](seven.py) read no Lean source. The former also evaluates the displayed formula on all 11,101,830 ordered pairs for caps 8 through 12. [finite.py](finite.py) computes the products itself and checks two lists of certificates read from the Lean proof. The mathematical lower bounds are proved in Lean.

## Rebuild the PDF

In a separate copy of the repository, use Tectonic 0.15.0 and pdfplumber 0.11.9 in addition to the dependencies above.

```sh
python paper.py --build
```

This typesets the page and embeds the original Lean source. A rebuilt PDF can have a different checksum due to timestamps. The verification script is pinned to the supplied PDF.
