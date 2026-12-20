# Finite tests for a ternary cap-set recursion

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof of the uniform tail bound](CapSet4aRecord/Tail.lean) · [Verification scope](CLAIMS.md) · [Checksums](CHECKSUMS.sha256)

The four one-dimensional matrix tests end at **2.2297148816**. A separate Python calculation accepts **2.2297149008** for the joint score test at the last pair of inputs. These are test parameters. Deducing a growth bound for ternary caps still requires the construction and its asymptotic argument. This study establishes neither a ranking for problem 4a nor an asymptotic formula for progression-free subsets of integer intervals in [Erdős problem 142](https://www.erdosproblems.com/142).

## What changed in this revision

* [The original report](https://github.com/0thernes/capset-4a-world-record-lean4/tree/980c7ccffda2776d34820db0b637d3f9a6190249) described a record and a globally optimal code. The checked evidence establishes feasibility and arithmetic comparisons. The [master declaration](CapSet4aRecord.lean) retains its historical name so downstream imports remain valid.
* The [original pivot check](CapSet4aRecord/PivotCode.lean) evaluates a binomial tail at block length 120. The [uniform proof](CapSet4aRecord/Tail.lean) extends the rational comparison to **every integer block length at least 120** using a scaled Pascal recurrence. Theorem 1 in the paper states the inequality.
* The previous Python entry point skipped the walk check. The [revised verifier](scripts/verify_oracle.py) evaluates all 19,683 ordered triples, checking 807 compatible triples in both orientations. The [negative tests](scripts/tamper_test.py) include six score and head corruptions. The program refuses optimized Python because the tests depend on assertions.
* A [separate study at 2.2304314751](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record/tree/6bb961d8bb936b89e685528544dfaf999c15b36d) examines a different rate test. Compare hypotheses before comparing parameters.

## Reproduce the checks

Use a fresh checkout, Python 3.12 with its standard library, elan and the pinned Lean 4.35.0 toolchain. The following commands run from the repository root in a POSIX shell.

~~~sh
sha256sum -c CHECKSUMS.sha256
python3 -I -B scripts/verify_oracle.py
python3 -I -B scripts/tamper_test.py
lake build CapSet4aRecord PalomarSolution VerifyAxioms
python3 -B scripts/test_dependencies.py
python3 -B scripts/check_dependencies.py
~~~

The [audit](VerifyAxioms.lean) lists the exact targets. The [dependency checker](scripts/check_dependencies.py) requires one report per declaration in both the current Lean output and the archived transcript. It rejects missing or duplicated entries and changed axiom sets. Of the 34 audited declarations, six use classical choice. The master certificate uses only `propext`. [PalomarChallenge.lean](PalomarChallenge.lean) contains four intentional holes in a comparison template. [PalomarSolution.lean](PalomarSolution.lean) supplies the proofs. See [statement fidelity](STATEMENT_FIDELITY.md) and [limitations](LIMITATIONS.md). To typeset the note, run `tectonic --keep-intermediates paper/main.tex` with the required TeX resources installed. PDF bytes can vary between builds.

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Apache-2.0](LICENSE). This unrefereed study credits Lu, LaVerdi, Linge, Qian, Wu and Gu for the preceding construction and comparisons. AI assistance contributed to implementation, mathematics, review and writing. Cite the exact Git revision using [CITATION.cff](CITATION.cff).
