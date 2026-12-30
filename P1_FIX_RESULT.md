# Erdős 1033 Sharp · P1 local verification

**Local gate passed** on 2026-12-30. The command `python3 -I -B ci/verify.py` exited 0 on arm64 macOS with Python 3.14.8 and Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). This covers the working tree based on `83e37d74f083a80c0f892a590ecc2881e4f21655`. The [manifest](SHA256SUMS.txt) identifies the local files. No commit or push was made.

## Findings and repairs

- The audit row for `repo_erdos_1033_sharp` matched the local base and both audited Lean digests. The old five-entry manifest passed while omitting `Erdos1033Next.lean`. The checkout also contained a newer V2 file and two reports. All are now covered. The original Next proof is byte-identical to the audit copy. V2 has a comment correction distinguishing general clique faces from the strict inequality for the chosen witness.
- The original Sharp proof checked weighted degrees and numerical scaling. It did not count vertices, actual neighbors or unordered edges in the expanded graph. `Erdos1033Sharp.blowup_spec` now proves order `9358t`, twice the edge count `43786090t²`, strict density and an attained maximum `13699t` for every natural `t ≥ 1`. Copy zero at base vertices 0, 7 and 27 attains the cap.
- [Statement checks](ci/Statements.lean) independently specify 17 public results and two numerical certificates. [The contract](ci/contract.json) pins reviewed source bytes, every compiled theorem name and its exact transitive axioms. Every set is contained in `{propext, Classical.choice, Quot.sound}`. Both existing explicit axiom transcripts agree byte for byte with fresh Lean output.

| Module | Explicit theorems | Compiled records including generated helpers |
| --- | ---: | ---: |
| Erdos1033Sharp | 28 | 65 |
| Erdos1033Next | 70 | 376 |
| Erdos1033NextV2 | 110 | 743 |
| ci.Statements | 19 | 19 |
| **Total** | **227** | **1,203** |

The three standalone proofs use no explicit imports. All four modules compile in a new temporary build with `-j2 -DautoImplicit=false -DwarningAsError=true`. No source uses proof holes, native decision tactics, custom axioms or unsafe code. Lean generates three runtime tag readers for the three `Part` enumerations. The gate verifies their inductive owners, compiler registrations and exact tag-reader bodies. These are compiler implementations, outside the theorem inventory.

## Independent replay

[The Python companion](ci/replay.py) uses unbounded integers and exact fractions. It recomputes the 28 rows, 378 pairs and 3,276 triples of the base graph, finding 21 ABZ and 91 AMM triangles. It checks five five-part witnesses and one seven-part witness by full-period counts, simultaneous residue witnesses, all 85 distinct-part triples across those six graphs and their four-clique supports. This covers the two small graphs, both `best` patterns, the collapsed pattern and the improved comparison. The seven-part graph has six triangle types and one four-clique support.

The replay checks the numerical margins, padding inequalities, 41- and 60-place brackets, and the outward enclosures in the README and reports. The interval for √12 starts with integer squaring at 30 decimal places. Witness acceptance has no floating-point filter, fallback or skipped case. The scale-one replay is finite. Lean proves the quantified statements. The family bounds do not establish an optimum for unrestricted graphs.

The isolated companion returned 15 lines, 2,148 bytes, empty stderr and stdout SHA-256 `c8ffda116fa4818177c54f52f3c094341ebee4640518a10320d85c02a0bfa1b6`. There were no C++ sources in this checkout. The gate requires a contracted invocation and `g++ -std=c++17 -O2 -Wall -Wextra -Werror` for any C++ companion.

Separately, a local Node 26.15.1 rerun of the original exploratory script outside the checkout reproduced the historical V2 log byte for byte. Script SHA-256 was `14e74720741827158a86699e1d54e7c3725b01db1aff694581f538b063690919` and combined output SHA-256 was `eb86ba2374424dd022b70d5980e4a2dc6af312ae36a0f775506478de7c8334d1`. The [report](NEXT_STEP_RESULT_V2.md#historical-numerical-search-and-limitations) records the order ranges, starts and early stopping. This floating-point exploration supplies no bound and is outside CI.

## Failure checks and CI boundary

Nineteen negative checks in temporary copies exited nonzero. They covered unexpected arguments to both entry points, omitted and duplicate manifest entries, a stale digest, altered interval endpoints, duplicate JSON keys, an omitted module, forbidden Lean code, option and toolchain changes, changed source bytes, a zero period, a missing replay, incorrect output count and hash, a missing generated theorem and changed axiom expectations. A separate added hypothesis on `blowup_spec` left the compiled name and axiom inventory identical but caused the statement check to fail with a type mismatch.

The self-hosted workflow has read-only contents permission and disabled credential persistence. Local YAML inspection and ShellCheck passed. Running the actual selection step found Lean 4.37.1 on PATH and bypassed package installation. The strict manifest check runs before and after the gate. No hosted job, Linux installation, runner onboarding or fork-policy change was performed. Remote runner isolation, external-contributor approval and GitHub Actions status remain unverified.
