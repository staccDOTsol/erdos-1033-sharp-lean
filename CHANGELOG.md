# Changelog

## 2026-12-30

- Added a direct proof of the expanded graph counts and attained maximum in `Erdos1033Sharp.blowup_spec`. The original arithmetic lemmas remain available.
- Included both local Next developments and their reports in the verification scope. Added independent Lean statement checks and an integer replay for the explicit witnesses.
- Replaced rounded comparisons with outward enclosures. Pinned Lean 4.37.1, the compiled theorem inventory, exact axiom sets and replay output. Added a self-hosted workflow and full manifest.

## 2026-12-29

- Released the standalone zero-import `Erdos1033Sharp.lean` for Lean 4.37.1.
- Verified the 28-vertex weighted degree table, the scaled numerical inequality and the bound on triangle sums in terms of the table. The ratio `13699/9358` improves on the Zenodo Z25701942 ratio `1827/1248`.
- Added the GitHub Sponsors banner, funding metadata, MIT license, documentation and release checksums.
