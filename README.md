> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# erdos-1033-sharp-lean

**Standalone, zero-import Lean `4.37.1` sharpening of the Zenodo `Z25701942` counterexample to Erdos Problem #1033 (Bollobas-Erdos heavy triangles above the Turan threshold).**

- **Result:** For every integer `t >= 1`, the blow-up `B(t)` of a 28-vertex graph `H` satisfies `n = 9358 * t`, `|E(B(t))| > n^2 / 4`, and every triangle `(u, v, w)` has `deg(u) + deg(v) + deg(w) <= 13699 * t`.
- **Ratio:** `13699 / 9358 = 1.463881171190...`
- **Gap below `2*(sqrt(3) - 1) = 1.464101615137...`:** `0.0002204439...` (**`1.384x`** larger gap than Zenodo `Z25701942`'s `0.0001593074...`).

## Comparison with Prior Art

| Construction | Vertices in Base `H` | Exact Ratio `T / N` | Decimal | Gap below `2*(sqrt(3) - 1)` |
| --- | ---: | ---: | ---: | ---: |
| Bollobas-Erdos threshold | - | `2*(sqrt(3) - 1)` | `1.464101615137...` | `0` |
| Zenodo `Z25701942` (ShaoweiWangGZHU / Boundless Research Team, Dec 28, 2026) | `17` | `1827 / 1248` | `1.463942307692...` | `0.0001593074...` |
| **This repo (`Erdos1033Sharp.lean`, `@staccoverflow`)** | **`28`** | **`13699 / 9358`** | **`1.463881171190...`** | **`0.0002204439...` (`1.384x`)** |

## Base Graph `H` on `{0..27}`

| Group | Vertices | Count | Weight `w_i` | Weighted Degree `D_i` | Internal / Cross Edges |
| --- | --- | ---: | ---: | ---: | --- |
| `A` | `{0..6}` | `7` | `571` | `4981` | Independent; 3-regular bipartite to `B` via `(j - 7 + 7 - i) % 7 < 3`; complete to `M u {z}` |
| `B` | `{7..13}` | `7` | `95` | `4056` | Independent; 3-regular bipartite to `A`; complete to `{z}` |
| `M` | `{14..26}` | `13` | `181` | `4359` | Cycle `C_13` (`|j - i| in {1, 12}`); complete to `A` |
| `z` | `{27}` | `1` | `2343` | `4662` | Complete to `A u B` |

Exact totals:
- `N = sum w_i = 7*571 + 7*95 + 13*181 + 2343 = 9358`
- `sum w_i * D_i = 43,786,090`
- `2 * sum w_i * D_i = 87,572,180 > 87,572,164 = 9358^2` (hence `|E(B(t))| > n^2 / 4` for all `t >= 1`)
- Maximum triangle degree sum: `dA + dB + dz = 4981 + 4056 + 4662 = 13699` and `dA + 2 * dM = 4981 + 2 * 4359 = 13699`

## Verification

- Lean version: `v4.37.1`
- Command: `lean -DautoImplicit=false Erdos1033Sharp.lean`
- Imports: **none** (zero Mathlib, zero Std)
- Axioms across `13/13` theorems in `namespace Erdos1033Sharp`:
  - **0 axioms (`5/13`):** `sum_w`, `sum_wD`, `beats_Z25701942`, `strictly_below_bollobas_erdos`, `margin_gt_22_100000`
  - **`[propext]` (`1/13`):** `adjB_symm`
  - **`[propext, Quot.sound]` (`1/13`):** `degH_eq_Dtab`
  - **std-3 `[propext, Classical.choice, Quot.sound]` (`6/13`):** `adjB_irrefl`, `C13_triangle_free`, `adj_grp_rules`, `tri_le`, `edges_gt_turan_all_t`, `blowup_tri_le`
- Zero `sorry`, zero `native_decide`, zero custom axioms, zero floating-point arithmetic.
- Exact SHA-256 checksums are in `SHA256SUMS.txt` (`shasum -a 256 -c SHA256SUMS.txt`).

## Prior Art Credit

This construction explicitly builds on and sharpens the 17-vertex blow-up counterexample published on Zenodo (`Z25701942`, ShaoweiWangGZHU / Boundless Research Team, December 28, 2026):
- `https://zenodo.org/api/records/25701943/files/Disproof.lean/content`

Author: `@staccoverflow` (solo). License: MIT.
