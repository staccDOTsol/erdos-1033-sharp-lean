# Changelog

All notable changes to this repository are documented in this file.

## 2026-12-29

- Initial release of `Erdos1033Sharp.lean` (standalone zero-import Lean `4.37.1`, zero Mathlib, zero `sorry`, zero `native_decide`).
- Proves the 28-vertex weighted blow-up `H = (A_7, B_7, M_13 = C_13, z_1)` gives `n = 9358 * t`, `2 * |E(B(t))| = 43786090 * t^2 > (9358 * t)^2 / 2` for all `t >= 1`, and max triangle degree sum `13699 * t`.
- Ratio `13699 / 9358 = 1.463881171190...` strictly sharpens Zenodo `Z25701942` (`1827 / 1248 = 1.463942307692...`) and widens the gap below `2 * (sqrt(3) - 1) = 1.464101615137...` by `1.384x` (`0.0002204439` vs `0.0001593074`).
- Added Line-1 GitHub Sponsors banner, `.github/FUNDING.yml`, MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
