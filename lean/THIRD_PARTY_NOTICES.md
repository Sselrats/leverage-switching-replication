# Third-party sources and attribution

Vendored source files retain their copyright headers, license notices and recorded modification notices. [THIRD_PARTY.json](formalization/ito_port/THIRD_PARTY.json) records exact upstream/ported source hashes, the changed files and ten locally derived proof adaptations.

| Project | Pinned upstream commit | License copy |
| --- | --- | --- |
| [MathFin](https://github.com/formal-applied-math/formal-mathfin) | `3559d7afc6f708f03dca11a4f36fd8894f06f166` | [Apache 2.0](formalization/ito_port/third_party/MathFin/LICENSE) |
| [BrownianMotion](https://github.com/RemyDegenne/brownian-motion) | `314f04a34ff75e18fd383917ae7fe7d77beb1b6f` | [Apache 2.0](formalization/ito_port/third_party/BrownianMotion/LICENSE) |
| [KolmogorovExtension4](https://github.com/RemyDegenne/kolmogorov_extension4) | `7d76e184c3d2138a2741baf923b57e9a01b9cf25` | [Apache 2.0](formalization/ito_port/third_party/KolmogorovExtension4/LICENSE) |

Mathlib and its Git dependencies are fetched at the exact commits in the Lake manifests and retain their upstream license files. They are not redistributed as build caches here. See the [reuse analysis](formalization/ito_port/EXTERNAL_REUSE_V643.md) for the distinction between upstream foundations and the locally proved CIR-specific bridges.

This publication does not add a blanket license for the author's original manuscript or code. The third-party licenses above apply to their respective sources; they are not an assertion that every original file in the bundle is licensed under Apache 2.0.
