# Dependencies

Lean `leanprover/lean4:v4.24.0` is required, compiler commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
The Lake TOML configuration and lockfile specify the exact public dependencies.
No companion-project or path dependency is required.

| Package | Revision |
| --- | --- |
| mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| plausible | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` |
| LeanSearchClient | `99657ad92e23804e279f77ea6dbdeebaa1317b98` |
| importGraph | `d768126816be17600904726ca7976b185786e6b9` |
| proofwidgets | `556caed0eadb7901e068131d1be208dd907d07a2` |
| aesop | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` |
| Qq | `dea6a3361fa36d5a13f87333dc506ada582e025c` |
| batteries | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` |
| Cli | `91c18fa62838ad0ab7384c03c9684d99d306e1da` |

The Comparator launcher separately builds the pinned compatible upstream
Comparator, lean4export and lean4checker, with the argument-boundary patch
in `comparators/`. Its optional Nanoda and container images are pinned in
`scripts/verify-comparator.sh`. Those tools are verification infrastructure,
not Lake dependencies. [Notices](THIRD_PARTY_NOTICES.md)
