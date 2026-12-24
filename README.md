# R(3,9) upper bound: Palomar preparation

Published preprint: https://hexagonmath.org/2612.06452v1

This branch preserves the mathematical proof of the original verified main commit `acd4a2dd157b9d81c8c65e79fb1d76ec179fa03d` and adapts it to Lean 4.35.0, with Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The original main branch is unchanged.

## Scope

The Ramsey number R(3,9)=36 is known. The result verifies an alternative structural proof of the upper bound under two stated lower-order Ramsey bounds and four scoped edge-count bounds (37, 44, 51, 59). It does not prove those historical inputs or the 35-vertex lower-bound witness. The 36-vertex argument requires no computer-assisted search or enumeration.

Target: `R39Platform.no36`. The Challenge and Solution modules declare identical target and definitions; the challenge's intentional placeholder is independent of the solution. See `comparator.json`.

Local independent replay: 145 modules compiled; the solution target depends on only `propext`, `Classical.choice`, and `Quot.sound`. This is not external registry acceptance. The complete project is submitted to the official mechanical preflight before registration.

## Build

Install the pinned Lean toolchain, fetch the exact dependencies and Mathlib cache, then run `lake build R39 Challenge Solution`. See `formalization.yaml` for scope and provenance.

## License

Apache-2.0 for original Lean code and necessary project documentation only. Upstream code retains its notices. See LICENSE-SCOPE.md and THIRD_PARTY.md. This license does not extend to the paper, illustrations, or other projects.
