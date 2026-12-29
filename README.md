> **Superseded**: This combined repository has been superseded and is **not** the active Palomar submission version. All seven target theorems are now covered (together with two additional generic-rank results) by two clean, independently preflight-verified suites:
> - **Generic CP rank suite (5 theorems, covers Part 1, Part 6, Part 7)**: [`dumbjack/tensor-rank-generic-3tensors-lean`](https://github.com/dumbjack/tensor-rank-generic-3tensors-lean)
> - **Maximal CP rank suite (4 theorems, covers Part 2, Part 3, Part 4, Part 5)**: [`dumbjack/tensor-rank-maximal-3tensors-lean`](https://github.com/dumbjack/tensor-rank-maximal-3tensors-lean)
>
> This repository is retained solely for historical record.

# Seven rank results for complex 3-tensors

Three generic CP rank formulas, three exact maximal CP ranks and one upper bound for square slices. The generic results treat the critical boundary, the range above it and the 3 × 2p × 2p family for p ≥ 2. The other four results concern near-full third dimension, 3 × 3 × 3, two slices and square slices. Each statement includes its own dimension hypotheses.

## Proof modules and original versions

Each link identifies the exact source of the corresponding proof. See [formalization.yaml](formalization.yaml) for mathematical references and the upstream Formal Conjectures files.

- [Part1](Solution/Part1.lean) · [`Arxiv.«0805.3777».isGenericRank_of_gt_critical`](https://github.com/dumbjack/tensor-rank-above-critical-lean/tree/cbbbbcb74704f78e417b6e8f6d7fe0a8635c4ebd)
- [Part2](Solution/Part2.lean) · [`Arxiv.«0805.3777».isMaxRank_of_le_min`](https://github.com/dumbjack/tensor-rank-near-full-lean/tree/edc221d55cf51c09a52beb0ba441fba91db15831)
- [Part3](Solution/Part3.lean) · [`Arxiv.«0805.3777».cprank_le_of_square_slices`](https://github.com/dumbjack/tensor-rank-square-slices-lean/tree/390931492e853bed4a1e2f3644b2e5b67b130ed5)
- [Part4](Solution/Part4.lean) · [`Arxiv.«0805.3777».isMaxRank_three`](https://github.com/dumbjack/tensor-rank-three-lean/tree/cab02202a11943e89e3b62414eee72c1f360ea84)
- [Part5](Solution/Part5.lean) · [`Arxiv.«0805.3777».isMaxRank_two`](https://github.com/dumbjack/tensor-rank-two-slices-lean/tree/f86cbd049e79fbcff24093e7ddeae00ff9a544c7)
- [Part6](Solution/Part6.lean) · [`Arxiv.«0805.3777».isGenericRank_of_eq_critical`](https://github.com/dumbjack/tensor-rank-critical-boundary-lean/tree/f6ed6409e4f0f66a44dd3720c35dde0f9a63bcc6)
- [Part7](Solution/Part7.lean) · [`Arxiv.«0805.3777».isGenericRank_three_even`](https://github.com/dumbjack/tensor-rank-three-even-lean/tree/8f2356cd00e06b0e2f6fd5c44842cfd7c74fc5ce)

## Verification

Run `lake build Challenge Solution` with the pinned Lean and Mathlib versions. The targets in `Challenge.lean` use intentional placeholders. The proofs in `Solution` have no placeholders and use only `propext`, `Classical.choice` and `Quot.sound`. The shared definitions live in `Solution/Shared.lean`. The root `comparator.json` selects all results together.

## Contributions

洪浩淼 (Hong Haomiao, @dumbjack) directed the work and maintains the project. Gemini Neon generated the individual Lean proofs. OpenAI Codex combined the modules and ran the local checks. No independent human review of the proofs is claimed.

Apache-2.0. The adapted statements come from [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) under Apache-2.0.
