# erdos-490: Existence of the Asymptotic Constant in Erdos Problem 490

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

This repository contains a self-contained Lean 4 and Mathlib formalization
(`Erdos490.lean`, 7,866 lines over 4 Mathlib imports) and an accompanying
12-page AMS paper (`paper/erdos_490.pdf`, source `paper/erdos_490.tex`)
resolving the limit variant of [Erdos Problem 490](https://www.erdosproblems.com/490)
in the affirmative.

## Problem and Main Results

For each positive integer `N`, let `M(N)` denote the maximum of `|A| * |B|`
over subsets `A, B` of `{1, ..., N}` such that all products `a * b` (`a in A`,
`b in B`) are distinct, and write `g(N) = M(N) * log N / N^2`. Endre Szemeredi
(1976) proved that `M(N) <= C * N^2 / log N`, matching the order of magnitude
of the half-interval construction `A = {1, ..., floor(N / 2)}` and
`B = {p prime : N / 2 < p <= N}`. Paul Erdos (1972, p. 81) and Erdos and
Szemeredi (1976) asked whether `lim_{N -> +infinity} g(N)` exists and what its
value is. As catalogued by Thomas F. Bloom on `erdosproblems.com/490` (with
the lower bound `liminf g(N) >= 1` noted by Wouter van Doorn, and exact values
of `M(N)` for small `N` tabulated in OEIS A397205 by Koki Kitamura), both
existence of the limit and whether it strictly exceeds `1` remained open.

We prove unconditionally that:

1. **Existence of the limit** (`Erdos490.erdos_490.variants.limit`): there
   exists a real constant `L` such that `M(N) * log N / N^2 -> L` as
   `N -> +infinity`, matching the statement of
   `Erdos490.erdos_490.variants.limit` in
   `FormalConjectures/ErdosProblems/490.lean` verbatim.
2. **Two-sided bounds and strict inequality `L > 1`**
   (`Erdos490.erdos_490_limit_bounds`): the limit satisfies
   `81706891 / 80621568 <= L <= 12`, so `L >= 1.01346194... > 1`.
3. **Effective upper bound and smooth/prime reduction**
   (`Erdos490.szemeredi_upper_bound`, `Erdos490.erdos_490_upper_bound`,
   `Erdos490.uniform_prime_separation`, `Erdos490.uniform_sepYK_reduction`):
   `M(N) <= 12 * N^2 / log N` for every `N >= 2`, and up to an arbitrarily
   small uniform additive error `g(N)` reduces to pairs whose prime factors
   above `Y` are disjoint and whose `Y`-smooth cores are bounded by `K`.
4. **Smooth variational lower bounds** (`Erdos490.smoothVarK_mono_K`,
   `Erdos490.smoothVarK_lower_bound_256`,
   `Erdos490.smoothVarK_lower_bound_2048`, `Erdos490.smoothVar_le_liminf`):
   an explicit 13-element 3-smooth staircase yields
   `L_*(3, 256) >= 3388505 / 3359232 > 1.008714`, a 48-element 3-smooth
   ratio-free schedule yields `L_*(3, 2048) >= 81706891 / 80621568 > 1.013461`,
   and the supremum `L_* = sup_{Y, K} L_*(Y, K)` satisfies
   `L_* <= liminf_{N -> +infinity} g(N) = L`.

The proof combines a self-contained Mellin/Chebyshev fourth-power logarithmic
prime number theorem and explicit Mertens asymptotic laws (building on Mertens
1874 and Turan 1934), a step-Volterra upper bound on the `K`-smooth fiber
kernels, a dyadic heavy-side logarithmic total-variation estimate, and a
four-zone compound-Poisson scale-transfer coupling (in the spirit of Kubilius
1964) with a smoothing-prime jump and a fractional-part rotation partition of
heavy prime bands that transfers near-extremal configurations from any source
scale `N` to all sufficiently large target scales `N'`, with exact
Euler-factor cancellation of the Mertens constant `m_c`. Determining the exact
numerical value of `L` and deciding whether `L` coincides with the smooth
variational constant `L_*` remain open.

## Exported Theorems in `Erdos490.lean`

| Theorem | Line | Paper Reference | Summary |
| --- | ---: | --- | --- |
| `Erdos490.szemeredi_upper_bound` | `#L1649` | Theorem 1.1 | Effective bound `|A| * |B| <= 12 * N^2 / log N` for all `N >= 2` |
| `Erdos490.erdos_490_upper_bound` | `#L1688` | Theorem 1.1 | Asymptotic `O(N^2 / log N)` bound matching `Erdos490.erdos_490` |
| `Erdos490.uniform_prime_separation` | `#L1696` | Theorem 1.2 | Uniform `epsilon`-loss reduction to pairs prime-separated above `Y` |
| `Erdos490.uniform_sepYK_reduction` | `#L1799` | Theorem 1.2 | Uniform `epsilon`-loss reduction to `(Y, K)`-truncated pairs |
| `Erdos490.smoothVarK_mono_K` | `#L2022` | Theorem 1.3 | Monotonicity `smoothVarK Y K_1 <= smoothVarK Y K_2` for `K_1 <= K_2` |
| `Erdos490.smoothVarK_lower_bound_256` | `#L2449` | Theorem 1.3, Table 2 | Explicit 3-smooth bound `3388505 / 3359232 <= smoothVarK 3 256` |
| `Erdos490.smoothVarK_lower_bound_2048` | `#L2453` | Theorem 1.3, Table 2 | Explicit 3-smooth bound `81706891 / 80621568 <= smoothVarK 3 2048` |
| `Erdos490.smoothVar_le_liminf` | `#L7841` | Theorem 1.3 | Variational lower bound `smoothVar <= liminf normMax atTop` |
| `Erdos490.erdos_490.variants.limit` | `#L7848` | Theorem 1.4 | Existence of `L : Real` with `M(N) * log N / N^2 -> L` as `N -> +infinity` |
| `Erdos490.erdos_490_limit_bounds` | `#L7857` | Theorem 1.4 | Convergence `normMax -> L` with `81706891 / 80621568 <= L <= 12` |

## Repository Layout

- `Erdos490.lean` -- complete self-contained Lean 4 proof (7,866 lines; zero
  `sorry`, zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`).
- `Challenge.lean` -- standalone pure-Mathlib specification of all 23 public
  definitions and all 10 exported theorem statements for kernel verification.
- `Solution.lean` -- module wrapper re-exporting `Erdos490`.
- `comparator.json` -- configuration for `leanprover/comparator`
  (`enable_nanoda: true`) across all 10 exported theorems.
- `formalization.yaml` -- Palomar `v0.4` metadata and 1-to-1 statement alignment
  manifest (for indexing via <https://submit.palomar-registry.org/>).
- `paper/erdos_490.tex`, `paper/erdos_490.pdf` -- self-contained 12-page AMS
  LaTeX paper and compiled PDF.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/`,
  `scripts/`, `test/`, `.github/workflows/` -- Lean 4 `v4.35.0-rc2` build,
  documentation, metadata validation, and CI configuration.

## Building and Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the
Apache License, Version 2.0 (see `LICENSE`).
