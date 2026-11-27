# Lean proofs

## OEIS A000332: Adamson's digit-product formula

[`proofs/oeis-a000332.lean`](proofs/oeis-a000332.lean) proves `OMA.S_oeis_a000332.main` from
[open-math-agents](https://github.com/GuillaumeBAUD-coder/open-math-agents)
(`statements/oeis-a000332.lean`, problem page: https://lefttosolve.com/p/oeis-a000332):

For every base `b ≥ 2`, in `ℤ⟦X⟧` with the coefficientwise topology,

    X * ∏_{i<N} (∑_{j<b} X^(j*b^i))^5  →  X / (1 - X)^5    as N → ∞.

### Proof outline

1. Each factor `∑_{j<b} X^(j*b^i)` is a geometric sum in `X^(b^i)`, so by induction
   `(1 - X) * ∏_{i<N} ∑_{j<b} X^(j*b^i) = 1 - X^(b^N)` (`mul_neg_geom_sum`).
2. Multiplying by `(1 - X)⁻⁵` gives `X * ∏(…)^5 = X * (1 - X)⁻⁵ * (1 - X^(b^N))^5`.
3. `X` has constant coefficient `0`, so `X^n → 0` (`isTopologicallyNilpotent_of_constantCoeff_zero`);
   with `b^N → ∞` this gives `X^(b^N) → 0`, and the right-hand side tends to `X * (1 - X)⁻⁵`.

### Verification

Checked with open-math-agents' `tools/check.sh` (lint, compile, axiom audit, as its CI runs it),
upstream commit `25080e2`, against formal-conjectures `9097e2f90e66`, Lean `v4.33.1`, Mathlib `v4.33.1`:

    accepted | kernel accepted; axioms within propext, Classical.choice, Quot.sound

To re-run, from a clone of open-math-agents after `tools/oma.sh setup`:

    cp <this repo>/proofs/oeis-a000332.lean proofs/
    tools/check.sh proofs/oeis-a000332.lean
