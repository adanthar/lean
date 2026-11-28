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

## OEIS A228947: σ(n) = n + φ(n) (partial results)

[`A228947/Iannucci.lean`](A228947/Iannucci.lean) formalizes results from D. E. Iannucci,
[*On the Equation σ(n) = n + φ(n)*](https://cs.uwaterloo.ca/journals/JIS/VOL20/Iannucci/ian5.html),
J. Integer Seq. 20 (2017), Article 17.6.2. The conjecture that `n = 2` is the only solution is open;
these are necessary conditions on any other solution.

- `Iannucci.sigma_div_lt_goldenRatio_lt` (Theorem 1): a solution satisfies `σ(n)/n < α < n/φ(n)`,
  `α` the golden ratio.
- `Iannucci.odd_isSquare_of_sigma_eq` (Theorem 2): a solution `n > 2` is an odd perfect square.
- `Iannucci.a228947_eq_zero`: the same, stated for `a(n) = σ(n) - φ(n) - n`.
- `Iannucci.three_le_card_primeFactors` (Theorem 4): a solution `n > 2` has at least three distinct
  prime factors.

Note on Theorem 4: the paper's argument for the case `m = 3^a 13^b` reads "thus `3 | σ(11^{2b})`,
which is impossible since `e₃(11) = 2`", apparently copied from the case `m = 3^a 11^b`. For `13`
it does not apply (`13 ≡ 1 mod 3`, so `3 | σ(13^{2b})` whenever `3 | 2b + 1`). The case is still
impossible: here `3^{2a+1} | σ(13^{2b})`, so by lifting the exponent `3^{2a+1} | 2b + 1`, while
`13^{2b-1} | σ(3^{2a}) < 3^{2a+1}/2`; together `2·13^{2b-1} < 2b + 1`, a contradiction. The Lean
proof (`not_solution_three_thirteen`) follows this route.

Checked with `lake env lean A228947/Iannucci.lean` inside a project on Lean `v4.33.1` /
Mathlib `v4.33.1`; the theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

Note on Theorem 5 (not yet formalized): in the case `p = 13` the paper claims that `q ≤ 31` is
impossible because `σ(m²)/m² ≥ (13/9)(183/169)(993/961) > α`. For `q = 31` this product is
`1.61619 < α = 1.61803`, so the inequality is false and the case `m = 3^a 13^b 31^c` needs another
argument. It is still impossible: for `a ≥ 2` the bound `(121/81)(183/169)(993/961) > α` works;
for `a = 1`, `13 ∤ σ(31^{2c})` (the order of `31` mod `13` is `4`), so comparing powers of `13` in
`13 σ(13^{2b}) σ(31^{2c}) = 9 · 13^{2b-1} · 31^{2c-1} · 643` gives `b = 1`, and then
`61 σ(31^{2c}) = 3 · 31^{2c-1} · 643`, which `61` does not divide.
