import OMAStatements.S_oeis_a000332
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

-- Problem: A000332: Binomial coefficient binomial(n,4) = n*(n-1)*(n-2)*(n-3)/24.
-- Upstream: formal-conjectures statements/oeis-a000332.lean:0 (declaration OMA.S_oeis_a000332.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Write `P N` for the product of the first `N` digit factors
`1 + X ^ (b ^ i) + ... + X ^ ((b - 1) * b ^ i)`. Each factor is a geometric sum in `X ^ (b ^ i)`,
so `(1 - X) * P N = 1 - X ^ (b ^ N)` by induction on `N`. Multiplying by the inverse of
`(1 - X) ^ 5` gives `X * P N ^ 5 = X * (1 - X)⁻⁵ * (1 - X ^ (b ^ N)) ^ 5`. Since `X` has zero
constant coefficient, its powers tend to `0` in the coefficientwise topology, and `b ^ N → ∞`,
so the right-hand side tends to `X * (1 - X)⁻⁵`.
-/

open Filter
open scoped BigOperators Topology PowerSeries.WithPiTopology

namespace OMA.A000332

open PowerSeries

/-- The digit product telescopes: `(1 - X) * ∏_{i < N} ∑_{j < b} X ^ (j * b ^ i) = 1 - X ^ (b ^ N)`. -/
lemma one_sub_X_mul_digit_prod (b N : ℕ) :
    (1 - X : PowerSeries ℤ) *
        ∏ i ∈ Finset.range N, ∑ j ∈ Finset.range b, (X : PowerSeries ℤ) ^ (j * b ^ i) =
      1 - X ^ (b ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hgeom : ∑ j ∈ Finset.range b, (X : PowerSeries ℤ) ^ (j * b ^ N) =
        ∑ j ∈ Finset.range b, ((X : PowerSeries ℤ) ^ (b ^ N)) ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
    rw [Finset.prod_range_succ, ← mul_assoc, ih, hgeom, mul_neg_geom_sum, ← pow_mul,
      ← pow_succ]

end OMA.A000332

theorem OMA.solution : type_of% @OMA.S_oeis_a000332.main := by
  intro b hb
  have hu : (PowerSeries.invOneSubPow ℤ 5).val * (1 - PowerSeries.X) ^ 5 = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ 5).val_inv
  have key : ∀ N : ℕ,
      (PowerSeries.X : PowerSeries ℤ) *
          ∏ i ∈ Finset.range N,
            (∑ j ∈ Finset.range b, (PowerSeries.X : PowerSeries ℤ) ^ (j * b ^ i)) ^ 5 =
        PowerSeries.X * (PowerSeries.invOneSubPow ℤ 5).val *
          (1 - PowerSeries.X ^ (b ^ N)) ^ 5 := by
    intro N
    rw [Finset.prod_pow, ← OMA.A000332.one_sub_X_mul_digit_prod b N]
    linear_combination
      (-(PowerSeries.X * (∏ i ∈ Finset.range N,
        ∑ j ∈ Finset.range b, (PowerSeries.X : PowerSeries ℤ) ^ (j * b ^ i)) ^ 5)) * hu
  have hX : Tendsto (fun N : ℕ => (PowerSeries.X : PowerSeries ℤ) ^ (b ^ N)) atTop (𝓝 0) :=
    (PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
      PowerSeries.constantCoeff_X).comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hlim : Tendsto
      (fun N : ℕ => PowerSeries.X * (PowerSeries.invOneSubPow ℤ 5).val *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (b ^ N)) ^ 5)
      atTop (𝓝 (PowerSeries.X * (PowerSeries.invOneSubPow ℤ 5).val * (1 - 0) ^ 5)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub hX).pow 5)
  rw [sub_zero, one_pow, mul_one] at hlim
  exact hlim.congr fun N => (key N).symm
