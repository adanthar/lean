import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Iannucci's Theorems 1 and 2 on `σ(n) = n + φ(n)` (OEIS A228947)

OEIS A228947 is `a(n) = σ(n) - φ(n) - n`; it is conjectured that `a(n) = 0` only for `n = 2`.
This file formalizes the first two results of

* D. E. Iannucci, *On the Equation σ(n) = n + φ(n)*, J. Integer Seq. 20 (2017), Article 17.6.2.

**Theorem 1.** If `σ(n) = n + φ(n)` then `σ(n)/n < α < n/φ(n)`, where `α` is the golden ratio.

**Theorem 2.** If `n > 2` and `σ(n) = n + φ(n)` then `n` is an odd perfect square.

The proof of Theorem 2 here does not go through Theorem 1. For even `n` it uses `φ(n) ≤ n/2`
together with `σ(n) ≥ 7n/4` when `4 ∣ n`, and `σ(2r) = 3σ(r)` when `r` is odd. For odd `n` it
uses the parity of `σ`: the divisors of a non-square odd `n` pair up as `d ↔ n/d`, so `σ(n)` is
even, while `n + φ(n)` is odd.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Iannucci

/-- OEIS A228947: `a(n) = σ(n) - φ(n) - n`, computed in the integers. -/
def a (n : ℕ) : ℤ := (σ 1 n : ℤ) - (Nat.totient n : ℤ) - (n : ℤ)

lemma a_eq_zero_iff (n : ℕ) : a n = 0 ↔ σ 1 n = n + Nat.totient n := by
  unfold a
  omega

/-! ### Elementary bounds on `σ` and `φ` -/

/-- For `r > 1`, the divisors `1` and `r` give `σ(r) ≥ r + 1`. -/
lemma succ_le_sigma {r : ℕ} (hr : 1 < r) : r + 1 ≤ σ 1 r := by
  rw [sigma_one_apply]
  have hsub : ({1, r} : Finset ℕ) ⊆ r.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.2 (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  calc r + 1 = ∑ d ∈ ({1, r} : Finset ℕ), d := by
        rw [Finset.sum_pair (by omega)]
        ring
    _ ≤ ∑ d ∈ r.divisors, d := Finset.sum_le_sum_of_subset hsub

/-- The divisors `k`, `2k`, `4k` of `4k` give `σ(4k) ≥ 7k`. -/
lemma seven_mul_le_sigma {k : ℕ} (hk : 0 < k) : 7 * k ≤ σ 1 (4 * k) := by
  rw [sigma_one_apply]
  have hsub : ({k, 2 * k, 4 * k} : Finset ℕ) ⊆ (4 * k).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hx with rfl | rfl | rfl
    · exact dvd_mul_left _ 4
    · exact ⟨2, by ring⟩
    · exact dvd_refl _
  calc 7 * k = ∑ d ∈ ({k, 2 * k, 4 * k} : Finset ℕ), d := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
        ring
    _ ≤ ∑ d ∈ (4 * k).divisors, d := Finset.sum_le_sum_of_subset hsub

/-- `φ(2r) ≤ r`. -/
lemma totient_two_mul_le (r : ℕ) : Nat.totient (2 * r) ≤ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.even_or_odd r with ⟨s, rfl⟩ | hodd
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp
      have h : Nat.totient (2 * (s + s)) = 2 * Nat.totient (2 * s) := by
        rw [show 2 * (s + s) = 2 * (2 * s) by ring]
        exact Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 s)
      have := ih s (by omega)
      omega
    · rw [Nat.totient_mul (Nat.coprime_two_left.2 hodd), Nat.totient_two, one_mul]
      exact Nat.totient_le r

/-- `σ(2r) = 3σ(r)` for odd `r`. -/
lemma sigma_two_mul_of_odd {r : ℕ} (hr : Odd r) : σ 1 (2 * r) = 3 * σ 1 r := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.2 hr)]
  congr 1

/-- If `n` is odd and not a square then `σ(n)` is even: the divisors pair up as `d ↔ n / d`,
and each pair has an even sum. -/
lemma even_sigma_of_odd_of_not_isSquare {n : ℕ} (hn : Odd n) (hsq : ¬ IsSquare n) :
    Even (σ 1 n) := by
  rw [← ZMod.natCast_eq_zero_iff_even, sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.1 hd
    rw [ZMod.natCast_eq_one_iff_odd.2 (hn.of_dvd_nat hd'.1),
      ZMod.natCast_eq_one_iff_odd.2 (hn.of_dvd_nat (Nat.div_dvd_of_dvd hd'.1))]
    decide
  · intro d hd _ heq
    have hd' := Nat.mem_divisors.1 hd
    apply hsq
    refine ⟨d, ?_⟩
    have := Nat.div_mul_cancel hd'.1
    rw [heq] at this
    exact this.symm
  · intro d hd
    have hd' := Nat.mem_divisors.1 hd
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd'.1, hd'.2⟩
  · intro d hd
    have hd' := Nat.mem_divisors.1 hd
    exact Nat.div_div_self hd'.1 hd'.2

/-! ### Theorem 2 -/

/-- **Iannucci, Theorem 2.** If `n > 2` and `σ(n) = n + φ(n)`, then `n` is an odd square. -/
theorem odd_isSquare_of_sigma_eq {n : ℕ} (hn : 2 < n) (h : σ 1 n = n + Nat.totient n) :
    Odd n ∧ IsSquare n := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | hodd
  · exfalso
    obtain rfl : n = 2 * r := by omega
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | hr_odd
    · -- `4 ∣ n`: `σ(n) ≥ 7n/4` but `n + φ(n) ≤ 3n/2`.
      rw [show 2 * r = 4 * k by omega] at h
      have h7 := seven_mul_le_sigma (k := k) (by omega)
      have ht : Nat.totient (4 * k) ≤ 2 * k := by
        have := totient_two_mul_le (2 * k)
        rwa [show 2 * (2 * k) = 4 * k by ring] at this
      omega
    · -- `n = 2r`, `r > 1` odd: `σ(n) = 3σ(r) ≥ 3r + 3` but `n + φ(n) ≤ 3r`.
      have h3 := sigma_two_mul_of_odd hr_odd
      have hs := succ_le_sigma (r := r) (by omega)
      have ht := totient_two_mul_le r
      omega
  · refine ⟨hodd, ?_⟩
    by_contra hsq
    have he := even_sigma_of_odd_of_not_isSquare hodd hsq
    rw [h] at he
    exact (Nat.not_even_iff_odd.2 (hodd.add_even (Nat.totient_even hn))) he

/-- A228947 restated: `a(n) = 0` with `n ≥ 1` forces `n = 2` or `n` to be an odd square `> 2`. -/
theorem a228947_eq_zero {n : ℕ} (hn : 1 ≤ n) (h : a n = 0) :
    n = 2 ∨ (2 < n ∧ Odd n ∧ IsSquare n) := by
  rw [a_eq_zero_iff] at h
  rcases (show n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | h2
  · simp at h
  · exact Or.inl rfl
  · exact Or.inr ⟨h2, odd_isSquare_of_sigma_eq h2 h⟩

/-! ### Theorem 1 -/

/-- `σ(n) φ(n) < n²` for `n > 1` (the integer form of `σ(n)/n < n/φ(n)`, eq. (7) of the paper). -/
lemma sigma_mul_totient_lt {n : ℕ} (hn : 1 < n) : σ 1 n * Nat.totient n < n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [sigma_one_apply_prime_pow hp, Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have key : ((∑ i ∈ Finset.range (j + 1 + 1), p ^ i : ℕ) : ℤ) * ((p : ℤ) - 1) =
        (p : ℤ) ^ (j + 2) - 1 := by
      push_cast
      exact geom_sum_mul _ _
    have hpos : (0 : ℤ) < (p : ℤ) ^ j := by positivity
    zify [hp1]
    have e : ((∑ i ∈ Finset.range (j + 1 + 1), p ^ i : ℕ) : ℤ) * ((p : ℤ) ^ j * ((p : ℤ) - 1)) =
        ((p : ℤ) ^ (j + 1)) ^ 2 - (p : ℤ) ^ j := by
      rw [show ((∑ i ∈ Finset.range (j + 1 + 1), p ^ i : ℕ) : ℤ) * ((p : ℤ) ^ j * ((p : ℤ) - 1))
          = (p : ℤ) ^ j * (((∑ i ∈ Finset.range (j + 1 + 1), p ^ i : ℕ) : ℤ) * ((p : ℤ) - 1))
          by ring, key]
      ring
    push_cast at e ⊢
    linarith
  | zero => omega
  | one => omega
  | coprime a b ha hb hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    have := Nat.mul_lt_mul'' (iha ha) (ihb hb)
    calc σ 1 a * σ 1 b * (Nat.totient a * Nat.totient b)
        = σ 1 a * Nat.totient a * (σ 1 b * Nat.totient b) := by ring
      _ < a ^ 2 * b ^ 2 := this
      _ = (a * b) ^ 2 := by ring

/-- **Iannucci, Theorem 1.** If `n ≥ 1` and `σ(n) = n + φ(n)`, then
`σ(n)/n < α < n/φ(n)`, where `α = (1 + √5)/2` is the golden ratio. -/
theorem sigma_div_lt_goldenRatio_lt {n : ℕ} (hn : 0 < n) (h : σ 1 n = n + Nat.totient n) :
    (σ 1 n : ℝ) / n < Real.goldenRatio ∧ Real.goldenRatio < (n : ℝ) / Nat.totient n := by
  have hn1 : 1 < n := by
    rcases (show n = 1 ∨ 1 < n by omega) with rfl | h1
    · simp at h
    · exact h1
  have hK := sigma_mul_totient_lt hn1
  rw [h] at hK
  have ht : 0 < Nat.totient n := Nat.totient_pos.2 hn
  set g := Real.goldenRatio with hg
  have hg2 : g ^ 2 = g + 1 := Real.goldenRatio_sq
  have hg1 : 1 < g := Real.one_lt_goldenRatio
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : (0 : ℝ) < Nat.totient n := by exact_mod_cast ht
  have hKR : ((n : ℝ) + Nat.totient n) * Nat.totient n < (n : ℝ) ^ 2 := by exact_mod_cast hK
  -- `g φ(n) < n`: otherwise `n² - n φ - φ² = (n - g φ)(n + (g - 1) φ) ≤ 0`.
  have hgt : g * Nat.totient n < n := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ (g * Nat.totient n - n) * (n + (g - 1) * Nat.totient n) := by
      apply mul_nonneg (by linarith)
      nlinarith
    have e : (g * Nat.totient n - n) * (n + (g - 1) * Nat.totient n) =
        (n : ℝ) * Nat.totient n + (Nat.totient n : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
      linear_combination ((Nat.totient n : ℝ)) ^ 2 * hg2
    rw [e] at h1
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [h, div_lt_iff₀ hnR]
    push_cast
    -- `g n - n - φ = (g - 1)(n - g φ) > 0`, using `g² = g + 1`.
    have hprod := mul_pos (sub_pos.2 hg1) (sub_pos.2 hgt)
    have e2 : g ^ 2 * (Nat.totient n : ℝ) = g * Nat.totient n + Nat.totient n := by
      rw [hg2]; ring
    nlinarith
  · rw [lt_div_iff₀ htR]
    exact hgt

end Iannucci
