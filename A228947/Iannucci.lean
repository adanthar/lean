import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Multiplicity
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

/-! ### Theorem 4: a solution `n > 2` has at least three distinct prime factors -/

/-- `1.618 < α < 1.619`. -/
lemma goldenRatio_bounds :
    (1618 / 1000 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 1619 / 1000 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hpos := Real.sqrt_nonneg 5
  constructor
  · show (1618 / 1000 : ℝ) < (1 + √5) / 2
    nlinarith
  · show (1 + √5) / 2 < (1619 / 1000 : ℝ)
    nlinarith

/-- Integer form of Theorem 1 for a solution: `1618 φ(n) < 1000 n` and `1000 σ(n) < 1619 n`. -/
lemma solution_bounds {n : ℕ} (hn : 0 < n) (h : σ 1 n = n + Nat.totient n) :
    1618 * Nat.totient n < 1000 * n ∧ 1000 * σ 1 n < 1619 * n := by
  obtain ⟨h1, h2⟩ := sigma_div_lt_goldenRatio_lt hn h
  obtain ⟨g1, g2⟩ := goldenRatio_bounds
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn
  constructor
  · have h3 : (1618 / 1000 : ℝ) < n / Nat.totient n := g1.trans h2
    rw [lt_div_iff₀ htR] at h3
    have h4 : (1618 : ℝ) * Nat.totient n < 1000 * n := by linarith
    exact_mod_cast h4
  · have h3 : (σ 1 n : ℝ) / n < 1619 / 1000 := h1.trans g2
    rw [div_lt_iff₀ hnR] at h3
    have h4 : (1000 : ℝ) * σ 1 n < 1619 * n := by linarith
    exact_mod_cast h4

/-- `σ(p^i) (p - 1) = p^(i+1) - 1`, in `ℤ`. -/
lemma sigma_prime_pow_mul {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ((σ 1 (p ^ i) : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (i + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul _ _

/-- `(p - 1) σ(p^i) < p^(i+1)`. -/
lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (p - 1) * σ 1 (p ^ i) < p ^ (i + 1) := by
  have h := sigma_prime_pow_mul hp i
  have hp1 : 1 ≤ p := hp.one_lt.le
  zify [hp1]
  linarith

/-- `(p² + p + 1) p^i ≤ p² σ(p^i)` for `i ≥ 2`, i.e. `σ(p^i)/p^i ≥ σ(p²)/p²`. -/
lemma sigma_prime_pow_ge {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 2 ≤ i) :
    (p ^ 2 + p + 1) * p ^ i ≤ p ^ 2 * σ 1 (p ^ i) := by
  have h := sigma_prime_pow_mul hp i
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hpk : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by linarith)
  have hsq : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (k + 2) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hpk (sq_nonneg (p : ℤ))]
  zify
  have key : ((p : ℤ) - 1) * (((p : ℤ) ^ 2 + p + 1) * (p : ℤ) ^ (k + 2)) ≤
      ((p : ℤ) - 1) * ((p : ℤ) ^ 2 * ((σ 1 (p ^ (k + 2)) : ℕ) : ℤ)) := by
    have e1 : ((p : ℤ) - 1) * (((p : ℤ) ^ 2 + p + 1) * (p : ℤ) ^ (k + 2)) =
        (p : ℤ) ^ (k + 5) - (p : ℤ) ^ (k + 2) := by ring
    have e2 : ((p : ℤ) - 1) * ((p : ℤ) ^ 2 * ((σ 1 (p ^ (k + 2)) : ℕ) : ℤ)) =
        (p : ℤ) ^ (k + 5) - (p : ℤ) ^ 2 := by
      rw [show ((p : ℤ) - 1) * ((p : ℤ) ^ 2 * ((σ 1 (p ^ (k + 2)) : ℕ) : ℤ)) =
          (p : ℤ) ^ 2 * (((σ 1 (p ^ (k + 2)) : ℕ) : ℤ) * ((p : ℤ) - 1)) by ring, h]
      ring
    rw [e1, e2]
    linarith
  exact le_of_mul_le_mul_left key (by linarith)

/-- `p ∤ σ(p^i)`, since `σ(p^i) ≡ 1 (mod p)`. -/
lemma not_dvd_sigma_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : ¬ p ∣ σ 1 (p ^ i) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero]
  intro h
  have hd : p ∣ ∑ k ∈ Finset.range i, p ^ (k + 1) :=
    Finset.dvd_sum fun k _ => dvd_pow_self p (Nat.succ_ne_zero k)
  exact hp.not_dvd_one ((Nat.dvd_add_right hd).1 h)

/-- If `q ∣ σ(p^i)` then `p^(i+1) ≡ 1 (mod q)`. -/
lemma pow_succ_eq_one_of_dvd_sigma {p q : ℕ} (hp : p.Prime) {i : ℕ} (h : q ∣ σ 1 (p ^ i)) :
    (p : ZMod q) ^ (i + 1) = 1 := by
  have e := sigma_prime_pow_mul hp i
  have hq : (q : ℤ) ∣ (p : ℤ) ^ (i + 1) - 1 := by
    rw [← e]
    exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 h) _
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq
  push_cast at h0
  exact sub_eq_zero.1 h0

/-- If `p` has no odd power `p^d ≡ 1 (mod q)` with `d ∣ q - 1`, then `q ∤ σ(p^i)` for even `i`
(the order of `p` modulo `q` is even, while `i + 1` is odd). -/
lemma not_dvd_sigma_of_odd_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : (p : ZMod q) ≠ 0)
    (hodd : ∀ d ∈ (q - 1).divisors, Odd d → (p : ZMod q) ^ d ≠ 1) {i : ℕ} (hi : Even i) :
    ¬ q ∣ σ 1 (p ^ i) := by
  intro h
  have := Fact.mk hq
  have h1 := pow_succ_eq_one_of_dvd_sigma hp h
  have h2 : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpq
  have hg := pow_gcd_eq_one.2 ⟨h1, h2⟩
  refine hodd _ ?_ ?_ hg
  · exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, by have := hq.two_le; omega⟩
  · exact (hi.add_one).of_dvd_nat (Nat.gcd_dvd_left _ _)

/-- A number with exactly two prime factors is `p^i q^j` with `p < q`. -/
lemma eq_pow_mul_pow_of_card_two {n : ℕ} (hn : n ≠ 0) (h : n.primeFactors.card = 2) :
    ∃ p q i j, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < i ∧ 0 < j ∧ n = p ^ i * q ^ j := by
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 h
  have key := Nat.prod_primeFactors_pow_factorization hn
  rw [hs, Finset.prod_pair hxy] at key
  have hx : x ∈ n.primeFactors := by rw [hs]; simp
  have hy : y ∈ n.primeFactors := by rw [hs]; simp
  have hxp := Nat.prime_of_mem_primeFactors hx
  have hyp := Nat.prime_of_mem_primeFactors hy
  have hxi := hxp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hx)
  have hyj := hyp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hy)
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, y, _, _, hxp, hyp, hlt, hxi, hyj, key⟩
  · exact ⟨y, x, _, _, hyp, hxp, hlt, hyj, hxi, key.trans (mul_comm _ _)⟩

/-- In a square `p^i q^j` (`p ≠ q` primes) both exponents are even. -/
lemma even_exponents_of_isSquare {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : IsSquare (p ^ i * q ^ j)) : Even i ∧ Even j := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hp.ne_zero rfl
    · exact hq.ne_zero rfl
  have hf : ∀ t, (p ^ i * q ^ j).factorization t = r.factorization t + r.factorization t := by
    intro t
    rw [hr, Nat.factorization_mul hr0 hr0]
    rfl
  have hfp := hf p
  have hfq := hf q
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.factorization_pow, Nat.factorization_pow, hp.factorization, hq.factorization] at hfp hfq
  simp [hpq, hpq.symm] at hfp hfq
  exact ⟨⟨_, hfp⟩, ⟨_, hfq⟩⟩

/-- `b + 1 ≤ 13^b`. -/
lemma succ_le_thirteen_pow (b : ℕ) : b + 1 ≤ 13 ^ b := by
  induction b with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- The case `n = 3^i 11^j`: then `53 ∣ σ(3^i) σ(11^j)`, impossible since the orders of `3` and
`11` modulo `53` are even. -/
lemma not_solution_three_eleven {a b : ℕ} (ha : Even (a + 1)) (hb : Even (b + 1))
    (h : σ 1 (3 ^ (a + 1)) * σ 1 (11 ^ (b + 1)) =
      3 ^ (a + 1) * 11 ^ (b + 1) + 3 ^ a * (3 - 1) * (11 ^ b * (11 - 1))) : False := by
  have h53 : 53 ∣ σ 1 (3 ^ (a + 1)) * σ 1 (11 ^ (b + 1)) := by
    rw [h]
    exact ⟨3 ^ a * 11 ^ b, by ring⟩
  have hp53 : Nat.Prime 53 := by norm_num
  rcases hp53.dvd_mul.1 h53 with h3 | h11
  · refine not_dvd_sigma_of_odd_divisors Nat.prime_three hp53 (by decide) ?_ ha h3
    decide
  · refine not_dvd_sigma_of_odd_divisors (by norm_num) hp53 (by decide) ?_ hb h11
    decide

/-- The case `n = 3^i 13^j`: then `σ(3^i) σ(13^j) = 7 · 3^(i+1) · 13^(j-1)`. Since `3 ∤ σ(3^i)`,
`3^(i+1) ∣ σ(13^j)`, so by lifting the exponent `3^(i+1) ∣ j + 1`; since `13 ∤ σ(13^j)`,
`13^(j-1) ∣ σ(3^i) < 3^(i+1)/2`. Together `2 · 13^(j-1) < j + 1`, impossible. -/
lemma not_solution_three_thirteen {a b : ℕ}
    (h : σ 1 (3 ^ (a + 1)) * σ 1 (13 ^ (b + 1)) =
      3 ^ (a + 1) * 13 ^ (b + 1) + 3 ^ a * (3 - 1) * (13 ^ b * (13 - 1))) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set X := σ 1 (3 ^ (a + 1)) with hX
  set Y := σ 1 (13 ^ (b + 1)) with hY
  have hp13 : Nat.Prime 13 := by norm_num
  have hXY : X * Y = 7 * 3 ^ (a + 2) * 13 ^ b := by rw [h]; ring
  have h3X : ¬ 3 ∣ X := not_dvd_sigma_prime_pow Nat.prime_three _
  have h13Y : ¬ 13 ∣ Y := not_dvd_sigma_prime_pow hp13 _
  -- `3^(a+2) ∣ Y`
  have hdY : 3 ^ (a + 2) ∣ Y := by
    have hc : Nat.Coprime (3 ^ (a + 2)) X :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3X)
    exact hc.dvd_of_dvd_mul_left ⟨7 * 13 ^ b, by rw [hXY]; ring⟩
  -- `13^b ∣ X`
  have hdX : 13 ^ b ∣ X := by
    have hc : Nat.Coprime (13 ^ b) Y :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp13).2 h13Y)
    exact hc.dvd_of_dvd_mul_right ⟨7 * 3 ^ (a + 2), by rw [hXY]; ring⟩
  -- lifting the exponent: `v₃(Y) = v₃(b + 2)`
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0] at hdY
    exact h13Y (h0 ▸ dvd_zero 13)
  have hYeq : 12 * Y = 13 ^ (b + 2) - 1 ^ (b + 2) := by
    have e := sigma_prime_pow_mul hp13 (b + 1)
    rw [one_pow]
    have h1 : 1 ≤ 13 ^ (b + 2) := Nat.one_le_pow _ _ (by norm_num)
    zify [h1]
    push_cast at e ⊢
    linarith
  have hlte := padicValNat.pow_sub_pow (p := 3) (x := 13) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (n := b + 2) (by omega)
  rw [← hYeq, padicValNat.mul (by norm_num) hY0] at hlte
  have h12 : padicValNat 3 12 = 1 := by
    rw [show (12 : ℕ) = 3 ^ 1 * 4 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  rw [show (13 : ℕ) - 1 = 12 from rfl, h12] at hlte
  have hvY : padicValNat 3 Y = padicValNat 3 (b + 2) := by omega
  have hle : a + 2 ≤ padicValNat 3 (b + 2) := by
    rw [← hvY]
    exact (padicValNat_dvd_iff_le hY0).1 hdY
  have hdb : 3 ^ (a + 2) ∣ b + 2 := (padicValNat_dvd_iff_le (by omega)).2 hle
  have h3b : 3 ^ (a + 2) ≤ b + 2 := Nat.le_of_dvd (by omega) hdb
  -- size: `2 X < 3^(a+2)` and `13^b ≤ X`
  have hXlt : (3 - 1) * X < 3 ^ (a + 1 + 1) := sigma_prime_pow_lt Nat.prime_three (a + 1)
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0] at hXY
    simp at hXY
  have h13X : 13 ^ b ≤ X := Nat.le_of_dvd (Nat.pos_of_ne_zero hX0) hdX
  have := succ_le_thirteen_pow b
  have e9 : 3 ^ (a + 1 + 1) = 3 ^ (a + 2) := rfl
  omega

/-- **Iannucci, Theorem 4.** A solution `n > 2` of `σ(n) = n + φ(n)` has at least three distinct
prime factors (`ω(m) > 2` for `n = m²`). -/
theorem three_le_card_primeFactors {n : ℕ} (hn : 2 < n) (h : σ 1 n = n + Nat.totient n) :
    3 ≤ n.primeFactors.card := by
  obtain ⟨hodd, hsq⟩ := odd_isSquare_of_sigma_eq hn h
  obtain ⟨hb1, hb2⟩ := solution_bounds (by omega) h
  have hn0 : n ≠ 0 := by omega
  by_contra hlt
  push Not at hlt
  interval_cases hc : n.primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc
    omega
  · -- `n = p^k`: `φ(n)/n = (p - 1)/p ≥ 2/3`.
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff _).1 (isPrimePow_iff_card_primeFactors_eq_one.2 hc)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.2 hodd ((Nat.even_pow' hk.ne').2 even_two)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rw [Nat.totient_prime_pow hp hk] at hb1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ] at hb1
    have e1 : 1618 * (p ^ j * (p - 1)) = p ^ j * (1618 * (p - 1)) := by ring
    have e2 : 1000 * (p ^ j * p) = p ^ j * (1000 * p) := by ring
    rw [e1, e2] at hb1
    have := Nat.lt_of_mul_lt_mul_left hb1
    omega
  · -- `n = p^i q^j`
    obtain ⟨p, q, i, j, hp, hq, hpq, hi, hj, rfl⟩ := eq_pow_mul_pow_of_card_two hn0 hc
    obtain ⟨hie, hje⟩ := even_exponents_of_isSquare hp hq hpq.ne hsq
    have hcop : Nat.Coprime (p ^ i) (q ^ j) :=
      Nat.Coprime.pow i j ((Nat.coprime_primes hp hq).2 hpq.ne)
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hi, Nat.totient_prime_pow hq hj] at hb1 h
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at h hb2
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.2 hodd
        (Nat.even_mul.2 (Or.inl ((Nat.even_pow' hi.ne').2 even_two)))
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq2 : q ≠ 2 := by omega
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hb1 h
    -- `1618 (p - 1)(q - 1) < 1000 p q`
    have hred : 1618 * ((p - 1) * (q - 1)) < 1000 * (p * q) := by
      have e1 : 1618 * (p ^ a * (p - 1) * (q ^ b * (q - 1))) =
          (p ^ a * q ^ b) * (1618 * ((p - 1) * (q - 1))) := by ring
      have e2 : 1000 * (p ^ (a + 1) * q ^ (b + 1)) = (p ^ a * q ^ b) * (1000 * (p * q)) := by
        ring
      rw [e1, e2] at hb1
      exact Nat.lt_of_mul_lt_mul_left hb1
    -- `p = 3`
    have hp3' : p = 3 := by
      by_contra hne
      have hp5 : 5 ≤ p := by
        have : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
        omega
      have hq7 : 7 ≤ q := by
        have : q ≠ 6 := by rintro rfl; exact absurd hq (by norm_num)
        omega
      have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      zify [hp1, hq1] at hred
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ p - 5 by omega) (show (0 : ℤ) ≤ q - 7 by omega)]
    subst hp3'
    have hq13 : q ≤ 13 := by omega
    have ha2 : 2 ≤ a + 1 := by rcases hie with ⟨r, hr⟩; omega
    have hb2' : 2 ≤ b + 1 := by rcases hje with ⟨r, hr⟩; omega
    interval_cases q <;> try (norm_num at hq; done)
    · -- `q = 5`
      have l1 := sigma_prime_pow_ge Nat.prime_three ha2
      have l2 := sigma_prime_pow_ge (by norm_num : Nat.Prime 5) hb2'
      have := Nat.mul_le_mul l1 l2
      nlinarith
    · -- `q = 7`
      have l1 := sigma_prime_pow_ge Nat.prime_three ha2
      have l2 := sigma_prime_pow_ge (by norm_num : Nat.Prime 7) hb2'
      have := Nat.mul_le_mul l1 l2
      nlinarith
    · exact not_solution_three_eleven hie hje h
    · exact not_solution_three_thirteen h

end Iannucci
