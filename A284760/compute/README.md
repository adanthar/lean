# A284760: Wolstenholme-type data

`pairs65536.txt`: all 3247 irregular pairs with p < 65536 (2566 irregular primes).

Columns of `pairs65536.txt` (one irregular pair (p, l), 4 ≤ l ≤ p-3, per line):
`p l u0 s2 Delta ur r`

* `u0` = B_l / p mod p (second p-adic digit of B_l; 0 would mean p² | B_l).
* `s2` = Kellner's second digit: the t in [0, p) with p² | B_{l+t(p-1)} / (l+t(p-1)).
* `Delta` = slope of t ↦ B_{l+t(p-1)} / (p (l+t(p-1))) mod p (Kellner's Δ; never 0 here).
* `r` = the residue of n-3 mod p(p-1) forced by p | n and n-3 ≡ l (mod p-1).
* `ur` = B_r / p mod p. `ur = 0` (equivalently s2 = l+3 mod p) is the "W2" condition:
  then p² | B_{n-3} for every n with p | n, n-3 ≡ l (mod p-1), and v_p(S(n)) ≥ 4 when p ∥ n.

Programs: `vpfast.py n…` (exact v_p(S(n)) for every odd p | n, O(p) work via i = a + p·b),
`irr N` (pairs for p < N; needs p² < 2^32), `vps n p K` (v_p(S(n)) capped at K),
`core X PMAX pairs.txt` (odd n ≤ X in the open core with all prime factors < PMAX),
`one p` (data for l = p-3), `xcheck.py` (cross-checks against exact Bernoulli numbers).
Build: `gcc -O3 -march=native -fopenmp -o irr irr.c` (same for the others).

## Results (2026-11-28)

* p < 65536: exactly one W2 pair, (6263, 3286) (s2 = 3289 = l + 3); heuristic expectation
  Σ 1/p over pairs = 0.48. No pair with p² | B_l (s2 = 0), no pair with Δ = 0.
* Checked: v_6263(S(n)) = 4 exactly for n = 20599007 = 11·13·23·6263 and n = 99036819
  (direct sum `vps` and `vpfast.py` agree). These n are not counterexamples (other primes fail).
* Odd n ≤ 10⁹ in the open core with all prime factors < 65536: 16843, 16843² = 283686649,
  409407431 = 59·1559·4451. Exact valuations: v_p(S(n)) = 2k + 1 at every p^k ∥ n in all three
  (for 16843: v = 3; 16843²: v = 5; 59, 1559, 4451: v = 3 each). So n⁴ ∤ S(n).
* Both known Wolstenholme primes: B_{p-3}/p mod p = 7786 (16843) and 1390423 (2124679), nonzero.
* Consequence (Kummer's congruence mod p² + the proved steps): every prime factor p of a
  counterexample n has (p, (n-3) mod (p-1)) a W2 pair. Below 65536 only 6263 qualifies and powers
  of 6263 are incompatible (n-3 ≡ p-3 mod p-1 ≠ 3286), so any counterexample has a W2 prime
  factor ≥ 65536; a prime counterexample would be > 10¹¹ (Booker et al. 2021).
