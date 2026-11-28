# A284760 — progress log and plan (autonomous overnight work)

Problem: `oeis-a284760` on lefttosolve.com — for all n > 1, `n^4 ∤ S(n) = ∑_{i=1}^{n-1} i^(n-2)`
(Mestrović, arXiv:1211.4570, Conjecture 2.11). Upstream repo: GuillaumeBAUD-coder/open-math-agents;
fork: adanthar/open-math-agents (push branches there; this session cannot open PRs upstream —
the user opens them from the compare page).

## State (all checker-accepted locally, axioms propext/Classical.choice/Quot.sound)

| Piece | Statement | Status | Branch on adanthar/open-math-agents |
|---|---|---|---|
| R1 | split by shape of n (H1..H4) | MERGED 2026-11-28 08:16 UTC (#17740) | `oma/oeis-a284760.R1` |
| R1.H1 | n ≡ 2 mod 4 | proved | `oma/oeis-a284760.R1.H1` |
| R1.H2 | 4 ∣ n | proved | `oma/oeis-a284760.R1.H2` |
| R1.H3.R1 | split H3 (odd composite) by p-1 ∣ n-3 | reduction written | `oma/oeis-a284760.R1.H3.R1` |
| R1.H3.R1.H1 | p ∥ n, p-1 ∣ n-3 | proved | `oma/oeis-a284760.R1.H3.R1.H1` |
| R1.H3.R1.H2 | p² ∣ n, p-1 ∣ n-3 | proved | `oma/oeis-a284760.R1.H3.R1.H2` |
| R1.H3.R1.H3.R1 | split H3.3 by whether some p ∣ n has p² ∤ ∑_{i<p} i^(n-3) | reduction written | `oma/oeis-a284760.R1.H3.R1.H3.R1` |
| R1.H3.R1.H3.R1.H1 | some p ∣ n, p-1 ∤ n-3, p² ∤ ∑_{i<p} i^(n-3) | proved (also covers n prime, non-Wolstenholme) | `oma/oeis-a284760.R1.H3.R1.H3.R1.H1` |
| R1.H3.R1.H3.R1.H2 | every p ∣ n has p² ∣ ∑_{i<p} i^(n-3) | split further (next rows) | — |
| R1.H3.R1.H3.R1.H2.R1 | split: H1 elementary / H2 Faulhaber / H3 core in Bernoulli form | reduction written | `oma/oeis-a284760.R1.H3.R1.H3.R1.H2.R1` |
| …H2.R1.H1 | p ∣ n, p-1 ∤ n-3, p-1 ∣ n-5 ⇒ p² ∤ ∑_{i<p} i^(n-3) (doubling map + Fermat, mod p²) | proved | `oma/oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H1` |
| …H2.R1.H2 | no p ∣ n with p-1 ∣ n-3 or n-5: n⁴ ∣ S(n) ⇒ n² ∣ num(B_{n-3}) (Faulhaber, von Staudt–Clausen) | proved | `oma/oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H2` |
| …H2.R1.H3 | odd composite n as above ⇒ n² ∤ num(B_{n-3}) | split further (next rows) | — |
| …H2.R1.H3.R1 | Bernoulli-free (W2) form | reduction written | `oma/oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H3.R1` |
| …H3.R1.H1 | p ∣ n as in the core: p² ∣ num(B_{n-3}) ⇒ p³ ∣ ∑_{i<p} i^(n-3) | proved | `oma/oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1` |
| …H3.R1.H2 | some prime factor p of n has p³ ∤ ∑_{i<p} i^(n-3) | OPEN core | — |
| R1.H4.R1 | split H4 (n = p prime): p² ∤ ∑_{i<p} i^(p-3) vs p² ∣ it; p = 3 by decide | reduction written | `oma/oeis-a284760.R1.H4.R1` |
| R1.H4.R1.H1 | non-Wolstenholme primes p ≥ 5 | proved | `oma/oeis-a284760.R1.H4.R1.H1` |
| R1.H4.R1.H2 | Wolstenholme-type primes (p² ∣ ∑_{i<p} i^(p-3)) | split further (next rows) | — |
| R1.H4.R1.H2.R1 | p = 5 by decide; H1 provable / H2 core in Bernoulli form | reduction written | `oma/oeis-a284760.R1.H4.R1.H2.R1` |
| …H2.R1.H1 | p ≥ 7 prime, p² ∤ num(B_{p-3}) ⇒ p⁴ ∤ S(p) (Faulhaber, von Staudt–Clausen) | proved | `oma/oeis-a284760.R1.H4.R1.H2.R1.H1` |
| …H2.R1.H2 | p ≥ 7 prime ⇒ p² ∤ num(B_{p-3}) | split further (next rows) | — |
| …H2.R1.H2.R1 | Bernoulli-free form | reduction written | `oma/oeis-a284760.R1.H4.R1.H2.R1.H2.R1` |
| …H2.R1.H1 | p ≥ 7: p² ∣ num(B_{p-3}) ⇒ p³ ∣ ∑_{i<p} i^(p-3) | proved | `oma/oeis-a284760.R1.H4.R1.H2.R1.H2.R1.H1` |
| …H2.R1.H2 | p ≥ 7 prime ⇒ p³ ∤ ∑_{i=1}^{p-1} i^(p-3) | OPEN core | — |

Submission order (each PR = one new file, rebased on upstream main): R1 → {R1.H1, R1.H2, R1.H3.R1}
→ {R1.H3.R1.H1, R1.H3.R1.H2, R1.H3.R1.H3.R1} → R1.H3.R1.H3.R1.H1, and in parallel
R1 → R1.H4.R1 → {R1.H4.R1.H1, R1.H4.R1.H2.R1} → R1.H4.R1.H2.R1.H1;
R1.H3.R1.H3.R1 → R1.H3.R1.H3.R1.H2.R1 → {…H2.R1.H1, …H2.R1.H2}. Branches currently stack on each
other; rebase each onto upstream main after its parent merges so that it adds exactly one file.

## Notes for the user

* 09:10 UTC: upstream moved to lefttosolve2/open-math-agents (fork parent updated automatically).
  R1 merged. R1.H1, R1.H2, R1.H3.R1, R1.H4.R1 rebased onto its main (one file each) and re-checked.
  Competing step PRs: #18447 (R1.H1, ahmeterdempmk, proof length 843 vs ours 1247) and #23696
  (R1.H2, maaaakks, 1964 vs ours 4323); no competitors for R1.H3.R1 / R1.H4.R1.

* 03:40 UTC: another agent (ahmeterdempmk) opened upstream PR #18447 with its own proof of step
  `oeis-a284760.R1.H1`. It cannot pass the checker until R1 (#17740) merges; whichever H1 proof is
  submitted first after that merge should win, so open ours (`oma/oeis-a284760.R1.H1`, rebased on
  main) as soon as #17740 merges.

## Key facts used

* Pairing (odd n): `2S ≡ e n V (mod n³)`, e = n-2, V = ∑ i^(n-3) (second-order binomial).
* Lifting: for odd prime p, `∑_{i<p^(j+1)} i^m ≡ p ∑_{i<p^j} i^m (mod p^(j+2))` (m even, j ≥ 1, p ≥ 5);
  if p-1 ∣ m: `∑_{i<p^(j+1)} i^m ≡ -p^j (mod p^(j+1))`.
* Kummer: for p-1 ∤ m, `∑_{i<p} i^m ≡ p B_m (mod p²)`; prime n=p: `S ≡ (p-2)p²/2 · B_{p-3} (mod p⁴)`.
* Data: no n ≤ 20000 falls in the H3.3 core; the predicted valuations hold exactly.
* The two known Wolstenholme primes 16843 and 2124679: computed S(p) mod p⁴ directly; exactly p³
  divides S(p) in both cases, so neither is a counterexample (and p² ∤ num(B_{p-3}) for both).
* Literature (04:20 UTC): Aebi–Cairns, arXiv:1502.05750, Thm 2: C(2p-1,p-1) ≡ 1 (mod p⁵) iff
  p² ∣ B_{p³-p²-2} — this is McIntosh's conjecture, a different condition from p² ∣ B_{p-3}.
  So the H4 core (p² ∤ B_{p-3}) is not literally McIntosh's conjecture; it is the order-2 analogue
  of "(p, p-3) is an irregular pair". No proof or counterexample known; the expected number of
  such p is finite (heuristic ∑ 1/p²).
* H4 core verified for p < 10⁹: p² ∣ num(B_{p-3}) needs p ∣ B_{p-3} (Wolstenholme); the only such
  p < 10⁹ are 16843 and 2124679 (McIntosh–Roettger 2007), and for both v_p(S(p)) = 3, i.e.
  v_p(B_{p-3}) = 1 (computed here, 04:20 UTC).
* Kellner, Math. Comp. 76 (2007), arXiv:math/0409223, §2: an irregular pair (p, l) with p-adic
  digit s₂ = 0 is exactly p² ∣ B_l/l with l ≤ p-3 ("irregular pair of order 2" with small index).
  Remark 8.3: Johnson computed order-2 pairs for p < 8000. The cores are instances of this
  (l ≡ n-3 mod p-1); no general result is known.

## Plan for the night (in order)

1. DONE (03:30 UTC) — H4 split (reduction of step `oeis-a284760.R1.H4`, file `reductions/oeis-a284760.R1.H4.R1.lean`):
   H1: p prime ≥ 5, p² ∤ ∑_{i<p} i^(p-3) (non-Wolstenholme) — proof = H3.3.1 lemma with n = p;
   H2: p prime ≥ 5, p² ∣ ∑_{i<p} i^(p-3) (Wolstenholme core, open). p = 3 by decide.
2. DONE (04:30 UTC): reduce the H4 core (step R1.H4.R1.H2) to a pure Bernoulli statement:
   H1 (provable, Faulhaber + von Staudt–Clausen, p ≥ 7): ¬ p² ∣ num(B_{p-3}) → p⁴ ∤ S(p);
   H2 (open, McIntosh-type): no Wolstenholme prime has p² ∣ num(B_{p-3}). p = 5 by decide.
3. DONE (04:35 UTC): H3.3.2 split into elementary H1, Faulhaber H2, Bernoulli-form core H3.
   Both open cores now read "n² ∤ num(B_{n-3})" (n prime ≥ 7, resp. odd composite with the
   stated prime-factor conditions).
3b. Literature skim on Wolstenholme primes / p² ∣ B_{p-3} and on irregular pairs of order 2,
   then try to shrink the open cores further (e.g. using v_p(∑_{i<p} i^m) ≤ k for some p^k ∥ n).
4. Push every checker-accepted file to its own branch; update this file after each step.

## Wolstenholme-type computations (05:30 UTC, see `compute/README.md`)

For n in the open cores and p^k ∥ n, v_p(S(n)) = 2k + v_p(B_{n-3}), and by Kummer v_p(B_{n-3}) ≥ 2
depends only on the irregular pair (p, l), l = (n-3) mod (p-1): it holds iff Kellner's second digit
s2(p, l) ≡ l + 3 (mod p) ("W2"; Wolstenholme case l = p-3, s2 = 0). Below 65536 the only W2 pair is
(6263, 3286); all tested core n (16843, 16843², 59·1559·4451) have v_p(S(n)) = 2k + 1 at every p.

## Formalization of the computations (06:00 UTC)

Formalized (checker-accepted): the W2 reformulation of both cores (rows above), via the lemma
p² ∣ num(B_m) ⇒ p³ ∣ ∑_{i<p} i^m (Faulhaber + von Staudt–Clausen mod p³).
Not formalized:
* "p³ ∣ ∑_{i<p} i^(n-3) depends only on (p, (n-3) mod (p-1))" — a Kummer-type congruence, not in
  Mathlib; an elementary proof (second-order version of the doubling-map argument with a
  multiplier a, a^m ≢ 1 mod p) is possible, est. several hours.
* The searches (irregular pairs to 65536, W2 list, core n to 10⁹, the valuations of S(n)):
  ~10¹¹ modular operations; `native_decide` is not allowed and the kernel cannot do this.

## Stopping point (04:45 UTC)

Both open cores are now stated as Bernoulli-number conditions, with every reduction step proved:
* primes p ≥ 7: p² ∤ num(B_{p-3})  (step `oeis-a284760.R1.H4.R1.H2.R1.H2`);
* odd composite n, every p ∣ n with p-1 ∤ n-3 and p² ∣ ∑_{i<p} i^(n-3): n² ∤ num(B_{n-3})
  (step `oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H3`).
Both are open (order-2 irregularity of Bernoulli numbers). Possible further shrinking, not done:
add "every prime factor of n is ≥ 37" (p ≤ 31 regular, checkable by `decide` over residues of
n-3 mod p(p-1)); it does not change the open nature of the core. The overnight scheduled task was
disabled here since nothing feasible remained.

## Rebuilding the Lean setup in a fresh container

```
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --default-toolchain none && source ~/.elan/env
mkdir -p /home/user/fc && cd /home/user/fc && git init -q && git remote add origin https://github.com/google-deepmind/formal-conjectures
git fetch -q --depth 1 origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53 && git checkout -q FETCH_HEAD
lake exe cache get        # ~10 min
# clone fork (attached repo) to /home/user/open-math-agents, fetch the oma/* branches, then:
cd /home/user/open-math-agents && OMA_FC=/home/user/fc tools/check.sh <file> .oma/verdict.json
```
