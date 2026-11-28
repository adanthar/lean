# Exact v_p(S(n)) for p | n, S(n) = sum_{i<n} i^(n-2), via i = a + p*b:
#   S ≡ sum_{j<K} C(e,j) p^j (sum_{a<p} a^(e-j)) (sum_{b<n/p} b^j)  (mod p^K),  e = n-2.
import sys
from math import comb
from sympy import bernoulli, factorint, Rational
def powsum_exact(N, j):  # sum_{b=0}^{N-1} b^j
    if j == 0: return N
    v = (bernoulli(j + 1, N) - bernoulli(j + 1, 0)) / (j + 1)
    return int(v)
def S_mod(n, p, K):
    M = p ** K; e = n - 2; s = 0
    for j in range(K):
        Pa = sum(pow(a, e - j, M) for a in range(1, p)) % M
        s += comb(e, j) % M * pow(p, j, M) * Pa * (powsum_exact(n // p, j) % M)
    return s % M
def vp(n, p, K):
    r = S_mod(n, p, K)
    if r == 0: return ('>=', K)
    v = 0
    while r % p == 0: r //= p; v += 1
    return ('=', v)
if __name__ == '__main__':
    for arg in sys.argv[1:]:
        n = int(arg); f = factorint(n)
        out = []
        for p, k in f.items():
            if p == 2: continue
            K = 4 * k + 2
            out.append(f'{p}^{k}: v_p(S) {" ".join(map(str, vp(n, p, K)))} (n^4 needs {4*k})')
        print(n, f, '|', '; '.join(out))
