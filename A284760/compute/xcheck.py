from sympy import bernoulli
from fractions import Fraction
rows=[list(map(int,l.split())) for l in open('pairs2000.txt')]
bad=0
for p,l,u0,s2,d,ur,r in rows:
    inv=lambda a:pow(a%p,-1,p)
    f0=u0*inv(l)%p
    pred=(f0+d*((l+3)%p))%p
    if ur<0 or (ur*inv(r))%p!=pred: bad+=1
print('linearity cross-check failures:',bad,'of',len(rows))
# exact check for p=37 and p=59
for p,l in [(37,32),(59,44)]:
    zs=[]
    for t in range(p):
        m=l+t*(p-1); B=bernoulli(m); q=Fraction(int(B.p),int(B.q))/m
        if q.numerator % (p*p)==0: zs.append(t)
    print(p,l,'t with p^2 | B_m/m:',zs)
