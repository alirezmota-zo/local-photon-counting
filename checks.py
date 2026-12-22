"""Exact determinant and sign checks for the six-mode example. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt, log, comb, pi, cos, fsum, e

def det(m):
    a = [[F(x) for x in row] for row in m]
    v = F(1)
    n = len(a)
    for i in range(n):
        j = next((j for j in range(i,n) if a[j][i]),None)
        if j is None:
            return F(0)
        if j != i:
            a[i],a[j] = a[j],a[i]
            v = -v
        v *= a[i][i]
        for j in range(i+1,n):
            u = a[j][i]/a[i][i]
            if u:
                for l in range(i,n):
                    a[j][l] -= u*a[i][l]
    return v

def shear(sign):
    M = [[1,1,0],[0,1,1],[sign,0,1]]
    B = [[0]*6 for _ in range(6)]
    for i,j in product(range(3),repeat=2):
        B[i][3+j] = B[3+j][i] = M[i][j]
    def entry(i,j):
        if i < 6 and j < 6: return int(i==j)
        if i < 6 or j < 6: return B[i%6][j%6]
        return int(i==j)+sum(x*y for x,y in zip(B[i-6],B[j-6]))
    return [[entry(i,j) for j in range(12)] for i in range(12)]

def sub(g,s):
    idx = list(s) + [6+i for i in s]
    return [[g[i][j] for j in idx] for i in idx]

def probe_det(g,ds):
    a = [r[:] for r in g]
    n = len(ds)
    for i,(x,y,z) in enumerate(ds):
        assert x*z-y*y == 1
        a[i][i] += x
        a[i+n][i+n] += z
        a[i+n][i] += y
        a[i][i+n] += y
    return det(a)

settings = [(F(1),0,F(1)),(2,0,F(1,2)),(F(1,2),0,2),(F(5,4),F(3,4),F(5,4))]
assert det([(1,*u) for u in settings]) != 0
print('Absolute interpolation determinant:',abs(det([(1,*u) for u in settings])))
P,N = shear(1),shear(-1)
t = t3 = 0
for n in (1,2):
    for s in combinations(range(6),n):
        a,b = sub(P,s),sub(N,s)
        assert any(all(a[i][j] == e[i%n]*e[j%n]*b[i][j]
                   for i,j in product(range(2*n),repeat=2))
                   for e in product((-1,1),repeat=n))
        for d in product(settings,repeat=n):
            assert probe_det(a,d) == probe_det(b,d)
            t+=1
            t3 += int(settings[0] not in d)
print('All 21 nonempty one- and two-site covariances admit signs.')
assert (t3,t)==(153,264)
print('Three settings per site, exact matching tests:',t3)
print('Including identity, exact matching tests:',t)
a,b = sub(P,range(3)),sub(N,range(3))
assert (det(a),det(b)) == (20,16)
print('Three-site covariance determinants:',det(a),det(b))
v = [F(64,probe_det(g,[settings[0]]*3)) for g in (a,b)]
print('Squared joint vacuum probabilities:',*v)
assert v == [F(4,27),F(4,25)]
def entropy(y):
    x = (sqrt(y)-1)/2
    return (1+x)*log(1+x)-x*log(x) if x else 0.
print('Absolute entropy gaps (nats):',abs(entropy(5)+2*entropy(2)-2*entropy(4)),log(20/16)/2)
for n in range(1,60):
    assert (2*n+1)*comb(2*n,n)**2 <= 4**(2*n)
    assert 2*comb(2*n-1,n-1) == comb(2*n,n)
print('Folded-cube separator counts checked through n=59.')

# Reconstruct a single conditional block from the three squeezed settings.
# The matrices below have rational entries. Equality tests use exact arithmetic.
for j in range(1,101):
    a,b,c = F(1)+F(1,j),F((-1)**j,j+1),F(2)+F(j,13)
    u1,u2,u3 = [probe_det([[a,b],[b,c]],[d]) for d in settings[1:]]
    assert F(2,3)*(u1-u2)==c-a
    assert F(2,3)*((u1+u2)/2-u3)==b
opp = [[[F(5,4),F(i*3,4)],[F(i*3,4),F(5,4)]] for i in (-1,1)]
assert all(det(M)==1 for M in opp)
assert all(probe_det(opp[0],[d])==probe_det(opp[1],[d]) for d in settings[:3])
assert probe_det(opp[0],[settings[3]])!=probe_det(opp[1],[settings[3]])
print('Conditional block formulas checked on 100 rational examples.')
print('Two pure one-mode covariances agree on diagonal probes and differ on the tilted probe.')

# Alternating vertices of a ring comprise the two equal halves.
tested=0
for h in range(3,8):
    n = 2*h
    for l in range(1,h):
        for S in combinations(range(n),l):
            missing = next(j for j in range(n) if j not in S and (j+1)%n not in S)
            label = lambda j: -1 if j%n==n-1 else 1
            switch = lambda j: 1 if j<=missing else -1
            for j in S:
                for step in [1,2]:
                    t=(j+step)%n
                    if t in S:
                        ratio = label(j)*(label(j+1) if step==2 else 1)
                        assert switch(j)*switch(t)==ratio
            tested+=1
print('Nonempty ring subsets checked for the simultaneous signs:',tested)
print('Ring example at L=2, scaled normalized gap h^3 |delta S|/N (floating point)')
for h in [4,8,16,32,64,128,256]:
    h3gap=h*h/2*abs(fsum((-1)**j*entropy(1+(1-cos(pi*j/h))/2) for j in range(2*h)))
    assert h3gap>=1/(8*e)
    print(f'h={h:3d}   {h3gap:.8f}')

# Appendix C of Banchi and Andersen (arXiv:2612.27128) uses vacuum I/2.
# X and Y denote squared correlations in the doubled covariance.
def two_mode_det(X,Y,a,b):
    return (a*b)**2-(a*a+b*b)*X-2*a*b*Y+(X-Y)**2
pairs=[(F(7,50),F(1,50)),(F(3,50),F(5,50))]
def vac2(dx,dp):
    return [F(16,1)/two_mode_det(X,Y,2+dx,F(12,5)+dp) for X,Y in pairs]
assert vac2(1,1)==[F(500,3149)]*2
assert vac2(2,F(1,2))==[F(16000,130693),F(16000,130777)]
print('Banchi and Andersen squared joint vacuum probabilities, unsqueezed:',*vac2(1,1))
print('Banchi and Andersen squared joint vacuum probabilities, D1 on both sites:',*vac2(2,F(1,2)))
