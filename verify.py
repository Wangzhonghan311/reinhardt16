#!/usr/bin/env python3
"""Finite checks for REPORT.md. Python 3.9+, no other files or dependencies.

All proof arithmetic uses exact integers and rational numbers, including
the arguments and remainders of the trigonometric estimates. No floats.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt

# Descending powers of c = cos(t).
P = (4096, -2048, -12288, 6656, 12800, -7680, -4992, 3680,
     192, -592, 192, -14, -1)
EPS = (-1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1)
C = tuple(((-EPS[15] if i == 0 else EPS[i-1])-EPS[i])//2 for i in range(16))
WEIGHTS = (19616, 18478, 16629, 14142, 11111, 7654, 3902)
PI0, PI1 = F('3.14159265'), F('3.14159266')
T0, T1 = F('.19627037213032'), F('.19627037213033')
S, U, A = F('.00127'), F('.198'), F('.0081')   # upper bounds
V0, V1 = F('.0383'), F('.0385')                 # bounds for s squared


def check(cond, label):
    if not cond:
        raise ArithmeticError(label)


def horner(x):
    r = 0
    for v in P:
        r = r*x+v
    return r


def trig(x, cosine=False, radius=0):
    # Taylor through degree 32. The 33rd derivative is bounded by one.
    # A possible argument perturbation costs at most its absolute value.
    start = 0 if cosine else 1
    y = sum((-1)**j*x**k/factorial(k)
            for j,k in enumerate(range(start,33,2)))
    err = abs(x)**33/factorial(33)+radius
    return y-err, y+err


def linear(weights, ranges):
    check(len(weights) == len(ranges), 'linear dimension')
    lo = hi = 0
    for w,(a,b) in zip(weights,ranges):
        lo += min(w*a,w*b)
        hi += max(w*a,w*b)
    return lo,hi


def root():
    # Both expressions have degree <= 12, so 13 integer comparisons suffice.
    for x in range(13):
        a = 1-(2*x-1)*(8*x**3-4*x)
        b = 64*x**6-80*x**4+24*x**2-1
        check(horner(x)==4*(1-x*x)*a*(a+b)+2*x-1, 'constructor')
    for j in range(1,13):
        check(sum(comb(i,j)*v*F(49,50)**(i-j)
                  for i,v in enumerate(P[::-1]) if i>=j)>0, 'shifted coefficient')
    D = 10**130
    lo,hi = 9808*D//10000,9809*D//10000
    check(horner(F(lo,D))<0<horner(F(hi,D)), 'initial bracket')
    while hi-lo > 1:
        mid = (lo+hi)//2
        if horner(F(mid,D))<0:
            lo = mid
        else:
            hi = mid
    a,b = F(lo,D),F(hi,D)
    check(horner(a)<0<horner(b), 'final bracket')
    # L^2=512(1-c), using integer squares only.
    scale = 10**90
    n = isqrt(512*(D-hi)*scale**2//D)
    check(n*n*D < 512*(D-hi)*scale**2 and
          512*(D-lo)*scale**2 < (n+1)**2*D, 'decimal enclosure')
    print('Unique root c in (0.9808, 0.9809). All nonconstant shifted coefficients positive.')
    print('Floor of 10^130 c =',lo)
    print('Perimeter lies strictly between')
    for v in (n,n+1):
        print('  %d.%090d' % divmod(v,scale))
    return a,b


def estimates(a,b):
    # 3 < pi < 4, and sin decreases on [3,4].
    check(trig(PI0)[0]>0>trig(PI1)[1], 'pi')
    check(trig(PI1/16,True)[0]>F('.98'), 'domain of constructor')
    check(trig(T0,True)[0]>b>a>trig(T1,True)[1], 't')
    check(V0<2-2*b and 2-2*a<V1 and F('.19595')**2<2-2*b, 'side')
    check(0<PI0-16*T1 and PI1-16*T0<S and PI1-15*T0<U, 'S and u')
    check(trig(T0)[0]>F('.195') and trig(PI0/32)[0]>F('.098'), 'sines')
    check(PI1/16<F('.197'), 'regular chord')
    for j,w in enumerate(WEIGHTS,1):
        l,h = trig(j*PI0/16,True,j*(PI1-PI0)/16)
        check(w-1<20000*l and 20000*h<w+1, 'grid weight '+str(j))
    check(C==(1,-1,0,1,-1,1,0,-1,0,1,0,-1,1,-1,0,1), 'closure signs')
    check(all(C[16-i]==-C[i] for i in range(1,16)), 'symmetry')
    # For i=1,...,15 the reference vectors are (sin((8-i)t), cos((8-i)t)).
    def refs(cosine):
        return [trig(k*T0,cosine,abs(k)*(T1-T0)) for k in range(7,-8,-1)]
    x,y = refs(False),refs(True)
    r0,r1 = linear([-v for v in C[1:]],x)
    check(1-A<r0<r1<1 and x[0][1]<r0, 'R and convexity')
    check(1-r0<F('.008099711') and 1-r1>F('.008099709'), 'exceptional radius')
    # Check the two constants used in the last closure projection.
    for i in range(1,16):
        check(linear([C[i]], [x[i-1]])[1]<F('.832'), 'radial projection')
    for j in range(1,15):
        l,h = linear(C[j+1:],y[j:])
        check(-F('.5')<l<=h<F('.5'), 'sine tail '+str(j))
    check(F('.832')+S/2<F('.84') and F('.5')+14*S/2<F('.52'), 'phase shifts')
    print('Reference radius 0.991900289 < R < 0.991900291. All radial and sine-tail bounds pass.')


def inequalities():
    d = F('.27')
    check(trig(d,True)[0]>F('.963') and 1-V0<F('.963'), 'strip width')
    check(2*PI1-4*(d-trig(d)[1])<32*F('.19595'), 'strip perimeter')
    gap,cap,coarse = F('.02'), F('.023'), F('.017')
    check(U*U/2<gap and 0<gap<cap, 'neighbor')
    check(V0*(cap+(cap-gap)-cap*(cap-gap))-gap**2>F('.000593')
          and 2*U*S<F('.000503'), 'chord contradiction')
    k = V0*(1-cap/2)-cap
    check(0<k and 2*U*S/(2*k)<coarse, 'coarse mass')
    check(A<coarse and (1-coarse)**2>1-V0 and V1/(1-coarse)<2, 'step concavity domain')
    check(A+(1+4*F('.197'))*S<F('.0104')<F('.098')*F('.107'), 'word bound')
    check(V1/(2*F('.195')*(1-A)**2)<F('.11'), 'excess')
    check(1-F('.84')-2*F('.11')*F('.52')==F('.0456')>0, 'strict separation')
    print('Strip, chord, total mass, sign bound and strict separation 0.0456 pass.')


def cost(v):
    return 10000+sum(w*h for w,h in zip(WEIGHTS,v))


def shift(k):
    return tuple(EPS[i%16]*(-1)**(i//16) for i in range(k,k+16))


def label(e):
    return ''.join({-1:'-',0:'0',1:'+'}[v] for v in e)


def signs():
    # Small primary enumeration from the report.
    pairs = []
    table = []
    for y in product((-1,0,1), repeat=7):
        if abs(cost(y))>111:
            continue
        choices = [(-1,1) if v==0 else (0,) for v in y[::-1]]
        trials = sorted((abs(cost(x)),x) for x in product(*choices))
        table.append((label(y),cost(y),trials[0][0],trials[1][0]))
        pairs.extend((x,y) for score,x in trials if score<=1077)
    check(table==[('--+00++',91,7513,12487), ('-0+-+0-',80,824,16132),
                  ('0-0-+++',47,2791,5013), ('+-00-00',27,2841,5831)], 'ternary table')
    check(len(pairs)==1, 'unique pair')
    x,y = pairs[0]
    check(label(x)=='0-000+0' and label(y)=='-0+-+0-', 'pair')
    shifts = {(1,1):8,(1,-1):7,(-1,1):23,(-1,-1):24}
    for (p,q),k in shifts.items():
        e = [0]*16
        e[0],e[8] = p,q
        for i in range(1,8):
            e[i] = p*x[i-1]+q*y[7-i]
            e[16-i] = -p*x[i-1]+q*y[7-i]
        check(tuple(e)==shift(k), 'reconstruction')
    print('Ternary screen (y, Y, smallest and second smallest absolute X):')
    for row in table:
        print(' ',*row)
    print('Unique normalized pair',label(x),label(y),'and shifts 8,7,23,24.')
    # Redundant exhaustive check, with no preferred cut or reflection.
    # The L1 error of the two integer coordinates together is less than 7.
    good = set()
    for e in product((-1,1),repeat=16):
        X,Y = 10000*e[0],10000*e[8]
        for j in range(1,8):
            X += WEIGHTS[j-1]*((e[j]-e[16-j])//2)
            Y += WEIGHTS[7-j]*((e[j]+e[16-j])//2)
        if X*X+Y*Y<=1077**2:
            good.add(e)
    check(len(good)==32 and good=={shift(k) for k in range(32)}, 'full sign enumeration')
    print('All 65536 raw words independently checked. Exactly 32 shifts pass.')


if __name__=='__main__':
    estimates(*root())
    inequalities()
    signs()
    print('PASS. All finite checks in REPORT.md succeeded.')
