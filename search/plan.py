import re, math, sys
from functools import lru_cache
from sympy import n_order, factorint, primerange
sys.setrecursionlimit(100000)
import os
LOG=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','logs','')
def load(fn):
    d={}
    for l in open(LOG+fn):
        a=list(map(int,re.findall(r'\d+',l)))
        if a: d[a[0]]=a[1:]
    return d
EXREC={p:v[0] for p,v in load('excess_records.txt').items()}
EX=dict(EXREC)   # excess table: records + our verified results
def degsmall(e): return 1 if e<2 else 2 if e<4 else 4 if e<16 else 8 if e<256 else 16
@lru_cache(None)
def ordtwo(l): return n_order(2,l)
@lru_cache(None)
def fac(h): return tuple(sorted(factorint(h).items()))
def maxpow(h):
    l,e=fac(h)[0]; return l**e
@lru_cache(None)
def QS(h):
    q=maxpow(h)
    if q==h: return (h,)
    g=h//q; S=QS(g)
    return S if D(g)%q==0 else (q,)+S
def guess_f(f):
    if f!=2 and f%2==0:
        k=f//2
        while k%3==0: k//=3
        if k==1: return 4
    S=QS(f)
    return 1 if len(S)==1 and S[0]%2==1 else 0
def ex(l):  # excess of prime l (assume guess if unknown)
    return EX[l] if l in EX else guess_f(ordtwo(l))
@lru_cache(None)
def dalpha(l):
    if l==2: return 1
    return math.lcm(D(ordtwo(l)), degsmall(ex(l)))
@lru_cache(None)
def Dq(q):
    (l,n),=fac(q)
    return q if l==2 else q*dalpha(l)
@lru_cache(None)
def D(h):
    if h==1: return 1
    return math.lcm(*[Dq(q) for q in QS(h)])
def head(S):
    for q in S:
        if q%2==0: return 1<<(q//2)   # kappa_{2^a} = *2^(2^(a-1))
    return 0
def check_records():
    Qr=load('q_set_records.txt'); DK=load('degree_kappa_records.txt'); bad=0
    for p,q in Qr.items():
        if p==2: continue
        if sorted(QS(ordtwo(p)))!=sorted(q): bad+=1
    for p,e in EXREC.items():
        if p>2 and guess_f(ordtwo(p))!=e: print('guess!=excess',p,e)
    return bad
if __name__=='__main__':
    print('Q mismatches',check_records())
