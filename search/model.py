from plan import *
import math
tested=[p for p in EXREC if p>2]
S=sum(1/p for p in tested); P=math.prod(1-1/p for p in tested)
print('tested',len(tested),'sum1/p',round(S,4),'P(no failure)',round(P,4))
allp=list(primerange(3,12289)); un=[p for p in allp if p not in EXREC]
print('untested <12289:',len(un),'mass',round(sum(1/p for p in un),4))
for X in [1e5,1e6,1e7,1e9]:
    m=math.log(math.log(X)/math.log(12289)); print('mass 12289..%g'%X, round(m,3),'P(>=1)',round(1-math.exp(-m),3))
# cost distribution for primes 12289..10^6
import collections
bins=collections.Counter(); massb=collections.Counter()
lim=[2e3,1e4,3e4,1e5,3e5,1e6,1e99]
for p in list(un)+list(primerange(12289,1000000)):
    d=math.lcm(D(ordtwo(p)),degsmall(guess_f(ordtwo(p))))
    for L in lim:
        if d<=L: bins[L]+=1; massb[L]+=1/p; break
acc=0;cnt=0
for L in lim:
    acc+=massb[L]; cnt+=bins[L]; print('d<=%g: primes %d cum %d cum mass %.4f'%(L,bins[L],cnt,acc))
