from gen import *
def dp(p):
    f=ordtwo(p); return math.lcm(D(f),degsmall(head(QS(f))+guess_f(f)))
def hubs(ps, dmax):
    items=sorted(((dp(p),p) for p in ps), reverse=True)
    H={}  # hub -> list of primes
    for d,p in items:
        if d>dmax: continue
        best=None
        for h in H:
            if h%d==0: best=h; break
        if best is None:
            # try merge into existing hub by lcm
            cands=sorted((math.lcm(h,d),h) for h in H if math.lcm(h,d)<=dmax)
            if cands and cands[0][0] < 1.0*cands[0][1]+d:  # cheap merge
                nh,h=cands[0]; H[nh]=H.pop(h)+[p] if nh!=h else H[h]+[p]
            else: H[d]=[p]
        else: H[best].append(p)
    return H
if __name__=='__main__':
    import sys
    dmax=int(sys.argv[1]); hi=int(sys.argv[2])
    ps=[p for p in primerange(12289,hi)]
    H=hubs(ps,dmax)
    print('hubs',len(H),'primes',sum(len(v) for v in H.values()),'sum hub deg',sum(H), 'mass',sum(1/p for v in H.values() for p in v))
    print(sorted(H)[-10:])
