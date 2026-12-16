from gen import *
def lift_info(p):
    f=ordtwo(p); g=guess_f(f); S=QS(f)
    d=math.lcm(D(f),degsmall(head(S)+g))
    odd=[q for q in S if q%2]
    if not odd: return None
    qs=max(odd); (l,a),=fac(qs)
    parts=[dalpha(l)]+[Dq(q) for q in S if q!=qs]+[degsmall(head(S)+g)]
    k=math.lcm(*parts)
    if k%l==0 or d!=qs*k: return None
    return dict(p=p,f=f,d=d,q=qs,l=l,k=k,g=g)
if __name__=='__main__':
    import sys
    KMAX=int(sys.argv[1]); DMAX=int(sys.argv[2])
    un=[p for p in primerange(3,12289) if p not in EXREC]
    for name,ps in [('gaps<12289',un),('12289..1e6',list(primerange(12289,10**6)))]:
        ok=[x for x in map(lift_info,ps) if x and x['k']<=KMAX and x['d']<=DMAX]
        print(name,len(ok),'mass %.4f'%sum(1/x['p'] for x in ok))
        for x in sorted(ok,key=lambda x:x['p'])[:6]: print('  ',x)
