import os
from liftplan import *
import subprocess, time, json, sys
def liftprog(x, ms):
    p,f,k,q,l=x['p'],x['f'],x['k'],x['q'],x['l']; S=QS(f)
    L=['D %d'%k]
    for j in range(v(k,2)): L.append('FIN %d'%j)
    for r,_ in fac(k):
        if r==2: continue
        L.append('ELT A%d %s'%(r, kexpr(ordtwo(r), ex(r))))
        L.append('ROOT K%d %d A%d %d'%(r,r,r,Dq(r)))
        qq=r
        for _ in range(2, v(k,r)+1):
            L.append('ROOT K%d %d K%d %d'%(qq*r,r,qq,Dq(qq*r))); qq*=r
    L.append('ELT ATOP %s'%kexpr(ordtwo(l), ex(l)))
    for m in ms:
        others=' '.join('K%d'%qq for qq in S if qq%2 and qq!=q)
        L.append('ELT C%d %s n%d'%(m, others, head(S)+m))
        L.append('LIFT %d ATOP C%d %d %d %d'%(q,m,f,p,m))
    L.append('END')
    return '\n'.join(L)+'\n'
def runlift(x, neg=True):
    g=x['g']; ms=list(range(g+1)) if neg else [g]
    t=time.time(); r=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'engine')],input=liftprog(x,ms),capture_output=True,text=True)
    res=[l.split() for l in r.stdout.splitlines() if l.startswith('LIFT')]
    sts=[a[3] for a in res]; inM=all(a[4]=='inM=1' for a in res)
    ok= r.returncode==0 and len(sts)==len(ms) and all(s=='POW' for s in sts[:-1]) and sts[-1]=='NONPOW' and inM
    return dict(x, sts=sts, inM=inM, ok=ok, rc=r.returncode, err=r.stderr[-200:], secs=time.time()-t)
if __name__=='__main__':
    for p in map(int,sys.argv[1:]):
        x=lift_info(p); print(x, flush=True)
        if x: print(runlift(x), flush=True)
