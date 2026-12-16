import os
import sys, subprocess, json, time
from concurrent.futures import ThreadPoolExecutor
from gen import *
from hubs import hubs, dp
def hubprog(d, ps):
    L=['D %d'%d]
    for j in range(v(d,2)): L.append('FIN %d'%j)
    for l,_ in fac(d):
        if l==2: continue
        L.append('ELT A%d %s'%(l, kexpr(ordtwo(l), ex(l))))
        L.append('ROOT K%d %d A%d %d'%(l,l,l,Dq(l)))
        q=l
        for k in range(2, v(d,l)+1):
            L.append('ROOT K%d %d K%d %d'%(q*l,l,q,Dq(q*l))); q*=l
    for p in ps:
        f=ordtwo(p); g=guess_f(f); ms=range(0,g+1)
        for m in ms:
            L.append('ELT B%d_%d %s'%(p,m, kexpr(f,m)))
            L.append('TESTF B%d_%d %d %d %d'%(p,m,p,f,dp(p)))
    L.append('END')
    return '\n'.join(L)+'\n'
def runhub(item):
    d,ps=item
    val=[p for p in EXREC if p>2 and d%dp(p)==0][:20]
    allps=sorted(set(ps)|set(val))
    t=time.time()
    r=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'engine')],input=hubprog(d,allps),capture_output=True,text=True)
    res={}
    for l in r.stdout.splitlines():
        if l.startswith('TEST'):
            _,name,p,st=l.split(); res[name]=st
    out=[]
    for p in allps:
        f=ordtwo(p); g=guess_f(f)
        sts=[res.get('B%d_%d'%(p,m)) for m in range(g+1)]
        ok= all(s=='POW' for s in sts[:-1]) and sts[-1]=='NONPOW'
        out.append(dict(p=p,f=f,g=g,dp=dp(p),sts=sts,ok=ok,val=p in EXREC))
    return dict(hub=d,rc=r.returncode,err=r.stderr[-300:],secs=time.time()-t,res=out)
if __name__=='__main__':
    dmax,hi,outf=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    H=hubs(list(primerange(12289,hi)),dmax)
    done=set()
    try:
        for l in open(outf): done.add(json.loads(l)['hub'])
    except FileNotFoundError: pass
    items=sorted((d,ps) for d,ps in H.items() if d not in done)
    print(len(items),'hubs to run',flush=True)
    with open(outf,'a') as fo, ThreadPoolExecutor(4) as ex_:
        for R in ex_.map(runhub, items):
            fo.write(json.dumps(R)+'\n'); fo.flush()
            bad=[x for x in R['res'] if not x['ok']]
            print('hub',R['hub'],'rc',R['rc'],'n',len(R['res']),'bad',bad[:3],'%.0fs'%R['secs'],R['err'][-100:] if R['rc'] else '',flush=True)
