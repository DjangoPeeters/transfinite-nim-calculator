import sys, json, math
from concurrent.futures import ThreadPoolExecutor
from liftgen import *
def est(x): return (x['f']/5+60)*x['d']*math.log2(x['d']) + x['k']**2*20
if __name__=='__main__':
    mode,KMAX,DMAX,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
    lo,hi=(3,12289) if mode in('rec','gap') else (12289,int(sys.argv[5]))
    ps=[p for p in primerange(lo,hi) if (mode!='rec' or p in EXREC) and (mode!='gap' or p not in EXREC)]
    xs=[x for x in map(lift_info,ps) if x and x['k']<=KMAX and x['d']<=DMAX]
    done=set()
    try: done={json.loads(l)['p'] for l in open(out)}
    except FileNotFoundError: pass
    xs=sorted((x for x in xs if x['p'] not in done), key=est)
    print(len(xs),'to run',flush=True)
    with open(out,'a') as fo, ThreadPoolExecutor(4) as ex_:
        for R in ex_.map(lambda x: runlift(x, neg=True), xs):
            fo.write(json.dumps(R)+'\n'); fo.flush()
            if not R['ok']: print('!!',R,flush=True)
