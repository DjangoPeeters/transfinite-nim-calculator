from plan import *
def v(n,l):
    k=0
    while n%l==0: n//=l; k+=1
    return k
def kexpr(h, extra):
    S=QS(h); return ' '.join('K%d'%q for q in S if q%2) + ' n%d'%(head(S)+extra)
def program(p, ms):
    f=ordtwo(p); g=guess_f(f)
    d=math.lcm(D(f), *[degsmall(head(QS(f))+m) for m in ms])
    L=['D %d'%d]
    for j in range(v(d,2)): L.append('FIN %d'%j)
    for l,_ in fac(d):
        if l==2: continue
        L.append('ELT A%d %s'%(l, kexpr(ordtwo(l), ex(l))))
        L.append('ROOT K%d %d A%d'%(l,l,l))
        q=l
        for k in range(2, v(d,l)+1):
            L.append('ROOT K%d %d K%d'%(q*l,l,q)); q*=l
    for m in ms:
        L.append('ELT B%d %s'%(m, kexpr(f,m)))
        L.append('TEST B%d %d'%(m,p))
    L.append('END')
    return d,'\n'.join(L)+'\n'
if __name__=='__main__':
    import sys
    p=int(sys.argv[1]); ms=list(map(int,sys.argv[2:])) or [guess_f(ordtwo(p))]
    print(program(p,ms)[1])
