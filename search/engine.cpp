// Field engine: builds Lenstra's kappa's inside GF(2^d) and tests p-th powers.
#include <NTL/GF2E.h>
#include <NTL/GF2X.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <sstream>
#include <map>
#include <unordered_map>
#include <vector>
#include <chrono>
using namespace NTL; using namespace std;
static map<string,GF2E> E; static vector<GF2E> F; static ZZ N; static long d;
static string key(const GF2E& x){ long nb=(deg(rep(x))+8)/8; if(nb<1) nb=1; string s(nb,'\0'); BytesFromGF2X((unsigned char*)&s[0], rep(x), nb); return s;}
static GF2E nimconst(const ZZ& n){ // finite nimber n in the F_j basis
  GF2E r; clear(r);
  for(long i=0;i<NumBits(n);i++) if(bit(n,i)){ GF2E t; set(t);
    for(long j=0;(1L<<j)<=i;j++) if((i>>j)&1){ if(j>=(long)F.size()){cerr<<"need F_"<<j<<endl; exit(2);} t*=F[j]; }
    r+=t; }
  return r;
}
static GF2E rand_nonzero(){ GF2E z; do random(z); while(IsZero(z)); return z; }
// root of X^2+X+c
static GF2E as_root(const GF2E& c, long k){ // root of X^2+X+c inside the subfield of degree k (k | d)
  ZZ e=N/(power2_ZZ(k)-1); GF2E u; GF2E tr;
  while(true){ u=power(rand_nonzero(),e); tr=u; GF2E t=u; for(long i=1;i<k;i++){ sqr(t,t); tr+=t; } if(IsOne(tr)) break; }
  vector<GF2E> up(k); up[0]=u; for(long i=1;i<k;i++) sqr(up[i],up[i-1]);
  vector<GF2E> S(k); GF2E suff; clear(suff); for(long j=k-1;j>=0;j--){ S[j]=suff; suff+=up[j]; }
  GF2E x; clear(x); GF2E cp=c; for(long i=0;i<k-1;i++){ x+=cp*S[i]; sqr(cp,cp);} 
  if(!IsZero(x*x+x+c)){ cerr<<"AS root failed"<<endl; exit(3);} return x;
}
static GF2E frob(GF2E x, long k){ for(long i=0;i<k;i++) sqr(x,x); return x; }
static GF2E normchain(const GF2E& x, long k, long m){ // prod_{i<m} x^(2^(ik))
  if(m==1) return x;
  if(m%2==0){ GF2E y=normchain(x,k,m/2); return y*frob(y,k*(m/2)); }
  GF2E y=normchain(x,k,m-1); return x*frob(y,k);
}
static GF2E ellroot(const GF2E& a, long l, long kdeg){ // root in subfield of degree kdeg
  ZZ n=power2_ZZ(kdeg)-1;
  ZZ L(l); long s=0; ZZ t=n; while(divide(t,t,L)) s++;
  if(s==0){ ZZ u=InvMod(L%n, n); GF2E r=power(a,u); if(power(r,l)!=a){cerr<<"root check0 failed"<<endl; exit(6);} return r; }
  ZZ ls=power(L,s); ZZ A,B,g0; XGCD(g0,A,B,ls,t);
  GF2E a1=power(a, ((B*t)%n+n)%n); GF2E a2=power(a, ((A*ls)%n+n)%n);
  GF2E r2; if(t==1) set(r2); else r2=power(a2, InvMod(L%t, t));
  GF2E z,g; ZZ nl=n/L; do{ z=normchain(rand_nonzero(),kdeg,d/kdeg); }while(IsZero(z)||IsOne(power(z,nl))); g=power(z,t);
  GF2E gam=power(g, power(L,s-1));
  long m=(long)ceil(sqrt((double)l))+1; unordered_map<string,long> tab; GF2E cur; set(cur);
  for(long j=0;j<m;j++){ tab[key(cur)]=j; cur*=gam; }
  GF2E giant=inv(power(gam,m));
  ZZ Lg(0); GF2E ginv=inv(g);
  for(long i=0;i<s;i++){
    GF2E h=a1*power(ginv,Lg); h=power(h,power(L,s-1-i)); long di=-1; GF2E y=h;
    for(long k=0;k<=m;k++){ auto it=tab.find(key(y)); if(it!=tab.end()){ di=k*m+it->second; break;} y*=giant; }
    if(di<0){cerr<<"dlog fail"<<endl; exit(4);} Lg+=ZZ(di)*power(L,i);
  }
  if(Lg%L!=0){ cerr<<"NOT_ELL_POWER l="<<l<<endl; exit(5);}
  GF2E r1=power(g,Lg/L); GF2E r=r1*r2; if(power(r,l)!=a){cerr<<"root check failed l="<<l<<endl; exit(6);} return r;
}

// ---------- Kummer lift: L = K[Y]/(Y^q - A), K = current field (degree d) ----------
typedef vector<GF2E> LE;
static long Lq; static vector<GF2E> Apow; // A^m for m <= q
static GF2E frobK(GF2E x, long e){ e%=d; if(e<0) e+=d; for(long i=0;i<e;i++) sqr(x,x); return x; }
static long SW; // stride in words
static void pack(GF2X& X, const LE& x){
  long n=Lq*SW; X.xrep.SetLength(n); _ntl_ulong* w=X.xrep.elts(); for(long i=0;i<n;i++) w[i]=0;
  for(long j=0;j<Lq;j++){ const GF2X& r=rep(x[j]); long L=r.xrep.length(); for(long i=0;i<L;i++) w[j*SW+i]=r.xrep[i]; }
  X.normalize();
}
static LE Lfold(vector<GF2X>& blocks){ // blocks: 2q-1 unreduced coefficient polys
  LE r(Lq); 
  for(long j=0;j<(long)blocks.size();j++){ GF2E c; conv(c, blocks[j]); if(j<Lq) r[j]+=c; else r[j-Lq]+=c*Apow[1]; }
  return r;
}
static LE Lmul(const LE& x, const LE& y){
  GF2X X,Yp,Z; pack(X,x); pack(Yp,y); mul(Z,X,Yp);
  long nb=2*Lq-1; vector<GF2X> blocks(nb); long zl=Z.xrep.length();
  for(long j=0;j<nb;j++){ GF2X& b=blocks[j]; long st=j*SW; if(st>=zl) break; long len=min(SW, zl-st); b.xrep.SetLength(len); for(long i=0;i<len;i++) b.xrep[i]=Z.xrep[st+i]; b.normalize(); }
  return Lfold(blocks);
}
static LE Lsqr(const LE& x){ LE r(Lq); for(long j=0;j<Lq;j++){ GF2E t=sqr(x[j]); long e=2*j; if(e<Lq) r[e]+=t; else r[e-Lq]+=t*Apow[1]; } return r; }
static bool Lisone(const LE& x){ if(!IsOne(x[0])) return false; for(long j=1;j<Lq;j++) if(!IsZero(x[j])) return false; return true; }
static bool Leq(const LE& x,const LE& y){ for(long j=0;j<Lq;j++) if(x[j]!=y[j]) return false; return true; }
// phi^i (Y) = c * Y^r ; phi = Frob^(fL)
struct FrobPow { long i; GF2E c; long r; };
static long fL;
static FrobPow compose(const FrobPow& A, const FrobPow& B){ // phi^(A.i+B.i)
  FrobPow R; R.i=A.i+B.i; // phi^Ai(c_B Y^rB) = frob^(f Ai)(c_B) * (c_A Y^rA)^rB
  GF2E t=frobK(B.c, (long)((ZZ(fL)*A.i)%d==0?0:conv<long>((ZZ(fL)*A.i)%d)));
  t*=power(A.c, B.r); long e=(long)((__int128)A.r*B.r / Lq); R.r=(long)((__int128)A.r*B.r % Lq);
  t*=power(Apow[1], e); R.c=t; return R;
}
static LE applyFrob(const FrobPow& F, const LE& x){
  long ek=conv<long>((ZZ(fL)*F.i)%d); LE r(Lq); GF2E cj; set(cj);
  for(long j=0;j<Lq;j++){ GF2E t=frobK(x[j],ek)*cj; long e=(long)((__int128)F.r*j); long ex=e/Lq, ix=e%Lq; t*= (ex<=Lq? Apow[ex] : power(Apow[1],ex)); r[ix]+=t; cj*=F.c; }
  return r;
}
static LE Lpow(const LE& x, const ZZ& e){ // left-to-right, window 4
  vector<LE> tab(16); LE x2=Lsqr(x); tab[1]=x; for(int i=3;i<16;i+=2) tab[i]=Lmul(tab[i-2],x2);
  LE r(Lq); set(r[0]); long nb=NumBits(e); long i=nb-1;
  while(i>=0){ if(!bit(e,i)){ r=Lsqr(r); i--; continue; } long j=max(0L,i-3); while(!bit(e,j)) j++; long v=0; for(long t=i;t>=j;t--){ r=Lsqr(r); v=2*v+bit(e,t);} r=Lmul(r,tab[v]); i=j-1; }
  return r;
}
static void do_lift(long q, const GF2E& A, const GF2E& C, long f, const ZZ& p, long m){
  Lq=q; fL=f; SW=(2*d+NTL_BITS_PER_LONG-1)/NTL_BITS_PER_LONG+1;
  Apow.assign(q+1,GF2E()); set(Apow[0]); for(long i=1;i<=q;i++) Apow[i]=Apow[i-1]*A;
  // phi(Y)=Y^(2^f) = A^t Y^r, 2^f = q t + r
  ZZ two_f=power2_ZZ(f); FrobPow F1; F1.i=1; F1.r=conv<long>(two_f%q); F1.c=power(A,(two_f-F1.r)/q);
  LE beta(q); beta[0]=C; set(beta[1]); // beta = Y + C
  long mm=(d*q)/f; // [L:M]
  // N = prod_{i<mm} phi^i(beta), binary method on mm
  LE P=beta; FrobPow FP=F1; // P = prod_{i<len} phi^i(beta), FP = phi^len
  long nb=NumBits(ZZ(mm)); 
  for(long b=nb-2;b>=0;b--){ LE Q=applyFrob(FP,P); P=Lmul(P,Q); FP=compose(FP,FP); 
    if(bit(ZZ(mm),b)){ P=Lmul(beta, applyFrob(F1,P)); FP=compose(F1,FP);} }
  bool inM=Leq(applyFrob(F1,P),P);
  LE v=Lpow(P,(two_f-1)/p);
  cout<<"LIFT "<<m<<" "<<p<<" "<<(Lisone(v)?"POW":"NONPOW")<<" inM="<<inM<<endl;
}
int main(){
  string line; auto T0=chrono::steady_clock::now(); SetSeed(ZZ(12345));
  while(getline(cin,line)){ istringstream is(line); string op; is>>op; if(op.empty()) continue;
    if(op=="D"){ is>>d; GF2X P; BuildSparseIrred(P,d); GF2E::init(P); N=power2_ZZ(d)-1; F.clear(); E.clear(); }
    else if(op=="FIN"){ long j; is>>j; GF2E c; set(c); for(long i=0;i<j;i++) c*=F[i]; F.push_back(as_root(c, 2L<<j)); }
    else if(op=="ELT"){ string name; is>>name; GF2E x; clear(x); string tok; while(is>>tok){ if(tok[0]=='n'){ x+=nimconst(conv<ZZ>(tok.substr(1).c_str())); } else { auto it=E.find(tok); if(it==E.end()){cerr<<"missing "<<tok<<endl; return 7;} x+=it->second; } } E[name]=x; }
    else if(op=="ROOT"){ string name,src; long l,k; is>>name>>l>>src>>k; if(d%k){cerr<<"bad k"<<endl; return 8;} E[name]=ellroot(E.at(src),l,k); }
    else if(op=="TESTF"){ string name; long f,dp; ZZ p; is>>name>>p>>f>>dp; if(d%dp||dp%f){cerr<<"bad dp"<<endl; return 9;}
      GF2E x=E.at(name); GF2E nx=normchain(x,f,dp/f); /* x in degree-dp subfield: norm to GF(2^f) */
      if(frob(x,dp)!=x){cerr<<"elt not in subfield "<<name<<endl; return 10;}
      GF2E v=power(nx,(power2_ZZ(f)-1)/p); cout<<"TEST "<<name<<" "<<p<<" "<<(IsOne(v)?"POW":"NONPOW")<<endl; }
    else if(op=="TEST"){ string name; is>>name; ZZ p; cout<<"TEST "<<name; while(is>>p){ GF2E v=power(E.at(name), N/p); cout<<" "<<(IsOne(v)?"POW":"NONPOW"); } cout<<endl; }
    else if(op=="LIFT"){ string An,Cn; long q,f,m; ZZ p; is>>q>>An>>Cn>>f>>p>>m; do_lift(q,E.at(An),E.at(Cn),f,p,m); }
    else if(op=="END"){ double s=chrono::duration<double>(chrono::steady_clock::now()-T0).count(); cout<<"END "<<d<<" "<<s<<endl; T0=chrono::steady_clock::now(); }
  }
}
