#include "kummer_lift.hpp"

#include <NTL/GF2E.h>
#include <NTL/GF2X.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

#include <cmath>
#include <cstdlib>
#include <map>
#include <mutex>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace NTL;
using std::map;
using std::string;
using std::vector;

namespace kummer_lift {
namespace {

std::mutex lift_mutex;

uint64_t env_u64(const char* name, uint64_t dflt) {
    const char* s = std::getenv(name);
    return s ? std::strtoull(s, nullptr, 10) : dflt;
}

// ---------- number theory (64-bit, saturating) ----------
const uint64_t BIG = (uint64_t)1 << 62;
uint64_t gcd64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
uint64_t lcm64(uint64_t a, uint64_t b) {
    if (a >= BIG || b >= BIG) return BIG;
    uint64_t g = gcd64(a, b), x = a / g;
    if (x > BIG / b) return BIG;
    return x * b;
}
vector<std::pair<uint64_t, unsigned>> factor(uint64_t n) {
    vector<std::pair<uint64_t, unsigned>> r;
    for (uint64_t pr = 2; pr * pr <= n; pr++) if (n % pr == 0) { unsigned e = 0; while (n % pr == 0) { n /= pr; e++; } r.push_back({pr, e}); }
    if (n > 1) r.push_back({n, 1});
    return r;
}
std::pair<uint64_t, unsigned> prime_power(uint64_t q) { auto f = factor(q); return f[0]; }
unsigned val(uint64_t n, uint64_t l) { unsigned v = 0; while (n % l == 0) { n /= l; v++; } return v; }
uint16_t ord2(uint16_t p) { uint32_t h = 1, v = 2 % p; while (v != 1) { h++; v = (v << 1) % p; } return (uint16_t)h; }

// A finite nimber given by its set bits; the head of Q is the single bit 2^(a-1) for 2^a in Q.
struct finbits { vector<uint64_t> bits; };
finbits head_plus(const vector<uint16_t>& Q, unsigned m) { // the finite nimber *(H + m)
    finbits r; uint64_t hb = 0; bool has = false;
    for (auto q : Q) if ((q & 1) == 0) { hb = (uint64_t)1 << (val(q, 2) - 1); has = true; } // kappa_{2^a} = *2^(2^(a-1))
    if (has && hb < 32) { // small head: add as integers
        uint64_t n = ((uint64_t)1 << hb) + m;
        for (unsigned i = 0; i < 64; i++) if ((n >> i) & 1) r.bits.push_back(i);
        return r;
    }
    for (unsigned i = 0; i < 16; i++) if ((m >> i) & 1) r.bits.push_back(i);
    if (has) r.bits.push_back(hb);
    return r;
}
uint64_t degsmall(const finbits& n) { // degree of a finite nimber
    uint64_t top = 0; bool any = false;
    for (auto b : n.bits) { if (!any || b > top) top = b; any = true; }
    if (!any || top == 0) return 1;
    uint64_t j = 0; while (((uint64_t)1 << j) <= top) j++;
    return (uint64_t)1 << j;
}

struct planner {
    const providers& pr;
    map<uint16_t, vector<uint16_t>> qs;
    map<uint16_t, uint8_t> ex;
    map<uint16_t, uint64_t> dalpha_m;
    explicit planner(const providers& p) : pr(p) {}
    const vector<uint16_t>& Q(uint16_t r) {
        auto it = qs.find(r); if (it != qs.end()) return it->second;
        vector<uint16_t> v; if (!pr.q_set(r, v)) throw std::runtime_error("q_set(" + std::to_string(r) + ") unavailable");
        return qs[r] = v;
    }
    uint8_t E(uint16_t r) {
        auto it = ex.find(r); if (it != ex.end()) return it->second;
        uint8_t e; if (!pr.excess(r, e)) throw std::runtime_error("excess(" + std::to_string(r) + ") unavailable");
        return ex[r] = e;
    }
    uint64_t Dq(uint64_t q) {
        auto pp = prime_power(q);
        if (pp.first == 2) return q;
        return lcm64(q, 1) >= BIG ? BIG : (dalpha(pp.first) >= BIG / q ? BIG : q * dalpha(pp.first));
    }
    uint64_t dalpha(uint64_t l) { // degree of alpha_l = lcm(d(kappa_f(l)), d(*(H + e)))
        auto it = dalpha_m.find(l); if (it != dalpha_m.end()) return it->second;
        const auto& q = Q((uint16_t)l);
        uint64_t d = degsmall(head_plus(q, E((uint16_t)l)));
        for (auto x : q) d = lcm64(d, Dq(x));
        return dalpha_m[l] = d;
    }
};

// ---------- field engine (NTL), state guarded by lift_mutex ----------
long kdeg; ZZ Nk; vector<GF2E> F;

string key(const GF2E& x) {
    long nb = (deg(rep(x)) + 8) / 8; if (nb < 1) nb = 1;
    string s(nb, '\0'); BytesFromGF2X((unsigned char*)&s[0], rep(x), nb); return s;
}
GF2E nimconst(const finbits& n) {
    GF2E r; clear(r);
    for (auto i : n.bits) {
        GF2E t; set(t);
        for (unsigned j = 0; ((uint64_t)1 << j) <= i; j++) if ((i >> j) & 1) {
            if (j >= F.size()) throw std::runtime_error("finite nimber outside the field");
            t *= F[j];
        }
        r += t;
    }
    return r;
}
GF2E rand_nonzero() { GF2E z; do random(z); while (IsZero(z)); return z; }
GF2E frob(GF2E x, long k) { for (long i = 0; i < k; i++) sqr(x, x); return x; }
GF2E normchain(const GF2E& x, long k, long m) { // prod_{i<m} x^(2^(ik))
    if (m == 1) return x;
    if (m % 2 == 0) { GF2E y = normchain(x, k, m / 2); return y * frob(y, k * (m / 2)); }
    GF2E y = normchain(x, k, m - 1); return x * frob(y, k);
}
GF2E as_root(const GF2E& c, long k) { // root of X^2+X+c in the subfield of degree k
    ZZ e = Nk / (power2_ZZ(k) - 1); GF2E u, tr;
    while (true) { u = power(rand_nonzero(), e); tr = u; GF2E t = u; for (long i = 1; i < k; i++) { sqr(t, t); tr += t; } if (IsOne(tr)) break; }
    vector<GF2E> up(k); up[0] = u; for (long i = 1; i < k; i++) sqr(up[i], up[i - 1]);
    vector<GF2E> S(k); GF2E suff; clear(suff); for (long j = k - 1; j >= 0; j--) { S[j] = suff; suff += up[j]; }
    GF2E x; clear(x); GF2E cp = c; for (long i = 0; i < k - 1; i++) { x += cp * S[i]; sqr(cp, cp); }
    if (!IsZero(x * x + x + c)) throw std::runtime_error("Artin-Schreier root failed");
    return x;
}
GF2E ellroot(const GF2E& a, long l, long kd) { // an l-th root of a in the subfield of degree kd
    ZZ n = power2_ZZ(kd) - 1; ZZ L(l); long s = 0; ZZ t = n; while (divide(t, t, L)) s++;
    if (s == 0) { GF2E r = power(a, InvMod(L % n, n)); if (power(r, l) != a) throw std::runtime_error("root check failed"); return r; }
    ZZ ls = power(L, s), A, B, g0; XGCD(g0, A, B, ls, t);
    GF2E a1 = power(a, ((B * t) % n + n) % n), a2 = power(a, ((A * ls) % n + n) % n);
    GF2E r2; if (t == 1) set(r2); else r2 = power(a2, InvMod(L % t, t));
    GF2E z, g; ZZ nl = n / L;
    do { z = normchain(rand_nonzero(), kd, kdeg / kd); } while (IsZero(z) || IsOne(power(z, nl)));
    g = power(z, t);
    GF2E gam = power(g, power(L, s - 1));
    long m = (long)std::ceil(std::sqrt((double)l)) + 1;
    std::unordered_map<string, long> tab; GF2E cur; set(cur);
    for (long j = 0; j < m; j++) { tab[key(cur)] = j; cur *= gam; }
    GF2E giant = inv(power(gam, m)), ginv = inv(g); ZZ Lg(0);
    for (long i = 0; i < s; i++) {
        GF2E h = power(a1 * power(ginv, Lg), power(L, s - 1 - i)); long di = -1; GF2E y = h;
        for (long k = 0; k <= m; k++) { auto it = tab.find(key(y)); if (it != tab.end()) { di = k * m + it->second; break; } y *= giant; }
        if (di < 0) throw std::runtime_error("discrete log failed");
        Lg += ZZ(di) * power(L, i);
    }
    if (Lg % L != 0) throw std::runtime_error("element is not an l-th power");
    GF2E r = power(g, Lg / L) * r2;
    if (power(r, l) != a) throw std::runtime_error("root check failed");
    return r;
}

// L = K[Y]/(Y^q - A)
typedef vector<GF2E> LE;
long Lq, SW, fL; vector<GF2E> Apow;
GF2E frobK(GF2E x, long e) { e %= kdeg; if (e < 0) e += kdeg; for (long i = 0; i < e; i++) sqr(x, x); return x; }
void pack(GF2X& X, const LE& x) {
    long n = Lq * SW; X.xrep.SetLength(n); _ntl_ulong* w = X.xrep.elts();
    for (long i = 0; i < n; i++) w[i] = 0;
    for (long j = 0; j < Lq; j++) { const GF2X& r = rep(x[j]); long L = r.xrep.length(); for (long i = 0; i < L; i++) w[j * SW + i] = r.xrep[i]; }
    X.normalize();
}
LE Lmul(const LE& x, const LE& y) { // Kronecker-packed product, then fold Y^(q+j) = A Y^j
    GF2X X, Yp, Z; pack(X, x); pack(Yp, y); mul(Z, X, Yp);
    long zl = Z.xrep.length(); LE r(Lq);
    for (long j = 0; j < 2 * Lq - 1; j++) {
        long st = j * SW; if (st >= zl) break;
        long len = std::min(SW, zl - st); GF2X b; b.xrep.SetLength(len);
        for (long i = 0; i < len; i++) b.xrep[i] = Z.xrep[st + i];
        b.normalize(); GF2E c; conv(c, b);
        if (j < Lq) r[j] += c; else r[j - Lq] += c * Apow[1];
    }
    return r;
}
LE Lsqr(const LE& x) { LE r(Lq); for (long j = 0; j < Lq; j++) { GF2E t = sqr(x[j]); long e = 2 * j; if (e < Lq) r[e] += t; else r[e - Lq] += t * Apow[1]; } return r; }
bool Lisone(const LE& x) { if (!IsOne(x[0])) return false; for (long j = 1; j < Lq; j++) if (!IsZero(x[j])) return false; return true; }
bool Leq(const LE& x, const LE& y) { for (long j = 0; j < Lq; j++) if (x[j] != y[j]) return false; return true; }
struct FrobPow { long i; GF2E c; long r; }; // phi^i(Y) = c * Y^r, phi = Frob^f
long fexp(long i) { return conv<long>((ZZ(fL) * i) % kdeg); }
FrobPow compose(const FrobPow& A, const FrobPow& B) {
    FrobPow R; R.i = A.i + B.i;
    GF2E t = frobK(B.c, fexp(A.i)) * power(A.c, B.r);
    long e = (long)(((__int128)A.r * B.r) / Lq); R.r = (long)(((__int128)A.r * B.r) % Lq);
    R.c = t * power(Apow[1], e); return R;
}
LE applyFrob(const FrobPow& Fp, const LE& x) {
    long ek = fexp(Fp.i); LE r(Lq); GF2E cj; set(cj);
    for (long j = 0; j < Lq; j++) {
        GF2E t = frobK(x[j], ek) * cj; long e = (long)((__int128)Fp.r * j);
        t *= Apow[e / Lq]; r[e % Lq] += t; cj *= Fp.c;
    }
    return r;
}
LE Lpow(const LE& x, const ZZ& e) { // left-to-right, 4-bit window
    vector<LE> tab(16); LE x2 = Lsqr(x); tab[1] = x; for (int i = 3; i < 16; i += 2) tab[i] = Lmul(tab[i - 2], x2);
    LE r(Lq); set(r[0]); long i = NumBits(e) - 1;
    while (i >= 0) {
        if (!bit(e, i)) { r = Lsqr(r); i--; continue; }
        long j = std::max(0L, i - 3); while (!bit(e, j)) j++;
        long v = 0; for (long t = i; t >= j; t--) { r = Lsqr(r); v = 2 * v + bit(e, t); }
        r = Lmul(r, tab[v]); i = j - 1;
    }
    return r;
}
bool lift_is_pth_power(long q, const GF2E& A, const GF2E& C, long f, long p) {
    Lq = q; fL = f; SW = (2 * kdeg + NTL_BITS_PER_LONG - 1) / NTL_BITS_PER_LONG + 1;
    Apow.assign(q + 1, GF2E()); set(Apow[0]); for (long i = 1; i <= q; i++) Apow[i] = Apow[i - 1] * A;
    ZZ two_f = power2_ZZ(f); FrobPow F1; F1.i = 1; F1.r = conv<long>(two_f % q); F1.c = power(A, (two_f - F1.r) / q);
    LE beta(q); beta[0] = C; set(beta[1]);
    long mm = (kdeg * q) / f; // [L : GF(2^f)]
    LE P = beta; FrobPow FP = F1; ZZ M(mm);
    for (long b = NumBits(M) - 2; b >= 0; b--) {
        P = Lmul(P, applyFrob(FP, P)); FP = compose(FP, FP);
        if (bit(M, b)) { P = Lmul(beta, applyFrob(F1, P)); FP = compose(F1, FP); }
    }
    if (!Leq(applyFrob(F1, P), P)) throw std::runtime_error("norm is not in GF(2^f)");
    return Lisone(Lpow(P, (two_f - 1) / p));
}

} // namespace

bool enabled() {
    static const bool on = (std::getenv("NIM_NO_LIFT") == nullptr);
    return on;
}

int test(uint16_t p, uint8_t m, const providers& pr, string* info) {
    try {
        planner pl(pr);
        const uint16_t f = ord2(p);
        const vector<uint16_t> Qp = pl.Q(p);
        uint64_t qs = 0; for (auto q : Qp) if ((q & 1) && q > qs) qs = q;
        if (qs == 0) return -1;
        const uint64_t l = prime_power(qs).first;
        const finbits tail = head_plus(Qp, m);
        uint64_t k = lcm64(pl.dalpha(l), degsmall(tail));
        for (auto q : Qp) if (q != qs) k = lcm64(k, pl.Dq(q));
        const uint64_t maxk = env_u64("NIM_LIFT_MAX_K", 60000), maxd = env_u64("NIM_LIFT_MAX_D", 100000000);
        if (k >= BIG || k % l == 0 || k > maxk || qs * k > maxd) return -1;
        // values needed to build K: Q-sets and excesses of every odd prime dividing k, and of l
        const auto kf = factor(k);
        for (auto& pe : kf) if (pe.first != 2) { pl.Q((uint16_t)pe.first); pl.E((uint16_t)pe.first); }
        pl.Q((uint16_t)l); pl.E((uint16_t)l);

        std::lock_guard<std::mutex> lock(lift_mutex);
        GF2EPush push;
        kdeg = (long)k; Nk = power2_ZZ(kdeg) - 1;
        { GF2X P; BuildSparseIrred(P, kdeg); GF2E::init(P); }
        SetSeed(ZZ(12345));
        F.clear();
        for (unsigned j = 0; j < val(k, 2); j++) { GF2E c; set(c); for (unsigned i = 0; i < j; i++) c *= F[i]; F.push_back(as_root(c, 2L << j)); }
        map<uint64_t, GF2E> K; // kappa_q for odd prime powers q dividing k
        auto alpha = [&](uint64_t r) {
            const auto& Qr = pl.Q((uint16_t)r);
            GF2E a = nimconst(head_plus(Qr, pl.E((uint16_t)r)));
            for (auto q : Qr) if (q & 1) a += K.at(q);
            return a;
        };
        for (auto& pe : kf) {
            if (pe.first == 2) continue;
            const uint64_t r = pe.first;
            K[r] = ellroot(alpha(r), (long)r, (long)pl.Dq(r));
            uint64_t q = r;
            for (unsigned i = 2; i <= pe.second; i++) { K[q * r] = ellroot(K[q], (long)r, (long)pl.Dq(q * r)); q *= r; }
        }
        const GF2E A = alpha(l);
        GF2E C = nimconst(tail);
        for (auto q : Qp) if ((q & 1) && q != qs) C += K.at(q);
        const bool pow = lift_is_pth_power((long)qs, A, C, f, p);
        if (info) *info = "Kummer lift: q = " + std::to_string(qs) + ", k = " + std::to_string(k) + ", d = " + std::to_string(qs * k);
        return pow ? 0 : 1;
    } catch (const std::exception& e) {
        if (info) *info = string("Kummer lift not used: ") + e.what();
        return -1;
    }
}

} // namespace kummer_lift
