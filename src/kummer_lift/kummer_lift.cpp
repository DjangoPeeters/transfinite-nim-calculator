#include "kummer_lift.hpp"

#include <NTL/GF2E.h>
#include <NTL/GF2X.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

// The threaded paths (NIM_LIFT_THREADS > 1, NIM_LIFT_MUL_DEPTH > 0) use GF2E in several threads at
// once; without NTL_THREADS NTL keeps its modulus and scratch space in plain globals, and those
// threads would race silently.
#ifndef NTL_THREADS
#error "NTL must be built with NTL_THREADS=on (see README, Kummer lift)"
#endif

#include <cmath>
#include <cstdio>
#include <fstream>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <mutex>
#include <thread>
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

// ---------- progress output for long lifts ----------
// A lift of degree at least NIM_LIFT_PROGRESS_D (default 10^8) can run for hours with nothing else
// printed, so it reports each norm step and every 32 bits of the final exponent on stdout.
bool prog_on = false; std::time_t prog_t0 = 0;
void progress(const string& msg) {
    if (!prog_on) return;
    const long s = (long)(std::time(nullptr) - prog_t0);
    char buf[32]; std::snprintf(buf, sizeof buf, "%ld:%02ld:%02ld", s / 3600, (s / 60) % 60, s % 60);
    std::cout << "[kummer_lift +" << buf << "] " << msg << std::endl;
}
void progress_start(uint64_t d) {
    prog_on = d >= env_u64("NIM_LIFT_PROGRESS_D", 100000000);
    prog_t0 = std::time(nullptr);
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

// ---------- big GF2X products, split over a few threads (Karatsuba) ----------
// NTL multiplies the Kronecker-packed operands; for the largest lifts one product is minutes of
// work, so the top Karatsuba levels run in parallel. NIM_LIFT_MUL_DEPTH sets the depth (0 = off).
long mul_depth() { static const long d = (long)env_u64("NIM_LIFT_MUL_DEPTH", 2); return d; }
// NIM_LIFT_THREADS: threads for the coefficient-wise work around the big products (Frobenius
// columns, squarings, unpacking). Default: every core the process may use.
long lift_threads() {
    static const long n = [] {
        long d = (long)std::thread::hardware_concurrency(); if (d < 1) d = 1;
        long v = (long)env_u64("NIM_LIFT_THREADS", (uint64_t)d); return v < 1 ? 1L : v;
    }();
    return n;
}
// fn(i) for i in [0, n), on up to lift_threads() threads sharing the current GF2E modulus. The
// calls must write disjoint data.
template <typename Fn> void par_for(long n, Fn fn) {
    const long nth = std::min(lift_threads(), n);
    if (nth <= 1) { for (long i = 0; i < n; i++) fn(i); return; }
    GF2EContext ctx; ctx.save();
    vector<std::thread> th;
    for (long t = 0; t < nth; t++) th.push_back(std::thread([&, t] { ctx.restore(); for (long i = t; i < n; i += nth) fn(i); }));
    for (auto& x : th) x.join();
}
void wslice(GF2X& out, const GF2X& a, long lo, long hi) {
    long n = a.xrep.length(); lo = std::min(lo, n); hi = std::min(hi, n); long len = std::max(0L, hi - lo);
    out.xrep.SetLength(len);
    for (long i = 0; i < len; i++) out.xrep[i] = a.xrep[lo + i];
    out.normalize();
}
void addshift(GF2X& z, const GF2X& x, long wsh) { // z += x << (wsh words)
    long need = x.xrep.length() + wsh;
    if (z.xrep.length() < need) { long old = z.xrep.length(); z.xrep.SetLength(need); for (long i = old; i < need; i++) z.xrep[i] = 0; }
    for (long i = 0; i < x.xrep.length(); i++) z.xrep[i + wsh] ^= x.xrep[i];
    z.normalize();
}
void mul_big(GF2X& Z, const GF2X& A, const GF2X& B, long depth) {
    long n = std::max(A.xrep.length(), B.xrep.length());
    if (depth <= 0 || n < 20000) { mul(Z, A, B); return; }
    long h = (n + 1) / 2;
    GF2X A0, A1, B0, B1; wslice(A0, A, 0, h); wslice(A1, A, h, n); wslice(B0, B, 0, h); wslice(B1, B, h, n);
    GF2X Am = A0 + A1, Bm = B0 + B1, P0, P1, P2;
    std::thread t1([&] { mul_big(P0, A0, B0, depth - 1); });
    std::thread t2([&] { mul_big(P2, A1, B1, depth - 1); });
    mul_big(P1, Am, Bm, depth - 1);
    t1.join(); t2.join();
    P1 += P0; P1 += P2;
    Z = P0; addshift(Z, P1, h); addshift(Z, P2, 2 * h);
}

// L = K[Y]/(Y^q - A)
typedef vector<GF2E> LE;
long Lq, SW, fL; vector<GF2E> Apow;
// x -> x^(2^e) is GF(2)-linear, and every coefficient of a lifted element needs the same e, so
// the images of the basis are computed once (kdeg multiplications) and reused as a table. The
// table is indexed by chunks of FT_B bits of x ("four Russians"): entry (c, v) is the image of the
// chunk value v at chunk c, so applying the map costs kdeg/FT_B row XORs instead of one per set
// bit (about kdeg/2). FT_B is 8 when that table fits in 64 MB, else 4.
long FT_e = -1, FT_W = 0, FT_B = 4; vector<_ntl_ulong> FT_tab;
void frob_table(long e) {
    if (FT_e == e) return;
    FT_e = e; FT_W = (kdeg + NTL_BITS_PER_LONG - 1) / NTL_BITS_PER_LONG;
    const long chunks8 = (kdeg + 7) / 8;
    FT_B = ((double)chunks8 * 256 * FT_W * sizeof(_ntl_ulong) <= 64.0 * 1024 * 1024) ? 8 : 4;
    const long V = 1L << FT_B, chunks = (kdeg + FT_B - 1) / FT_B;
    FT_tab.assign((size_t)chunks * V * FT_W, 0);
    GF2X xx; SetCoeff(xx, 1); GF2E g; conv(g, xx);
    for (long i = 0; i < e; i++) sqr(g, g);
    GF2E cur; set(cur);
    for (long i = 0; i < kdeg; i++) { // basis image i goes to entry (i / FT_B, 1 << (i % FT_B))
        const GF2X& r = rep(cur); long L = r.xrep.length();
        _ntl_ulong* dst = &FT_tab[((size_t)(i / FT_B) * V + (1L << (i % FT_B))) * FT_W];
        for (long w = 0; w < L; w++) dst[w] = r.xrep[w];
        cur *= g;
    }
    for (long c = 0; c < chunks; c++) { // entry v = entry (v without its top bit) + entry (top bit)
        _ntl_ulong* base = &FT_tab[(size_t)c * V * FT_W];
        for (long v = 3; v < V; v++) {
            long top = 1; while ((top << 1) <= v) top <<= 1;
            if (v == top) continue;
            const _ntl_ulong* a = base + (size_t)(v - top) * FT_W;
            const _ntl_ulong* b = base + (size_t)top * FT_W;
            _ntl_ulong* d = base + (size_t)v * FT_W;
            for (long w = 0; w < FT_W; w++) d[w] = a[w] ^ b[w];
        }
    }
}
GF2E frobK_ro(const GF2E& x, long e) { // the table for e must already be built
    e %= kdeg; if (e < 0) e += kdeg;
    if (e == 0) return x;
    const GF2X& r = rep(x); const long L = r.xrep.length(), W = FT_W, B = FT_B, V = 1L << B;
    const long chunks = std::min((L * NTL_BITS_PER_LONG + B - 1) / B, (kdeg + B - 1) / B);
    vector<_ntl_ulong> acc(W, 0);
    for (long c = 0; c < chunks; c++) {
        const long bit = c * B;
        const _ntl_ulong v = (r.xrep[bit / NTL_BITS_PER_LONG] >> (bit % NTL_BITS_PER_LONG)) & (_ntl_ulong)(V - 1);
        if (!v) continue;
        const _ntl_ulong* src = &FT_tab[((size_t)c * V + v) * W];
        for (long i = 0; i < W; i++) acc[i] ^= src[i];
    }
    GF2X out; out.xrep.SetLength(W);
    for (long i = 0; i < W; i++) out.xrep[i] = acc[i];
    out.normalize();
    GF2E res; conv(res, out); return res;
}
GF2E frobK(const GF2E& x, long e) {
    e %= kdeg; if (e < 0) e += kdeg;
    if (e == 0) return x;
    frob_table(e);
    return frobK_ro(x, e);
}
void pack(GF2X& X, const LE& x) {
    long n = Lq * SW; X.xrep.SetLength(n); _ntl_ulong* w = X.xrep.elts();
    for (long i = 0; i < n; i++) w[i] = 0;
    for (long j = 0; j < Lq; j++) { const GF2X& r = rep(x[j]); long L = r.xrep.length(); for (long i = 0; i < L; i++) w[j * SW + i] = r.xrep[i]; }
    X.normalize();
}
LE Lmul(const LE& x, const LE& y) { // Kronecker-packed product, then fold Y^(q+j) = A Y^j
    GF2X X, Yp, Z; pack(X, x); pack(Yp, y); mul_big(Z, X, Yp, mul_depth());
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
LE mulBeta(const GF2E& C, const LE& x) { // (Y + C) x with Y^q = A
    LE r(Lq); r[0] = x[Lq - 1] * Apow[1] + C * x[0];
    for (long j = 1; j < Lq; j++) r[j] = x[j - 1] + C * x[j];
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
// Sliding-window width for an exponent of nb bits: about nb/(w+1) products in the loop plus
// 2^(w-1) - 1 to build the table of odd powers; take the w that minimizes the sum.
long window_bits(long nb) {
    long best = 1; double cost = 1e300;
    for (long w = 1; w <= 10; w++) { double c = (double)nb / (w + 1) + (double)(1L << (w - 1)); if (c < cost) { cost = c; best = w; } }
    return best;
}
LE Lpow(const LE& x, const ZZ& e, bool report = false) { // left-to-right sliding window
    const long w = window_bits(NumBits(e)), T = 1L << w;
    vector<LE> tab(T); LE x2 = Lsqr(x); tab[1] = x; for (long i = 3; i < T; i += 2) tab[i] = Lmul(tab[i - 2], x2);
    LE r(Lq); set(r[0]); long i = NumBits(e) - 1;
    const long nb = NumBits(e); long next_report = nb - 32;
    while (i >= 0) {
        if (report && i <= next_report) { progress("final test: " + std::to_string(nb - 1 - i) + "/" + std::to_string(nb) + " exponent bits"); next_report -= 32; }
        if (!bit(e, i)) { r = Lsqr(r); i--; continue; }
        long j = std::max(0L, i - (w - 1)); while (!bit(e, j)) j++;
        long v = 0; for (long t = i; t >= j; t--) { r = Lsqr(r); v = 2 * v + bit(e, t); }
        r = Lmul(r, tab[v]); i = j - 1;
    }
    return r;
}
// ---------- second level: L2 = L[Z]/(Z^q2 - A2), A2 = Y + a with a in K ----------
// Used when one level would still need too large a K: the top kappa_{q2} and the kappa_{q1} just
// below it are both held as Kummer variables, so K shrinks by the factor q1.
typedef vector<LE> L2E; // q2 columns, each an element of L = K[Y]/(Y^q1 - A1)
long Q2; vector<LE> A2pow;
void addTo(LE& a, const LE& b) { for (long i = 0; i < Lq; i++) a[i] += b[i]; }
void pack2(GF2X& X, const L2E& x) {
    long S1 = 2 * Lq - 1, n = S1 * Q2 * SW; X.xrep.SetLength(n); _ntl_ulong* w = X.xrep.elts();
    par_for(Q2, [&](long j2) {
        _ntl_ulong* col = w + (size_t)S1 * j2 * SW;
        for (long i = 0; i < S1 * SW; i++) col[i] = 0;
        for (long j1 = 0; j1 < Lq; j1++) {
            const GF2X& r = rep(x[j2][j1]); long L = r.xrep.length();
            for (long i = 0; i < L; i++) col[j1 * SW + i] = r.xrep[i];
        }
    });
    for (long i = (long)S1 * Q2 * SW; i < n; i++) w[i] = 0;
    X.normalize();
}
GF2E A2const; // the "a" of A2 = Y + a
LE mulA2(const LE& x) { // A2 is a binomial, so this is a shift and a scaling, not a product
    LE r(Lq); GF2E top = x[Lq - 1];
    for (long j = Lq - 1; j >= 1; j--) r[j] = x[j - 1] + A2const * x[j];
    r[0] = A2const * x[0] + top * Apow[1];
    return r;
}
L2E Mul2(const L2E& x, const L2E& y) { // one Kronecker product in both directions, then fold
    GF2X X, Yp, Z; pack2(X, x); pack2(Yp, y); mul_big(Z, X, Yp, mul_depth());
    long S1 = 2 * Lq - 1, nb2 = 2 * Q2 - 1, zl = Z.xrep.length();
    vector<LE> cols(nb2, LE(Lq));
    par_for(nb2, [&](long i2) {
        for (long i1 = 0; i1 < S1; i1++) {
            long st = (i1 + S1 * i2) * SW; if (st >= zl) continue;
            long len = std::min(SW, zl - st); GF2X b; b.xrep.SetLength(len);
            for (long i = 0; i < len; i++) b.xrep[i] = Z.xrep[st + i];
            b.normalize(); if (IsZero(b)) continue;
            GF2E c; conv(c, b);
            if (i1 < Lq) cols[i2][i1] += c; else cols[i2][i1 - Lq] += c * Apow[1];
        }
    });
    L2E r(Q2, LE(Lq));
    par_for(Q2, [&](long c) { // column c collects cols[c] and A2 * cols[c + Q2]
        r[c] = cols[c];
        if (c + Q2 < nb2) addTo(r[c], mulA2(cols[c + Q2]));
    });
    return r;
}
L2E Sqr2(const L2E& x) {
    // x^2 = sum_j x_j^2 Z^(2j): column j lands on 2j, or on 2j - q2 times A2. q2 is odd, so each
    // target column receives exactly one source column.
    L2E r(Q2, LE(Lq));
    par_for(Q2, [&](long j2) {
        LE sq = Lsqr(x[j2]); long e = 2 * j2;
        if (e < Q2) r[e] = sq; else r[e - Q2] = mulA2(sq);
    });
    return r;
}
L2E mulBeta2(const GF2E& C, const L2E& x) { // (Z + C) x: a column shift and scalar products, no full product
    L2E r(Q2, LE(Lq));
    par_for(Q2, [&](long j) {
        LE c = (j == 0) ? mulA2(x[Q2 - 1]) : x[j - 1]; // Z x moves column j-1 to j; Z^q2 = A2
        for (long i = 0; i < Lq; i++) c[i] += C * x[j][i];
        r[j] = c;
    });
    return r;
}
bool Is1_2(const L2E& x) {
    if (!IsOne(x[0][0])) return false;
    for (long j = 0; j < Q2; j++) for (long i = 0; i < Lq; i++) if (!(j == 0 && i == 0) && !IsZero(x[j][i])) return false;
    return true;
}
bool Eq2(const L2E& x, const L2E& y) {
    for (long j = 0; j < Q2; j++) for (long i = 0; i < Lq; i++) if (x[j][i] != y[j][i]) return false;
    return true;
}
struct FrobPow2 { long i; GF2E c1; long r1; LE C2; long r2; }; // Y -> c1 Y^r1, Z -> C2 Z^r2
L2E applyFrob2(const FrobPow2& Fp, const L2E& x) {
    long ek = fexp(Fp.i);
    vector<GF2E> k1(Lq); vector<long> t1(Lq); GF2E cj; set(cj);
    for (long j = 0; j < Lq; j++) { long e = (long)((__int128)Fp.r1 * j); k1[j] = cj * Apow[e / Lq]; t1[j] = e % Lq; cj *= Fp.c1; }
    vector<LE> P2(Q2); LE cur(Lq); set(cur[0]); long carry = 0;
    for (long j = 0; j < Q2; j++) {
        long e = (long)((__int128)Fp.r2 * j), c = e / Q2;
        while (carry < c) { cur = mulA2(cur); carry++; }
        P2[j] = cur; cur = Lmul(cur, Fp.C2);
    }
    L2E r(Q2, LE(Lq));
    // j2 -> (r2*j2) mod q2 is a bijection, so the columns land in distinct places and are
    // independent; NIM_LIFT_THREADS of them run at a time (the Frobenius table is read-only here).
    long nth = lift_threads(); if (nth > Q2) nth = Q2;
    if (ek) frob_table(((ek % kdeg) + kdeg) % kdeg);
    if (nth <= 1) {
        for (long j2 = 0; j2 < Q2; j2++) {
            LE col(Lq); bool z = true;
            for (long j1 = 0; j1 < Lq; j1++) { if (IsZero(x[j2][j1])) continue; col[t1[j1]] += frobK(x[j2][j1], ek) * k1[j1]; z = false; }
            if (z) continue;
            long e = (long)((__int128)Fp.r2 * j2);
            addTo(r[e % Q2], Lmul(col, P2[j2]));
        }
        return r;
    }
    GF2EContext ctx; ctx.save();
    vector<std::thread> th;
    for (long t = 0; t < nth; t++) th.push_back(std::thread([&, t] {
        ctx.restore();
        for (long j2 = t; j2 < Q2; j2 += nth) {
            LE col(Lq); bool z = true;
            for (long j1 = 0; j1 < Lq; j1++) { if (IsZero(x[j2][j1])) continue; col[t1[j1]] += frobK_ro(x[j2][j1], ek) * k1[j1]; z = false; }
            if (z) continue;
            long e = (long)((__int128)Fp.r2 * j2);
            r[e % Q2] = Lmul(col, P2[j2]);
        }
    }));
    for (auto& t2 : th) t2.join();
    return r;
}
FrobPow2 compose2(const FrobPow2& A, const FrobPow2& B) {
    FrobPow2 R; R.i = A.i + B.i;
    GF2E t = frobK(B.c1, fexp(A.i)) * power(A.c1, B.r1);
    long e1 = (long)(((__int128)A.r1 * B.r1) / Lq); R.r1 = (long)(((__int128)A.r1 * B.r1) % Lq);
    R.c1 = t * power(Apow[1], e1);
    FrobPow FA; FA.i = A.i; FA.c = A.c1; FA.r = A.r1;
    LE u = Lmul(applyFrob(FA, B.C2), Lpow(A.C2, ZZ(B.r2)));
    long e2 = (long)(((__int128)A.r2 * B.r2) / Q2); R.r2 = (long)(((__int128)A.r2 * B.r2) % Q2);
    R.C2 = Lmul(u, A2pow[e2]);
    return R;
}
// ---------- checkpoints of the two-level lift ----------
// A large lift runs for hours, so the norm loop and the final exponentiation save their state
// every NIM_LIFT_CHECKPOINT_MIN minutes (default 30; 0 = never) to ckpt_path, which test() sets
// from providers::checkpoint_dir. The header names the trial (p, candidate, field sizes) and
// fingerprints the constants that define it, so a checkpoint from any other trial is ignored.
// K is rebuilt identically on every run (fixed modulus and seed), so the saved coefficients mean
// the same thing when they are read back.
string ckpt_path; uint64_t ckpt_p = 0, ckpt_m = 0;
const uint32_t CKPT_MAGIC = 0x4c4b4331; // "LKC1"
struct LiftState {
    uint64_t fp = 0;      // fingerprint of the trial
    uint32_t stage = 0;   // 1: norm loop, next step index `pos`; 2: final test, next exponent bit `pos`
    int64_t pos = 0;
    L2E P, R;             // norm so far (stage 1) or the norm itself (stage 2); R: partial power (stage 2)
    int64_t fi = 0, fr1 = 0, fr2 = 0; GF2E fc1; LE fC2; // FP of the norm loop (stage 1)
};
uint64_t fnv(uint64_t h, const string& s) { for (unsigned char c : s) { h ^= c; h *= 1099511628211ULL; } return h; }
uint64_t trial_fingerprint(long q1, long q2, long f, const GF2E& A1, const GF2E& a, const GF2E& C) {
    uint64_t h = 1469598103934665603ULL;
    h = fnv(h, std::to_string(ckpt_p) + "/" + std::to_string(ckpt_m) + "/" + std::to_string(kdeg) + "/"
        + std::to_string(q1) + "/" + std::to_string(q2) + "/" + std::to_string(f) + "/");
    return fnv(fnv(fnv(h, key(A1)), key(a)), key(C));
}
long ckpt_bytes() { return (kdeg + 7) / 8; }
void put_e(std::ofstream& o, const GF2E& x) { string b(ckpt_bytes(), '\0'); BytesFromGF2X((unsigned char*)&b[0], rep(x), ckpt_bytes()); o.write(&b[0], b.size()); }
bool get_e(std::ifstream& in, GF2E& x) {
    string b(ckpt_bytes(), '\0'); if (!in.read(&b[0], b.size())) return false;
    GF2X g; GF2XFromBytes(g, (const unsigned char*)&b[0], ckpt_bytes()); conv(x, g); return true;
}
template <typename T> void put_pod(std::ofstream& o, const T& v) { o.write((const char*)&v, sizeof v); }
template <typename T> bool get_pod(std::ifstream& in, T& v) { return (bool)in.read((char*)&v, sizeof v); }
void put_L2(std::ofstream& o, const L2E& x) { for (const LE& c : x) for (const GF2E& e : c) put_e(o, e); }
bool get_L2(std::ifstream& in, L2E& x) { x.assign(Q2, LE(Lq)); for (LE& c : x) for (GF2E& e : c) if (!get_e(in, e)) return false; return true; }
double ckpt_interval() { static const double m = (double)env_u64("NIM_LIFT_CHECKPOINT_MIN", 30); return m * 60; }
std::time_t ckpt_last = 0;
bool ckpt_due() { return !ckpt_path.empty() && ckpt_interval() > 0 && std::difftime(std::time(nullptr), ckpt_last) >= ckpt_interval(); }
void ckpt_save(const LiftState& s) {
    ckpt_last = std::time(nullptr);
    const string tmp = ckpt_path + ".tmp";
    {
        std::ofstream o(tmp, std::ios::binary | std::ios::trunc);
        if (!o) return;
        put_pod(o, CKPT_MAGIC); put_pod(o, s.fp); put_pod(o, s.stage); put_pod(o, s.pos);
        put_L2(o, s.P);
        if (s.stage == 1) { put_pod(o, s.fi); put_pod(o, s.fr1); put_pod(o, s.fr2); put_e(o, s.fc1); for (const GF2E& e : s.fC2) put_e(o, e); }
        else put_L2(o, s.R);
        if (!o) return;
    }
    std::rename(tmp.c_str(), ckpt_path.c_str());
    progress("checkpoint saved (" + string(s.stage == 1 ? "norm" : "final test") + ", position " + std::to_string(s.pos) + ")");
}
bool ckpt_load(uint64_t fp, LiftState& s) {
    if (ckpt_path.empty()) return false;
    std::ifstream in(ckpt_path, std::ios::binary);
    uint32_t magic = 0;
    if (!in || !get_pod(in, magic) || magic != CKPT_MAGIC || !get_pod(in, s.fp) || s.fp != fp) return false;
    if (!get_pod(in, s.stage) || !get_pod(in, s.pos) || !get_L2(in, s.P)) return false;
    if (s.stage == 1) {
        s.fC2.assign(Lq, GF2E());
        if (!get_pod(in, s.fi) || !get_pod(in, s.fr1) || !get_pod(in, s.fr2) || !get_e(in, s.fc1)) return false;
        for (GF2E& e : s.fC2) if (!get_e(in, e)) return false;
        return true;
    }
    return s.stage == 2 && get_L2(in, s.R);
}
void ckpt_remove() { if (!ckpt_path.empty()) std::remove(ckpt_path.c_str()); }

// x^e. With a fingerprint, resumes from (*r, start) and saves its state as it goes (see above).
L2E Pow2(const L2E& x, const ZZ& e, uint64_t fp = 0, const L2E* r0 = nullptr, long start = -1) {
    const long w = window_bits(NumBits(e)), T = 1L << w;
    vector<L2E> tab(T); L2E x2 = Sqr2(x); tab[1] = x;
    for (long i = 3; i < T; i += 2) tab[i] = Mul2(tab[i - 2], x2);
    L2E r(Q2, LE(Lq)); set(r[0][0]); long i = NumBits(e) - 1;
    if (r0) { r = *r0; i = start; }
    const long nb = NumBits(e); long next_report = nb - 32;
    while (next_report >= i && next_report >= 0) next_report -= 32;
    while (i >= 0) {
        if (fp && ckpt_due()) { LiftState st; st.fp = fp; st.stage = 2; st.pos = i; st.P = x; st.R = r; ckpt_save(st); }
        if (i <= next_report) { progress("final test: " + std::to_string(nb - 1 - i) + "/" + std::to_string(nb) + " exponent bits"); next_report -= 32; }
        if (!bit(e, i)) { r = Sqr2(r); i--; continue; }
        long j = std::max(0L, i - (w - 1)); while (!bit(e, j)) j++;
        long v = 0; for (long t = i; t >= j; t--) { r = Sqr2(r); v = 2 * v + bit(e, t); }
        r = Mul2(r, tab[v]); i = j - 1;
    }
    return r;
}
bool lift2_is_pth_power(long q1, long q2, const GF2E& A1, const GF2E& a, const GF2E& C, long f, long p) {
    Lq = q1; Q2 = q2; fL = f; SW = (2 * kdeg + NTL_BITS_PER_LONG - 1) / NTL_BITS_PER_LONG + 1;
    Apow.assign(q1 + 1, GF2E()); set(Apow[0]); for (long i = 1; i <= q1; i++) Apow[i] = Apow[i - 1] * A1;
    LE A2(q1); A2[0] = a; set(A2[1]); A2const = a; // A2 = Y + a
    A2pow.assign(q2 + 1, LE(q1)); set(A2pow[0][0]);
    for (long i = 1; i <= q2; i++) A2pow[i] = mulA2(A2pow[i - 1]);
    ZZ two_f = power2_ZZ(f);
    FrobPow2 F1; F1.i = 1;
    F1.r1 = conv<long>(two_f % q1); F1.c1 = power(A1, (two_f - F1.r1) / q1);
    F1.r2 = conv<long>(two_f % q2); F1.C2 = Lpow(A2, (two_f - F1.r2) / q2);
    L2E beta(q2, LE(q1)); beta[0][0] = C; set(beta[1][0]); // beta = Z + C
    long mm = (long)(((__int128)kdeg * q1 * q2) / f);
    L2E P = beta; FrobPow2 FP = F1; ZZ M(mm);
    const long steps = NumBits(M) - 1;
    const uint64_t fp = trial_fingerprint(q1, q2, f, A1, a, C);
    LiftState st; long b0 = NumBits(M) - 2;
    const bool resumed = ckpt_load(fp, st);
    ckpt_last = std::time(nullptr);
    if (resumed && st.stage == 1) {
        P = st.P; FP.i = st.fi; FP.r1 = st.fr1; FP.r2 = st.fr2; FP.c1 = st.fc1; FP.C2 = st.fC2; b0 = st.pos;
        progress("resuming the norm from a checkpoint at step " + std::to_string(steps - 1 - b0) + "/" + std::to_string(steps));
    }
    if (!(resumed && st.stage == 2)) {
        progress("norm: " + std::to_string(steps) + " doubling steps (degree " + std::to_string(mm) + " over GF(2^" + std::to_string(f) + "))");
        for (long b = b0; b >= 0; b--) {
            P = Mul2(P, applyFrob2(FP, P)); FP = compose2(FP, FP);
            if (bit(M, b)) { P = mulBeta2(C, applyFrob2(F1, P)); FP = compose2(F1, FP); }
            progress("norm: step " + std::to_string(steps - b) + "/" + std::to_string(steps) + " done");
            if (b > 0 && ckpt_due()) {
                LiftState s1; s1.fp = fp; s1.stage = 1; s1.pos = b - 1; s1.P = P;
                s1.fi = FP.i; s1.fr1 = FP.r1; s1.fr2 = FP.r2; s1.fc1 = FP.c1; s1.fC2 = FP.C2; ckpt_save(s1);
            }
        }
        if (!Eq2(applyFrob2(F1, P), P)) throw std::runtime_error("norm is not in GF(2^f)");
        progress("norm is in GF(2^" + std::to_string(f) + "); final test (power (2^f - 1)/p)");
    } else {
        P = st.P;
        progress("resuming the final test from a checkpoint");
    }
    const bool one = Is1_2((resumed && st.stage == 2) ? Pow2(P, (two_f - 1) / p, fp, &st.R, st.pos)
                                                      : Pow2(P, (two_f - 1) / p, fp));
    progress(std::string("final test done: ") + (one ? "p-th power" : "not a p-th power"));
    ckpt_remove();
    return one;
}
bool lift_is_pth_power(long q, const GF2E& A, const GF2E& C, long f, long p) {
    Lq = q; fL = f; SW = (2 * kdeg + NTL_BITS_PER_LONG - 1) / NTL_BITS_PER_LONG + 1;
    Apow.assign(q + 1, GF2E()); set(Apow[0]); for (long i = 1; i <= q; i++) Apow[i] = Apow[i - 1] * A;
    ZZ two_f = power2_ZZ(f); FrobPow F1; F1.i = 1; F1.r = conv<long>(two_f % q); F1.c = power(A, (two_f - F1.r) / q);
    LE beta(q); beta[0] = C; set(beta[1]);
    long mm = (kdeg * q) / f; // [L : GF(2^f)]
    LE P = beta; FrobPow FP = F1; ZZ M(mm);
    const long steps = NumBits(M) - 1;
    progress("norm: " + std::to_string(steps) + " doubling steps (degree " + std::to_string(mm) + " over GF(2^" + std::to_string(f) + "))");
    for (long b = NumBits(M) - 2; b >= 0; b--) {
        P = Lmul(P, applyFrob(FP, P)); FP = compose(FP, FP);
        if (bit(M, b)) { P = mulBeta(C, applyFrob(F1, P)); FP = compose(F1, FP); }
        progress("norm: step " + std::to_string(steps - b) + "/" + std::to_string(steps) + " done");
    }
    if (!Leq(applyFrob(F1, P), P)) throw std::runtime_error("norm is not in GF(2^f)");
    progress("norm is in GF(2^" + std::to_string(f) + "); final test (power (2^f - 1)/p)");
    const bool one = Lisone(Lpow(P, (two_f - 1) / p, true));
    progress(std::string("final test done: ") + (one ? "p-th power" : "not a p-th power"));
    return one;
}

} // namespace

bool enabled() {
    static const bool on = (std::getenv("NIM_NO_LIFT") == nullptr);
    return on;
}

bool only() {
    static const bool on = (std::getenv("NIM_LIFT_ONLY") != nullptr);
    return on;
}

int test(uint16_t p, uint8_t m, const providers& pr, string* info) {
    try {
        planner pl(pr);
        const uint16_t f = ord2(p);
        const vector<uint16_t> Qp = pl.Q(p);
        uint64_t qs = 0; for (auto q : Qp) if ((q & 1) && q > qs) qs = q;
        if (qs == 0) { if (info) *info = "Kummer lift not used: no odd prime power in the Q-set"; return -1; }
        const uint64_t l = prime_power(qs).first;
        const finbits tail = head_plus(Qp, m);
        uint64_t k = lcm64(pl.dalpha(l), degsmall(tail));
        for (auto q : Qp) if (q != qs) k = lcm64(k, pl.Dq(q));
        const uint64_t maxk = env_u64("NIM_LIFT_MAX_K", 60000), maxd = env_u64("NIM_LIFT_MAX_D", 100000000);
        // One level needs K of degree k. When that is still too large, the kappa_{q1} just below
        // kappa_{qs} becomes a second Kummer variable: alpha_l = kappa_{q1} + a with a in K, so
        // K shrinks to k/q1 and the candidate lives in K[Y][Z] with Y^q1 = alpha_{l1}, Z^qs = Y + a.
        const uint64_t twok = env_u64("NIM_LIFT_TWO_K", 2000);
        bool two = false;
        uint64_t q1 = 0, l1 = 0, kbase = k;
        if (k >= BIG || k % l == 0) { if (info) *info = "Kummer lift not used: " + std::to_string(l) + " divides the base degree"; return -1; }
        if (k > twok) { // a second level also divides the Frobenius work by q1, so prefer it
            const vector<uint16_t> Ql = pl.Q((uint16_t)l);
            for (auto q : Ql) if ((q & 1) && q > q1) q1 = q;
            if (q1 != 0) {
                l1 = prime_power(q1).first;
                uint64_t k2 = lcm64(degsmall(tail), degsmall(head_plus(Ql, pl.E((uint16_t)l))));
                for (auto q : Qp) if (q != qs) k2 = lcm64(k2, pl.Dq(q));
                for (auto q : Ql) if (q != q1) k2 = lcm64(k2, pl.Dq(q));
                k2 = lcm64(k2, pl.dalpha(l1));
                if (k2 < BIG && k2 % l1 != 0 && (k2 * q1) % l != 0 && k2 < k && k2 <= maxk) {
                    two = true; kbase = k2;
                    pl.Q((uint16_t)l1); pl.E((uint16_t)l1);
                }
            }
        }
        if (kbase > maxk) { if (info) *info = "Kummer lift not used: base degree " + std::to_string(kbase) + " > NIM_LIFT_MAX_K"; return -1; }
        if (qs * k > maxd) { if (info) *info = "Kummer lift not used: degree " + std::to_string(qs * k) + " > NIM_LIFT_MAX_D"; return -1; }
        // values needed to build K: Q-sets and excesses of every odd prime dividing kbase, and of l
        const auto kf = factor(kbase);
        for (auto& pe : kf) if (pe.first != 2) { pl.Q((uint16_t)pe.first); pl.E((uint16_t)pe.first); }
        pl.Q((uint16_t)l); pl.E((uint16_t)l);

        std::lock_guard<std::mutex> lock(lift_mutex);
        ckpt_p = p; ckpt_m = m;
        ckpt_path = pr.checkpoint_dir.empty() ? string()
            : pr.checkpoint_dir + "/lift_checkpoint_" + std::to_string(p) + "_" + std::to_string((unsigned)m) + ".bin";
        progress_start(two ? qs * q1 * kbase : qs * kbase);
        progress("p = " + std::to_string(p) + ", candidate " + std::to_string((unsigned)m) + ": "
            + (two ? "two levels, q = " + std::to_string(qs) + "*" + std::to_string(q1) : "one level, q = " + std::to_string(qs))
            + ", k = " + std::to_string(kbase) + ", d = " + std::to_string(two ? qs * q1 * kbase : qs * kbase) + "; building K");
        GF2EPush push;
        kdeg = (long)kbase; Nk = power2_ZZ(kdeg) - 1;
        FT_e = -1; FT_tab.clear();
        { GF2X P; BuildSparseIrred(P, kdeg); GF2E::init(P); }
        SetSeed(ZZ(12345));
        F.clear();
        for (unsigned j = 0; j < val(kbase, 2); j++) { GF2E c; set(c); for (unsigned i = 0; i < j; i++) c *= F[i]; F.push_back(as_root(c, 2L << j)); }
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
        progress("K built");
        GF2E C = nimconst(tail);
        for (auto q : Qp) if ((q & 1) && q != qs) C += K.at(q);
        bool pow;
        if (two) {
            const vector<uint16_t>& Ql = pl.Q((uint16_t)l);
            GF2E a = nimconst(head_plus(Ql, pl.E((uint16_t)l)));
            for (auto q : Ql) if ((q & 1) && q != q1) a += K.at(q);
            pow = lift2_is_pth_power((long)q1, (long)qs, alpha(l1), a, C, f, p);
            if (info) *info = "Kummer lift (two levels): q = " + std::to_string(qs) + "*" + std::to_string(q1)
                + ", k = " + std::to_string(kbase) + ", d = " + std::to_string(qs * q1 * kbase);
        } else {
            pow = lift_is_pth_power((long)qs, alpha(l), C, f, p);
            if (info) *info = "Kummer lift: q = " + std::to_string(qs) + ", k = " + std::to_string(kbase) + ", d = " + std::to_string(qs * kbase);
        }
        return pow ? 0 : 1;
    } catch (const std::exception& e) {
        if (info) *info = string("Kummer lift not used: ") + e.what();
        return -1;
    }
}

} // namespace kummer_lift
