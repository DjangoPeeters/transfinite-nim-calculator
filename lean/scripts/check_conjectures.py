#!/usr/bin/env python3
"""Phase 1: test candidate shortcut statements against every recorded prime.

Reads the C++ calculator's record files (default: ../logs relative to the repo root) and checks:

  1. Excess starting guess (important_funcs.cpp `excess()`): 4 when f(p) = 2*3^k (k >= 1),
     1 when the Q-set is a single odd prime power, 0 otherwise. How often is it already final?

  2. Degree closed form ("lcm model"). Writing deg(x) for [F_2(x) : F_2]:
       deg(kappa_q)   = q * deg(alpha_p)            for q = p^n   (alpha_2 := 1, so deg kappa_{2^n} = 2^n)
       deg(alpha_p)   = lcm(deg(finite part), deg(kappa_q) for odd q in Q(p))
       deg(kappa(g))  = lcm(deg(kappa_q) for q in kappa_set(g))
     where the finite part is 2^(q0/2) + excess (q0 = the 2-power in Q(p), if any), a finite nimber
     whose degree is the least 2^j with x < 2^(2^j).
     The whole model is now PROVED in Lean: deg(kappa_q) is `Lenstra.deg_kappa_two_pow` /
     `deg_kappa_odd`, and the lcm steps hold even with tied valuations because these sums are
     Kummer-step sums (`KummerSum.deg_add_kummer`, `TermAlgebra.towerSteps_kappaSet`,
     `towerSteps_alpha`). The script still reports where the older "unique max valuation"
     condition (`Degree.factorization_deg_sum_of_unique_max`) fails, i.e. which records need the
     tie theorem.

Sections 4 and 5 check hypotheses that Lean has since proved (`ExcessSearch.guess_le`,
`not_dvd_trialT`, `dvd_two_pow_trialT_sub_one`); they are kept as regression checks of the
records.

  3. Q-set reconstruction: recomputing kappa_set(f(p)) using the lcm-model degree in place of the
     brute-force `degree()` — does it reproduce every recorded Q-set?

Usage: python3 check_conjectures.py [LOGS_DIR]
"""
import math
import re
import sys
from pathlib import Path


def read_pairs(path):
    """{a,b}, lines -> dict a -> b."""
    out = {}
    for line in Path(path).read_text().splitlines():
        m = re.fullmatch(r"\{(\d+),(\d+)\},?", line.strip())
        if m:
            out[int(m[1])] = int(m[2])
    return out


def read_qsets(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        m = re.fullmatch(r"\{(\d+),\{([\d,]*)\}\},?", line.strip())
        if m:
            out[int(m[1])] = [int(x) for x in m[2].split(",") if x]
    return out


def factor(n):
    fs, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            fs[d] = fs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fs[n] = fs.get(n, 0) + 1
    return fs


def ord2(p):
    """C++ nt_funcs::f — multiplicative order of 2 mod p."""
    h, v = 1, 2 % p
    while v != 1:
        h, v = h + 1, (2 * v) % p
    return h


def min_prime(n):
    return min(factor(n))


def max_pow_min_prime_div(n):
    p = min_prime(n)
    q = p
    while n % (q * p) == 0:
        q *= p
    return q


def is_3_pow(n):
    while n > 1 and n % 3 == 0:
        n //= 3
    return n == 1


def nim_finite_degree(x):
    if x < 2:
        return 1
    j = 0
    while x >= 1 << (1 << j):
        j += 1
    return 1 << j


def vals(n):
    return factor(n) if n > 1 else {}


class Lcm:
    """Running lcm that records whether every step met the unique-max-valuation condition."""

    def __init__(self):
        self.value, self.provable = 1, True

    def add(self, d):
        a, b = vals(self.value), vals(d)
        for l in set(a) | set(b):
            if a.get(l, 0) == b.get(l, 0) and a.get(l, 0) > 0:
                self.provable = False
        self.value = math.lcm(self.value, d)


class Model:
    def __init__(self, qsets, excess, use_recorded_qsets):
        self.qsets, self.excess, self.use_rec = qsets, excess, use_recorded_qsets
        self.memo_alpha, self.memo_kset = {}, {}
        self.unprovable = set()  # tags of lcm steps that lacked the uniqueness condition

    def qset(self, p):
        if p == 2:
            return []
        if self.use_rec:
            return self.qsets[p]
        return self.kappa_set(ord2(p))

    def deg_alpha(self, p):
        if p == 2:
            return 1
        if p not in self.memo_alpha:
            Q = self.qset(p)
            fin = self.excess[p]
            if Q and Q[0] % 2 == 0:
                fin += 1 << (Q[0] // 2)
            acc = Lcm()
            acc.add(nim_finite_degree(fin))
            for q in Q:
                if q % 2:
                    acc.add(self.deg_kappa_q(q))
            if not acc.provable:
                self.unprovable.add(("alpha", p))
            self.memo_alpha[p] = acc.value
        return self.memo_alpha[p]

    def deg_kappa_q(self, q):
        return q * self.deg_alpha(min_prime(q))

    def deg_kappa(self, g):
        acc = Lcm()
        for q in self.kappa_set(g):
            acc.add(self.deg_kappa_q(q))
        if not acc.provable:
            self.unprovable.add(("kappa", g))
        return acc.value

    def kappa_set(self, h):
        if h == 1:
            return [1]  # C++: max_pow_min_prime_div(1) = {2,1}, so kappa_set(1) = {1}; only reached for h = 1
        if h not in self.memo_kset:
            q = max_pow_min_prime_div(h)
            if q == h:
                self.memo_kset[h] = [h]
            else:
                g = h // q
                S = self.kappa_set(g)
                self.memo_kset[h] = S if self.deg_kappa(g) % q == 0 else [q] + S
        return self.memo_kset[h]


def main():
    repo = Path(__file__).resolve().parents[2]
    logs = Path(sys.argv[1]) if len(sys.argv) > 1 else repo / "logs"
    excess = read_pairs(logs / "excess_records.txt")
    qsets = read_qsets(logs / "q_set_records.txt")
    degs = read_pairs(logs / "degree_kappa_records.txt")
    primes = sorted(p for p in excess if p != 2 and p in qsets)

    print(f"records: {len(excess)} excess, {len(qsets)} q_set, {len(degs)} degree_kappa; "
          f"{len(primes)} primes with both excess and Q-set\n")

    # --- 1. excess starting guess --------------------------------------------------------------
    print("== 1. excess starting guess (important_funcs.cpp excess())")
    rules = {"f=2*3^k -> 4": [0, 0, []], "single odd q -> 1": [0, 0, []], "otherwise -> 0": [0, 0, []]}
    for p in primes:
        fp, Q = ord2(p), qsets[p]
        if fp != 2 and fp % 2 == 0 and is_3_pow(fp // 2):
            key, guess = "f=2*3^k -> 4", 4
        elif len(Q) == 1 and Q[0] % 2:
            key, guess = "single odd q -> 1", 1
        else:
            key, guess = "otherwise -> 0", 0
        r = rules[key]
        r[0] += 1
        if excess[p] == guess:
            r[1] += 1
        else:
            r[2].append((p, guess, excess[p]))
    for key, (n, ok, bad) in rules.items():
        print(f"  {key:20s}: {ok}/{n} final on first try" + (f"; misses (p, guess, actual): {bad[:15]}" if bad else ""))
    # When is excess actually nonzero / what are the f(p) for excess 4?
    e4 = [(p, ord2(p), qsets[p]) for p in primes if excess[p] == 4]
    print(f"  excess = 4 occurs at (p, f(p), Q): {e4}")
    # Refined candidate for the 'otherwise' bucket: excess 1 iff Q has no 2-power?
    cand = [(p, qsets[p], excess[p]) for p in primes
            if not (ord2(p) != 2 and ord2(p) % 2 == 0 and is_3_pow(ord2(p) // 2))
            and (excess[p] == 1) != (not qsets[p] or qsets[p][0] % 2 == 1)]
    print(f"  candidate 'excess = 1 iff Q(p) has no 2-power (outside f=2*3^k)': {len(cand)} counterexamples"
          + (f", first: {cand[:10]}" if cand else ""))
    print()

    # --- 2. degree closed form ------------------------------------------------------------------
    print("== 2. lcm model for degree(kappa(g)) vs degree_kappa_records.txt (using recorded Q-sets/excess)")
    m = Model(qsets, excess, use_recorded_qsets=True)
    agree, disagree, skipped, provable = 0, [], [], 0
    for g, d in sorted(degs.items()):
        try:
            pred = m.deg_kappa(g)
        except KeyError as e:  # needs a prime whose records aren't there
            skipped.append((g, int(str(e))))
            continue
        if pred == d:
            agree += 1
        else:
            disagree.append((g, d, pred))
    total = agree + len(disagree)
    print(f"  agree {agree}/{total}; skipped {len(skipped)} (missing records for a needed prime)")
    if disagree:
        print(f"  disagreements (g, recorded, predicted): {disagree[:20]}")
    print(f"  lcm steps with a tied valuation (need KummerSum, proved): {sorted(m.unprovable)[:20]}"
          f" ({len(m.unprovable)} total)")
    print()

    # --- 3. Q-set reconstruction ----------------------------------------------------------------
    print("== 3. Q-set recomputed via lcm-model degrees (no brute-force degree()) vs q_set_records.txt")
    m2 = Model(qsets, excess, use_recorded_qsets=False)
    ok, bad, skip = 0, [], 0
    for p in sorted(qsets):
        if p == 2:
            continue
        try:
            got = m2.qset(p)
        except KeyError:
            skip += 1
            continue
        if got == qsets[p]:
            ok += 1
        else:
            bad.append((p, qsets[p], got))
    print(f"  agree {ok}/{ok + len(bad)}; skipped {skip}")
    if bad:
        print(f"  mismatches (p, recorded, predicted): {bad[:20]}")
    print(f"  lcm steps with a tied valuation (need KummerSum, proved): {len(m2.unprovable)}")
    print()

    # --- 4. hypotheses of Lean `Excess.kappa_isPthPower` --------------------------------------
    print("== 4. hypotheses of Excess.kappa_isPthPower (S = kappa_q is a p-th power, so guess 1 is sound;"
          " proved in general: Lenstra.rule_4_3, ExcessSearch.guess_le)")
    print("     needs l | f(p) and l not dividing d = deg(alpha_l), where q = l^n is the single odd element of Q(p)")
    cases, fails, all_small = 0, [], True
    for p in primes:
        Q = qsets[p]
        f = ord2(p)
        if f != 2 and f % 2 == 0 and is_3_pow(f // 2):
            if not (len(Q) == 1 and Q[0] % 2):
                continue  # guess 4 with a different Q-set shape: m = 0 not covered by this lemma
        elif not (len(Q) == 1 and Q[0] % 2):
            continue
        cases += 1
        l = min_prime(Q[0])
        d = m.deg_alpha(l)
        if f % l or d % l == 0:
            fails.append((p, Q, l, d))
        # stronger structural claim: every prime factor of deg(alpha_l) is < l
        if any(r >= l for r in vals(d)):
            all_small = False
    print(f"  hypotheses hold in {cases - len(fails)}/{cases} cases" + (f"; failures: {fails[:10]}" if fails else ""))
    print(f"  every prime factor of deg(alpha_l) is < l in all these cases: {all_small}")
    print()

    # --- 5. field size T = term_count used by excess() ----------------------------------------
    # Rebuilds excess()'s component list (primitive_components of each q in Q(p), plus
    # finite_components) and T = product of the component primes (term_count_calc). The facts
    # below are what the C++ relies on beyond FieldSize.lean; all are now proved in Lean
    # (ExcessSearch.not_dvd_trialT, dvd_two_pow_trialT_sub_one, deg_cand_dvd).
    print("== 5. field size T = term_count in excess() (facts behind FieldSize.lean, proved in ExcessSearch)")

    def fin_comps(p):
        Q = qsets[p]
        F = excess[p] + ((1 << (Q[0] // 2)) if Q and Q[0] % 2 == 0 else 0)
        if F <= 1:
            return set()
        k = F.bit_length() - 1  # msb(F)
        return {1 << (j + 1) for j in range(k.bit_length())}  # k' <= msb(msb(F))

    prim_memo = {}

    def prim(q):
        if q not in prim_memo:
            r, c, pn = min_prime(q), set(), 1
            while pn < q:
                pn *= r
                c.add(pn)
            if r != 2:
                for q1 in qsets[r]:
                    c |= prim(q1)
                c |= fin_comps(r)
            prim_memo[q] = c
        return prim_memo[q]

    n_f, n_small, n_eq, n_r, total = 0, 0, 0, 0, 0
    bad = []
    for p in primes:
        comps = set()
        for q in qsets[p]:
            comps |= prim(q)
        comps |= fin_comps(p)
        T = math.prod(min_prime(c) for c in comps)
        d = m.deg_alpha(p)
        f = ord2(p)
        total += 1
        ok_f = T % f == 0
        ok_small = all(r < p for r in vals(T))
        ok_eq = T == d
        ok_r = T % d == 0 and (T // d) % p != 0
        n_f += ok_f; n_small += ok_small; n_eq += ok_eq; n_r += ok_r
        if not (ok_f and ok_small and ok_r):
            bad.append((p, T, d, f))
    print(f"  f(p) | T (so p | 2^T - 1, the hard-error branch is unreachable): {n_f}/{total}")
    print(f"  every prime factor of T is < p:                                {n_small}/{total}")
    print(f"  d | T and p does not divide T/d (C++ test = Lenstra's (3.6)):   {n_r}/{total}")
    print(f"  T = deg(alpha_p) exactly (lcm model):                          {n_eq}/{total}")
    if bad:
        print(f"  failures (p, T, d, f): {bad[:10]}")
    print()

    # --- 6. coverage of the kappa_set degree() shortcut ----------------------------------------
    # Mirrors deg_val / combine_deg_vals in important_funcs.cpp: v_l0(deg) one prime at a time.
    # Default rule: exact when every term attaining the maximum is exact (Lean KummerSum,
    # combine2_sound). NIM_STRICT_TIES rule: additionally a unique maximum
    # (Lean factorization_deg_sum_of_unique_max).
    for strict in (False, True):
        coverage(m, qsets, excess, primes, strict)


def coverage(m, qsets, excess, primes, strict):
    print("== 6. kappa_set decisions settled without degree() (C++ shortcut; "
          + ("NIM_STRICT_TIES" if strict else "default tie rule") + ")")

    def fin_deg(p):
        Q = qsets[p]
        F = excess[p] + ((1 << (Q[0] // 2)) if Q and Q[0] % 2 == 0 else 0)
        return nim_finite_degree(F)

    def combine(parts):
        M = max(v for v, _ in parts)
        if M == 0:
            return 0, True
        top = [e for v, e in parts if v == M]
        return M, (len(top) == 1 or not strict) and all(top)

    memo = {}

    def val_alpha(p, l0):
        if p == 2:
            return 0, True
        if (p, l0) not in memo:
            parts = [(vals(fin_deg(p)).get(l0, 0), True)]
            parts += [val_kq(q, l0) for q in qsets[p] if q % 2]
            memo[(p, l0)] = combine(parts)
        return memo[(p, l0)]

    def val_kq(q, l0):
        v, e = val_alpha(min_prime(q), l0)
        return v + vals(q).get(l0, 0), e

    decided = {}

    def walk(h):
        q0 = max_pow_min_prime_div(h) if h > 1 else 1
        if q0 == h:
            return
        g = h // q0
        walk(g)
        l0 = min_prime(q0)
        V, exact = combine([val_kq(q, l0) for q in m.kappa_set(g)])
        decided.setdefault(g, set()).add(V < vals(q0).get(l0, 0) or exact)

    for p in primes:
        try:
            walk(ord2(p))
        except KeyError:
            pass
    total = sum(m.deg_kappa(g) ** 2 for g in decided)
    saved = sum(m.deg_kappa(g) ** 2 for g in decided if all(decided[g]))
    print(f"  distinct kappa(g) degrees needed: {len(decided)}; never need degree(): "
          f"{sum(all(s) for s in decided.values())}")
    print(f"  share of degree() cost skipped (weighting each g by deg^2): {100 * saved / total:.1f}%")


if __name__ == "__main__":
    main()
