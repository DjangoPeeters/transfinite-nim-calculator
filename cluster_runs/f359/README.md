# f = 359: the last order below 400 that this machine cannot reach

The primes of order 359 are 719, 855857, 778165529 and a 17-digit prime.
Their Kummer lift has degree 1,258,230,380, against 67,303,060 for
p = 283, the largest one computed so far.

## Why it is so large

The chain of orders above 359 is long: ord(2 mod 359) = 179,
ord(2 mod 179) = 178 = 2*89, ord(2 mod 89) = 11, ord(2 mod 11) = 10.
The two Kummer levels peel off 359 and 179, but the base field still has
degree K = 19580 = 4*5*11*89.  For p = 283 the same chain is 47, 23, 11
and the base is K = 5060, so the field there is 19 times smaller.

| f   | d (lift degree) | K     | q1  | q2  | packed operand |
|-----|-----------------|-------|-----|-----|----------------|
| 283 |      67,303,060 |  5060 |  47 | 283 |          34 MB |
| 347 |     216,831,972 |  3612 | 173 | 347 |         109 MB |
| 383 |     250,183,260 |  3420 | 191 | 383 |         126 MB |
| 359 |   1,258,230,380 | 19580 | 179 | 359 |         629 MB |

## What it should cost on one node

**Update (2026-12-23):** the timings below were measured with Debian's gf2x, which does not use
the carry-less multiply instruction. With a gf2x that does (the cluster's NTL module does: its
`libntl.so` contains pclmul code), the 4.19M-word product takes 3.5 s instead of 119 s on one
core, so the products below should run about 30 times faster than estimated. Since the same
date, `NIM_LIFT_THREADS` also spreads the squarings and the unpacking of each product over the
cores, and the Frobenius table works on 8-bit chunks. The estimate below is kept as it was.

The dominant operation is a single Kronecker-packed GF2X product of two
629 MB operands.  Measured here, gf2x scales as n^1.5 and 4.19M words
(the p = 283 size) takes 95 s on one core, so the p = 359 product is
about 2.1 h on one core.  Parallel Karatsuba at depth 3 splits it into
27 independent leaves of an eighth of the size, which is about 6 min of
wall time on 32 cores.  The norm needs a doubling chain of
log2(d/f) = 22 steps, about 33 of these products in all.  The final test,
raising the norm to (2^359 - 1)/719 (350 bits) in the tower, adds about
77 more products and 350 squarings.  So expect about 110 products, roughly
12 to 15 hours, inside the 3-day limit.  If candidate 1 turns out to be a
p-th power, candidate 2 costs the same again.

Memory: one element of the tower is 157 MB and the packed product
1.26 GB, but parallel Karatsuba keeps its slices and partial products
alive at every level.  Measured on 32-61 MB operands, the peak of one
product is about 57 times the operand size at depth 3 (37 times at
depth 2, 16 times at depth 0), so about 35 GB here, plus about 2 GB of
live tower elements.  64 GB is the right request; NIM_LIFT_MUL_DEPTH=2
would save about 12 GB at some cost in speed.

## Running it

`nim_f359.pbs` asks for one node, 32 cores, 64 GB and 72 h.  The knobs:

| variable             | here | what it does                                   |
|----------------------|------|------------------------------------------------|
| NIM_LIFT_THREADS     |   32 | threads for Frobenius columns, squarings and unpacking |
| NIM_LIFT_MUL_DEPTH   |    3 | Karatsuba depth of the big product (0 = off)   |
| NIM_LIFT_TWO_K       | 2000 | use two levels when the base would exceed this |
| NIM_LIFT_MAX_K       |25000 | refuse a base field larger than this           |
| NIM_LIFT_MAX_D       |  2e9 | refuse a lift of larger degree                 |

Submit it with `qsub nim_f359.pbs` from inside `cluster_runs/f359`: the script
moves two folders up to the repository root and copies `logs/*.txt` into
`logs_f359/`.

Progress goes to stdout (the job's `.o` file) as `[kummer_lift +H:MM:SS]`
lines: one per norm step and one per 32 bits of the final exponent.

Build with `make -j` after `module load GCC/13.2.0 Boost/1.83.0-GCC-13.2.0`;
NTL must be built with NTL_THREADS and NTL_GF2X_LIB, as it is here.
