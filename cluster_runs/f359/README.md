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

The dominant operation is a single Kronecker-packed GF2X product of two
629 MB operands.  Measured here, gf2x scales as n^1.5 and 4.19M words
(the p = 283 size) takes 95 s on one core, so the p = 359 product is
about 2.1 h on one core.  Parallel Karatsuba at depth 3 splits it into
27 independent leaves of an eighth of the size, which is about 6 min of
wall time on 32 cores.  The norm needs a doubling chain of
log2(d/f) = 22 steps, so the whole run should be hours rather than days,
inside a 3-day limit with a wide margin.

Memory is the real constraint.  One element of the tower is 157 MB and
the product is 1.26 GB; a dry run of `alpha 719` on a 15 GB machine
reached 10.7 GB before the lift itself began, so 64 GB is the right
request, not an over-estimate.

## Running it

`nim_f359.pbs` asks for one node, 32 cores, 64 GB and 72 h.  The knobs:

| variable             | here | what it does                                   |
|----------------------|------|------------------------------------------------|
| NIM_LIFT_THREADS     |   32 | parallel columns in the second-level Frobenius |
| NIM_LIFT_MUL_DEPTH   |    3 | Karatsuba depth of the big product (0 = off)   |
| NIM_LIFT_TWO_K       | 2000 | use two levels when the base would exceed this |
| NIM_LIFT_MAX_K       |25000 | refuse a base field larger than this           |
| NIM_LIFT_MAX_D       |  2e9 | refuse a lift of larger degree                 |

Build with `make -j` after `module load GCC/13.2.0 Boost/1.83.0-GCC-13.2.0`;
NTL must be built with NTL_THREADS and NTL_GF2X_LIB, as it is here.
