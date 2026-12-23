// Times one GF(2)[x] product of the size the Kummer lift multiplies (about 4 million bits per
// operand), to tell a gf2x built with the carry-less multiply instruction (pclmul) from a generic
// one. Build and run with `make gf2x-check` (honours GF2X_DIR like the main build).
#include <NTL/GF2X.h>
#include <chrono>
#include <cstdio>

using namespace NTL;

int main() {
    const long words = 66000;
    GF2X a, b, c;
    SetSeed(ZZ(1));
    random(a, words * NTL_BITS_PER_LONG);
    random(b, words * NTL_BITS_PER_LONG);
    mul(c, a, b); // warm-up
    double best = 1e9;
    for (int i = 0; i < 3; i++) {
        auto t0 = std::chrono::steady_clock::now();
        mul(c, a, b);
        double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (s < best) best = s;
    }
    std::printf("one %ld-word GF(2)[x] product: %.3f s\n", words, best);
    std::printf(best < 0.1 ? "fast: gf2x uses the carry-less multiply instruction\n"
                           : "slow: gf2x looks like a generic build; see README, \"Fast gf2x\"\n");
    return 0;
}
