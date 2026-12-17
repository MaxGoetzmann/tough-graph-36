// Brute-force 1-toughness check: for every vertex subset S with 1 <= |S| <= n/2,
// count components of G - S and report the max of (c - |S|) over S with c >= 2.
// (|S| > n/2 can never violate: c <= n - |S| < |S|.)
// Input: n, then n lines of 4 neighbour indices.  Usage: ./brute_tough < graph.txt [nthreads part]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int n; static uint64_t adj[64];

static int comps(uint64_t alive) {
    int c = 0;
    while (alive) {
        uint64_t fr = alive & -alive, comp = fr;
        while (fr) {
            uint64_t nf = 0, t = fr;
            while (t) { int x = __builtin_ctzll(t); t &= t - 1; nf |= adj[x]; }
            nf &= alive & ~comp; comp |= nf; fr = nf;
        }
        alive &= ~comp; c++;
    }
    return c;
}

int main(int argc, char **argv) {
    int part = argc > 2 ? atoi(argv[2]) : 0, parts = argc > 1 ? atoi(argv[1]) : 1;
    if (scanf("%d", &n) != 1) return 1;
    for (int i = 0; i < n; i++) for (int k = 0; k < 4; k++) { int j; scanf("%d", &j); adj[i] |= 1ull << j; }
    uint64_t full = (n == 64) ? ~0ull : ((1ull << n) - 1);
    int worst = -1000; uint64_t worstS = 0; long long checked = 0;
    // enumerate subsets by top bits split across parts: S over all 2^n, skip |S| > n/2
    uint64_t total = 1ull << n;
    for (uint64_t S = 1 + part; S < total; S += parts) {
        int s = __builtin_popcountll(S);
        if (s > n / 2) continue;
        checked++;
        int c = comps(full & ~S);
        if (c >= 2 && c - s > worst) { worst = c - s; worstS = S; }
    }
    printf("checked=%lld worst(c-|S|, c>=2)=%d at S=%llx\n", checked, worst, (unsigned long long)worstS);
    return 0;
}
