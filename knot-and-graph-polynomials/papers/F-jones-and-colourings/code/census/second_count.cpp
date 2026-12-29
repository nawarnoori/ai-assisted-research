// Further check for Remark 5.8 of the paper: a separately written count of d on a Dartmouth table (lines CODE,polynomial in x, x^2 = t).
// |V(e^(i pi/3))|^2 is computed in floating point with x = e^(i pi/6), and d is its logarithm to base 3, rounded.
// It also counts the knots with d >= 4 whose determinant |V(-1)| (x = i) is not divisible by 3^d (must be none).
// Usage: xz -dc TABLE.tar.xz | tar -xO | ./second_count   (build: g++ -O2 -o second_count second_count.cpp)
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
int main() {
    static char l[4096]; std::complex<double> z[12]; long n[12] = {0}, odd = 0, baddet = 0;
    for (int i = 0; i < 12; i++) z[i] = std::polar(1.0, i * M_PI / 6);
    const int re4[4] = {1, 0, -1, 0};
    while (fgets_unlocked(l, sizeof l, stdin)) {
        char *p = strchr(l, ','); if (!p) continue;
        p++; std::complex<double> v = 0; long det = 0;
        while (*p && *p != '\n' && *p != '\r') {
            long s = 1, c = 1, e = 0;
            if (*p == '+') p++; else if (*p == '-') { s = -1; p++; }
            if (*p >= '0' && *p <= '9') c = strtol(p, &p, 10);
            if (*p == 'x') { p++; e = 1; if (*p == '^') e = strtol(p + 1, &p, 10); }
            v += double(s * c) * z[((e % 12) + 12) % 12]; det += s * c * re4[((e % 4) + 4) % 4];
        }
        double q = log(std::norm(v)) / log(3.0); int d = (int)lround(q);
        if (fabs(q - d) > 1e-6 || d < 0 || d > 11) { odd++; continue; }
        n[d]++;
        if (d >= 4 && det % (long)lround(pow(3, d))) baddet++;
    }
    for (int d = 0; d < 12; d++) if (n[d]) printf("d=%d %ld\n", d, n[d]);
    printf("not a power of 3: %ld; determinant not divisible by 3^d for d >= 4: %ld\n", odd, baddet);
}
