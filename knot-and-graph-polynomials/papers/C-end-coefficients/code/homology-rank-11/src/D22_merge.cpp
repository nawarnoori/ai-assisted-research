// Used for: Theorem thm:betti, genus 12, and the direct check of m(11,20) = 110 after Theorem thm:twelve.
// Build and run: see D22_run.sh and README.md of the folder code.
// Compares two families of sorted files of 64-bit numbers as sets. usage: D22_merge M DIR-A DIR-B    (files DIR/*.M)
// The range of numbers is cut into 256 pieces; for each piece all files of a family are read and repeats removed. The checksum is the sum
// of the numbers modulo 2^64 over the set. Up to 5 numbers which are in only one set are printed.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <string>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
typedef uint64_t V; struct File { const V *at, *end; };
static std::vector<File> open_all(const std::string& d, const std::string& m, size_t& total) { std::vector<File> l; for (auto& e : std::filesystem::directory_iterator(d)) if (e.path().extension() == "." + m) { size_t n = e.file_size() / 8; if (!n) continue; int f = ::open(e.path().c_str(), O_RDONLY); auto p = (const V*)mmap(0, n * 8, PROT_READ, MAP_PRIVATE, f, 0); close(f); if (p == MAP_FAILED) { perror("mmap"); exit(1); } l.push_back({p, p + n}); total += n; } return l; }
static std::vector<V> piece(std::vector<File>& l, int k) { std::vector<V> o; for (auto& f : l) while (f.at < f.end && int(*f.at >> 56) == k) o.push_back(*f.at++); std::sort(o.begin(), o.end()); o.erase(std::unique(o.begin(), o.end()), o.end()); return o; }
int main(int c, char** v) { size_t ta = 0, tb = 0, a = 0, b = 0, oa = 0, ob = 0; V sa = 0, sb = 0; auto A = open_all(v[2], v[1], ta), B = open_all(v[3], v[1], tb);
    for (int k = 0; k < 256; k++) { auto x = piece(A, k), y = piece(B, k); a += x.size(); b += y.size(); for (V z : x) sa += z; for (V z : y) sb += z; std::vector<V> d; std::set_difference(x.begin(), x.end(), y.begin(), y.end(), std::back_inserter(d)); for (V z : d) if (oa++ < 5) printf("only in the first: %llu\n", (unsigned long long)z); d.clear(); std::set_difference(y.begin(), y.end(), x.begin(), x.end(), std::back_inserter(d)); for (V z : d) if (ob++ < 5) printf("only in the second: %llu\n", (unsigned long long)z); }
    for (auto& f : A) if (f.at != f.end) return puts("a file is not sorted"), 1; for (auto& f : B) if (f.at != f.end) return puts("a file is not sorted"), 1;
    printf("size %s: first %zu files, %zu entries, %zu different, checksum %016llx; second %zu files, %zu entries, %zu different, checksum %016llx; only first %zu, only second %zu\n", v[1], A.size(), ta, a, (unsigned long long)sa, B.size(), tb, b, (unsigned long long)sb, oa, ob); return oa || ob; }
