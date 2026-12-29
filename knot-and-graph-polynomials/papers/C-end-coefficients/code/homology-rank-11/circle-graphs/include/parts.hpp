// How a search is cut into independent parts, run on several threads, written to a file, stopped and carried on.
//
// For each size n of the smaller class the chord systems are numbered, and system i belongs to the share i mod P of that size. A part is a size
// and a share. Its output is a block of record lines followed by one end line:
//   end program=kappa rank=9 sizes=16 parts=64 option=0 part=5 size=16 systems=218 nodes=48291 graphs=3611 records=7 checksum=1f... seconds=0.02
// The block is written in one step when the part is finished. When a program starts with an existing file, it removes an unfinished
// block at the end, refuses blocks of another search, and leaves out the parts that are already there.
#pragma once
#include "chord_systems.hpp"
#include "search.hpp"
#include <atomic>
#include <ctime>
#include <fcntl.h>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <sstream>
#include <sys/file.h>
#include <thread>
#include <unistd.h>

namespace cg {
struct Options {
    int rank = 0, parts = 64, threads = 1;
    size_t first = 0, step = 1;
    std::string sizes = "all", out, option = "0";
    bool count_only = false;
    std::vector<int> size_list;
};

[[noreturn]] inline void wrong(const std::string& why) { fprintf(stderr, "%s (use --help)\n", why.c_str()); exit(2); }

inline const char* COMMON_HELP =
"  --rank R        rank over the field with two elements, 2 to 12\n"
"  --sizes S       sizes of the smaller class: all (default), or a list such as 16 or 16,17; from R to 2R-1\n"
"  --parts P       number of parts for each size (default 64)\n"
"  --out FILE      output file; the same command carries on after a stop (default: standard output, without carrying on)\n"
"  --threads T     number of threads (default 1); each thread takes the next part that is not done\n"
"  --first I --step K   do only the parts I, I+K, I+2K, ... (for several processes, each with its own file)\n"
"  --count-parts   print the number of parts and stop\n"
"If the environment variable CG_WATCHDOG holds a process number, the program ends after its current parts when that process is gone.\n";

inline long number(const std::string& name, const std::string& text) {
    char* end; long x = strtol(text.c_str(), &end, 10);
    if (text.empty() || *end || x < 0) wrong(name + " needs a number, not '" + text + "'");
    return x;
}

// Reads the common arguments. extra(name, next) handles an argument of one program and returns false if it does not know it.
inline Options read_options(int argc, char** argv, const char* help, std::function<bool(const std::string&, std::function<std::string()>)> extra) {
    Options o;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        auto next = [&]() -> std::string { if (i + 1 >= argc) wrong(a + " needs a value"); return argv[++i]; };
        if (a == "--help" || a == "-h") { printf("%s%s", help, COMMON_HELP); exit(0); }
        else if (a == "--rank") o.rank = number(a, next());
        else if (a == "--sizes") o.sizes = next();
        else if (a == "--parts") o.parts = number(a, next());
        else if (a == "--out") o.out = next();
        else if (a == "--threads") o.threads = number(a, next());
        else if (a == "--first") o.first = number(a, next());
        else if (a == "--step") o.step = number(a, next());
        else if (a == "--count-parts") o.count_only = true;
        else if (!extra(a, next)) wrong("unknown argument " + a);
    }
    int R = o.rank;
    if (R < 2 || R > 12) wrong("--rank must be from 2 to 12");
    if (o.parts < 1 || o.threads < 1 || o.step < 1 || o.first >= o.step) wrong("--parts, --threads and --step must be positive, and --first smaller than --step");
    if (o.sizes == "all") {
        // The sizes near 2R-4 take longest and come first, so that no long part is left for the end.
        for (int n = R; n <= 2 * R - 1; n++) o.size_list.push_back(n);
        std::stable_sort(o.size_list.begin(), o.size_list.end(), [&](int a, int b) { return abs(a - (2 * R - 4)) < abs(b - (2 * R - 4)); });
    } else {
        std::stringstream s(o.sizes); std::string x;
        while (getline(s, x, ',')) {
            int n = number("--sizes", x);
            if (n < R || n > 2 * R - 1) wrong("a size must be from R to 2R-1");
            if (std::count(o.size_list.begin(), o.size_list.end(), n)) wrong("a size is given twice");
            o.size_list.push_back(n);
        }
    }
    if (o.count_only) { printf("%zu\n", o.size_list.size() * o.parts); exit(0); }
    return o;
}

// The checksum in the end line (FNV-1a, 64 bits), so that a changed record is noticed.
inline uint64_t checksum(const std::string& s) { uint64_t h = 1469598103934665603ull; for (unsigned char c : s) h = (h ^ c) * 1099511628211ull; return h; }
inline std::string hex(uint64_t x) { char s[20]; snprintf(s, sizeof s, "%016llx", (unsigned long long)x); return s; }

inline std::map<std::string, std::string> fields(const std::string& line) {
    std::map<std::string, std::string> m; std::stringstream s(line); std::string x;
    while (s >> x) if (size_t e = x.find('='); e != std::string::npos) m[x.substr(0, e)] = x.substr(e + 1);
    return m;
}
inline std::string search_name(const std::string& program, const Options& o) {
    return "program=" + program + " rank=" + std::to_string(o.rank) + " sizes=" + o.sizes + " parts=" + std::to_string(o.parts) + " option=" + o.option;
}

// Collect must have: a function call (rows, count) for each graph; `start(n)`, which is called before a part; `uint64_t graphs`;
// and `std::string records()`, the lines for the part that has just been done, each with a line break at the end.
template <class Collect> int run_parts(const std::string& program, const Options& o, std::function<std::unique_ptr<Collect>()> make) {
    std::string name = search_name(program, o);
    std::set<size_t> done;
    int file = 1;
    if (!o.out.empty()) {
        file = open(o.out.c_str(), O_RDWR | O_CREAT | O_APPEND, 0644);
        if (file < 0) { perror(o.out.c_str()); return 2; }
        if (flock(file, LOCK_EX | LOCK_NB)) { fprintf(stderr, "another process writes to %s\n", o.out.c_str()); return 2; }
        std::ifstream in(o.out);
        std::string line; off_t at = 0, whole = 0;
        while (getline(in, line)) {
            if (in.eof()) break;                                   // the last line has no line break
            at += line.size() + 1;
            if (line.compare(0, 4, "end ")) continue;
            if (line.compare(4, name.size() + 1, name + " ")) { fprintf(stderr, "%s holds a part of another search: %.150s\n", o.out.c_str(), line.c_str()); return 2; }
            done.insert(atol(fields(line)["part"].c_str()));
            whole = at;
        }
        if (ftruncate(file, whole)) { perror("ftruncate"); return 2; }
    }
    std::vector<size_t> todo;
    for (size_t p = o.first; p < o.size_list.size() * o.parts; p += o.step) if (!done.count(p)) todo.push_back(p);
    fprintf(stderr, "%s: %zu parts to do, %zu already finished\n", name.c_str(), todo.size(), done.size());

    std::vector<std::unique_ptr<ChordSystems>> systems(o.size_list.size());
    std::vector<std::once_flag> once(o.size_list.size());
    std::mutex writing;
    std::atomic<size_t> next{0};
    std::atomic<int> status{0};
    const char* dog = getenv("CG_WATCHDOG");
    auto work = [&] {
        auto collect = make();
        while (!status) {
            // All parts of one size that this thread takes in a row share one Search object.
            size_t t = next.fetch_add(1);
            if (t >= todo.size()) return;
            int index = todo[t] / o.parts, n = o.size_list[index];
            std::call_once(once[index], [&] { systems[index] = std::make_unique<ChordSystems>(n, o.rank); });
            with_search(o.rank, n, *collect, [&](auto& search) {
                for (;;) {
                    size_t part = todo[t], used = 0;
                    if (dog && access((std::string("/proc/") + dog).c_str(), F_OK)) { fputs("the watchdog is gone, stopping\n", stderr); status = 3; return; }
                    timespec a, b;
                    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a);
                    search.nodes = 0;
                    collect->start(n);
                    for (size_t i = part % o.parts; i < systems[index]->count(); i += o.parts) { search.run(systems[index]->system(i)); used++; }
                    std::string block = collect->records();
                    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b);
                    char seconds[32];
                    snprintf(seconds, sizeof seconds, "%.3f", (b.tv_sec - a.tv_sec) + 1e-9 * (b.tv_nsec - a.tv_nsec));
                    std::ostringstream end;
                    end << "end " << name << " part=" << part << " size=" << n << " systems=" << used << " nodes=" << search.nodes << " graphs=" << collect->graphs
                        << " records=" << std::count(block.begin(), block.end(), '\n') << " checksum=" << hex(checksum(block)) << " seconds=" << seconds << "\n";
                    block += end.str();
                    {
                        std::lock_guard<std::mutex> hold(writing);
                        for (size_t at = 0; at < block.size() && !status;) {
                            ssize_t w = write(file, block.data() + at, block.size() - at);
                            if (w < 0) { perror("write"); status = 4; } else at += w;
                        }
                    }
                    if (status) return;
                    // Take the next part here if it has the same size; otherwise leave it to the outer loop of some thread.
                    size_t want = next.load();
                    while (want < todo.size() && int(todo[want] / o.parts) == index) if (next.compare_exchange_weak(want, want + 1)) break;
                    if (want >= todo.size() || int(todo[want] / o.parts) != index) return;
                    t = want;
                }
            });
        }
    };
    std::vector<std::thread> threads;
    for (int i = 1; i < o.threads; i++) threads.emplace_back(work);
    work();
    for (auto& t : threads) t.join();
    if (!status) fprintf(stderr, "%s: all parts of this process are finished, %.1f s of processor time\n", name.c_str(), double(clock()) / CLOCKS_PER_SEC);
    return status;
}
}  // namespace cg
