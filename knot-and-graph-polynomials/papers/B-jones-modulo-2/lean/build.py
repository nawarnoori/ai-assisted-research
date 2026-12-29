"""Runs inside the container. Compiles the named Lean modules and everything they import from
TauCeti (read-only source under /pkgs/TauCeti) or from /proj/src, in dependency order.
Mathlib and the other packages are used as already built. A module is compiled again only
when its source or one of its imports changed. Usage: python3 build.py JOBS MODULE..."""
import re, os, sys, subprocess, time, hashlib
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
PK, OUT = '/pkgs', '/proj/build'
SRC = ['/proj/src', PK + '/TauCeti']
jobs = int(sys.argv[1]); targets = sys.argv[2:]
def find(m):
    for r in SRC:
        p = f"{r}/{m.replace('.', '/')}.lean"
        if os.path.exists(p): return p
deps, order, h = {}, [], {}
def visit(m):
    if m in deps: return
    t = open(find(m)).read()
    deps[m] = []
    for i in re.findall(r'^(?:public |meta |private )*import (?:all )?(\S+)', t, re.M):
        if find(i): deps[m].append(i); visit(i)
    h[m] = hashlib.sha256((t + ''.join(h[i] for i in deps[m])).encode()).hexdigest()
    order.append(m)
for m in targets: visit(m)
ext = [p for p in sorted(os.listdir(PK)) if p not in ('TauCeti', 'PaperLib') and os.path.isdir(f'{PK}/{p}/.lake/build/lib/lean')]
env = dict(os.environ, LEAN_PATH=':'.join([OUT] + [f'{PK}/{p}/.lake/build/lib/lean' for p in ext]))
def build(m):
    o = f"{OUT}/{m.replace('.', '/')}"; stamp = o + '.sha'
    if os.path.exists(stamp) and open(stamp).read() == h[m]: return m, 0, 0, ''
    os.makedirs(os.path.dirname(o), exist_ok=True)
    if os.path.exists(stamp): os.remove(stamp)
    t = time.time()
    root = next(s for s in SRC if find(m).startswith(s))
    r = subprocess.run(['lean', '-j2', '--root=' + root, '-o', o + '.olean', '-i', o + '.ilean', find(m)], cwd=root, env=env, capture_output=True, text=True)
    if r.returncode == 0: open(stamp, 'w').write(h[m])
    return m, r.returncode, time.time() - t, r.stdout + r.stderr
done, running, bad = set(), {}, False
with ThreadPoolExecutor(jobs) as ex:
    todo = list(order)
    while todo or running:
        if not bad:
            for m in [m for m in todo if all(d in done for d in deps[m])][:jobs - len(running)]:
                todo.remove(m); running[ex.submit(build, m)] = m
        if not running: break
        for f in wait(running, return_when=FIRST_COMPLETED)[0]:
            m, code, sec, out = f.result(); del running[f]
            if code == 0: done.add(m)
            else: bad = True
            if sec or code: print(f"{'ok ' if code == 0 else 'FAILED'} {m} {sec:.0f}s", flush=True)
            if out and (code or not m.startswith('TauCeti')): print(out, flush=True)
print('ALL OK' if not bad and len(done) == len(order) else 'NOT COMPLETE', len(done), 'of', len(order))
sys.exit(1 if bad else 0)
