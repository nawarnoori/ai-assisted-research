# Used for: Theorem thm:better and Appendix sec:cases.
# Build and run: see README.md of the folder code.
"""D14: adds up the outputs of several runs of D14_cases.   Run: python3 D14_sum.py FILE ..."""
import re, sys
pics = inst = terms = tested = twins = lit = over = fails = 0
cases, loss, true, ratio = {}, {}, {}, 0
for p in sys.argv[1:]:
    sec = ''
    for l in open(p):
        m = re.match(r'reduced connected pictures checked: (\d+); instances .*?: (\d+); terms checked: (\d+)', l)
        if m: pics += int(m[1]); inst += int(m[2]); terms += int(m[3])
        m = re.match(r'pictures on which the inequality was tested: (\d+)', l)
        if m: tested += int(m[1])
        if l.startswith('cases (number'): sec = 'c'; continue
        if l.startswith('smallest losses'): sec = 'l'; continue
        if l.startswith('largest sum of weights'): sec = 't'; continue
        m = re.match(r'places with y1 = y2: (\d+), at (\d+) .*overlap: (\d+)', l)
        if m: twins += int(m[1]); lit += int(m[2]); over += int(m[3])
        m = re.match(r'largest \|f\|/bound over non-empty pictures: ([\d.]+)', l)
        if m: ratio = max(ratio, float(m[1])); sec = ''
        if not l.startswith('   '): 
            m = re.match(r'FAILURES: (\d+)', l)
            if m: fails += int(m[1])
            continue
        if sec == 'c':
            k, v = l.strip().rsplit(None, 1); cases[k] = cases.get(k, 0) + int(v)
        if sec == 'l':
            m = re.match(r'\s+(.*?)\s+claimed \((.*?)\)\s+smallest seen \((.*?)\)', l)
            v = list(map(int, m[3].split(';'))); o = loss.get(m[1], (m[2], v))[1]
            loss[m[1]] = (m[2], [min(x, y) for x, y in zip(o, v)])
        if sec == 't':
            k, x, y = l.strip().rsplit(None, 2); o = true.get(k, (0, 0)); true[k] = (max(o[0], float(x)), max(o[1], float(y)))
print('files %d, reduced connected pictures %d, instances %d, terms %d, inequality tested on %d, largest ratio %.6f, FAILURES %d' % (len(sys.argv) - 1, pics, inst, terms, tested, ratio, fails))
print('places with y1 = y2: %d, (NT) as printed wrong there: %d; y1 != y2 with overlapping neighbourhoods: %d' % (twins, lit, over))
for k in sorted(cases): print('  %-28s %10d   largest true sum at A\' %.6f, at the limit %.6f' % (k, cases[k], *true[k]))
for k in sorted(loss): print('  %-46s claimed (%s) smallest seen (%s)' % (k, loss[k][0], ';'.join(map(str, loss[k][1]))))
