"""Milnor numbers of braid1_6317 up to length 4 (from T4_examples.links)."""
import sys
sys.path.insert(0,'.'); from S2_links import Link
for l in open('T4_examples.links'):
    t=l.split()
    if t[0]=='braid1_6317': print(t[0],Link([(t[i],int(t[i+1])) for i in range(1,len(t),2)]).milnor(4,True))
