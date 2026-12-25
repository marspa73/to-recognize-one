"""Read the proof's two diagrams and check them using the multiplication table.
The cross-check below enumerates the actual multisets, not the closed formula
for their three coordinates. The all-caps assertion is proved separately in Lean.
"""
from ast import literal_eval
from itertools import product
from pathlib import Path
import re

TABLE = ((0,0,0), (0,0,0), (0,0,2))

def check(condition, details):
    if not condition:
        raise ValueError(details)

def mult(k, x, y):
    w = [0,0,0]
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            w[TABLE[i][j]] += a*b
    return tuple(min(k,n) for n in w)

def diagrams(source, k, base, m):
    match = re.search(r"def cert%d : List Diagram := (\[.*?\n.*?\])\n\n" % k, source, re.S)
    check(match is not None, "missing diagrams")
    graphs = literal_eval(match[1])
    left, right = set(), set()
    anchor = (1,0,0), (k,0,1)
    for pairs in graphs:
        g = set(pairs)
        check(anchor in g, (k, "anchor"))
        l = {x for x,y in g}
        r = {y for x,y in g}
        check(l <= base and r <= base and len(l)==len(r)==len(g), "not a matching")
        for (x,y),(u,v) in product(g,repeat=2):
            check((m[x,u],m[y,v]) in g, (k,"not closed",x,y,u,v))
        left.update(l)
        right.update(r)
    check(left == right == base, "missing reply")
    print(f"k={k}: {len(graphs)} closed matchings. All {len(base)} moves covered in both directions.")

def atomic_diagram(x, y, m):
    """Canonical multiplication table in order of term evaluation.
    Name x first, then y. Close under both product orders.
    Compare only term equalities, never the underlying coordinates.
    """
    ids, elements = {}, []
    def name(t):
        if t not in ids:
            ids[t] = len(elements)
            elements.append(t)
        return ids[t]
    code = [name(x), name(y)]
    i = 0
    while i < len(elements):
        u = elements[i]
        for j in range(i):
            v = elements[j]
            code.extend((name(m[u,v]),name(m[v,u])))
        code.append(name(m[u,u]))
        i += 1
    return tuple(code)

def moves(k,base,m):
    a,b=(1,0,0),(k,0,1)
    L={y:atomic_diagram(a,y,m) for y in base}
    R={y:atomic_diagram(b,y,m) for y in base}
    ls,rs = set(L.values()),set(R.values())
    left = sorted(t for t in L if L[t] not in rs)
    right = sorted(t for t in R if R[t] not in ls)
    expected = [] if k < 4 else [(0,1,1),(1,0,1)]
    check(left == right == expected, (k,left,right))
    print(f"k={k}: one-move obstructions from [0] {left}, from k[0]+[c] {right}.")

def inspect(k, source):
    base = set(product(range(k+1),repeat=3)) - {(0,0,0)}
    m = {(x,y):mult(k,x,y) for x in base for y in base}
    check(all(z in base for z in m.values()), "not closed")
    singletons = {x for x in base if sum(x)==1}
    if k == 1:
        a,b = (0,1,0),(1,1,0)
        swap = {x:{a:b,b:a}.get(x,x) for x in base}
        check(swap[a]==b and all(swap[swap[x]]==x for x in base), "swap")
        check(all(swap[v]==m[swap[x],swap[y]] for (x,y),v in m.items()), "automorphism")
        print("k=1: swap verified on all 49 pairs.")
        return
    if 2 <= k <= 4:
        moves(k,base,m)
    if k in (2,3):
        diagrams(source,k,base,m)
    sq = {x:m[x,x] for x in base}
    candidates = {y for y in base if sq[y]!=y and all(
        m[y,z]==m[sq[y],z] and (sq[z]!=sq[y] or z in (y,sq[y])) for z in base)}
    check({x for x in base if any(m[x,y]==sq[y] for y in candidates)}==singletons, (k,"rank two"))
    if k>=4:
        def test(x):
            t=sq[x]
            if all(m[x,j]==j for j in sq.values()):
                return True
            if sq[t]!=t or not any(sq[m[t,y]]!=m[t,y] for y in base):
                return False
            for j in sq.values():
                w=sq[j]
                if j!=w and m[t,j]==m[t,w]!=w and sq[w]==w:
                    return True
            return False
        check({x for x in base if test(x)}==singletons,(k,"rank one"))
    print(f"k={k}: {len(base)} elements. Correct on all inputs at rank " + ("two." if k<4 else "one and two."))

def tiny():
    # Every labelled table of order one or two. No isomorphism filtering.
    for n in (1,2):
        for k in (2,3):
            base = set(product(range(k+1),repeat=n)) - {(0,)*n}
            count = 0
            for op in product(range(n),repeat=n*n):
                def evaluate(x,y):
                    z=[0]*n
                    for i in range(n):
                        for j in range(n):
                            z[op[i*n+j]] += x[i]*y[j]
                    return tuple(min(k,a) for a in z)
                t={(x,y):evaluate(x,y) for x,y in product(base,repeat=2)}
                count+=1
                for x in base:
                    p=all(t[x,y]==t[y,y] for y in base)
                    q=any(y!=t[x,x] and y==t[x,y] for y in base)
                    r=any(x==t[y,x] and y==t[y,y] for y in base)
                    u=any(x==t[y,x] and t[x,x]!=t[y,y] for y in base)
                    v=any(y!=t[x,y] and t[x,y]==t[y,y] for y in base)
                    w=any(y==t[x,y] and y!=t[y,y] for y in base)
                    phi=p or (q and (not r or not (u and v)) and (r or w))
                    check(phi==(sum(x)==1), (n,k,op,x))
            print(f"n={n}, k={k}: rank one on {count} tables and {count*len(base)} pointed models.")

if __name__ == "__main__":
    tiny()
    source=(Path(__file__).resolve().parent.parent/"ToRecognizeOne.lean").read_text("utf-8")
    for k in range(1,8):
        inspect(k,source)
