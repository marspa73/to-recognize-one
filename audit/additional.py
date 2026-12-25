"""Independent finite calculations. No Lean code or certificate is read."""
from itertools import product
from functools import lru_cache


def check(p, error):
    if not p:
        raise ValueError(error)


@lru_cache(None)
def bags(n, k):
    return tuple(x for x in product(range(k + 1), repeat=n) if any(x))


@lru_cache(None)
def entries(x):
    return tuple(i for i,c in enumerate(x) for _ in range(c))


def table(t, k):
    """All pairs of occurrences, then a single truncation per output."""
    v, a = len(t), len(t[0])
    def times(x,y):
        r = [0]*v
        for i in entries(x):
            for j in entries(y):
                r[t[i][j]] += 1
        return tuple(min(k,c) for c in r)
    return {x:{y:times(x,y) for y in bags(a,k)} for x in bags(v,k)}


def diagram(m,x,y,short=False):
    # Canonical labels in order of first occurrence. Equal tables identify
    # all term equations by induction. For short terms only, stop at products.
    ids, seen = {}, []
    def label(t):
        if t not in ids:
            ids[t] = len(ids)
            seen.append(t)
        return ids[t]
    code = [label(x),label(y)]
    if short:
        return tuple(code + [label(m[u][v]) for u in (x,y) for v in (x,y)])
    i = 0
    while i < len(seen):
        u = seen[i]
        for v in seen[:i]:
            code.extend((label(m[u][v]), label(m[v][u])))
        code.append(label(m[u][u]))
        i += 1
    return tuple(code)


def compare(m,n,x,y,short):
    a = {diagram(m,x,u,short) for u in m}
    b = {diagram(n,y,u,short) for u in n}
    check(a <= b, (x,y,short,a-b))
    print("  %s -> %s, %s, %d source types, %d target types" %
          (x,y,"height <= 1" if short else "all terms",len(a),len(b)))


def example():
    basis = ((0,0,0), (0,0,0), (0,0,2))
    saved = {}
    for k in range(1,8):
        m = table(basis,k)
        if k in (4,5):
            saved[k] = m
        if k == 1:
            a,b = (0,1,0),(1,1,0)
            s = {u:{a:b,b:a}.get(u,u) for u in m}
            check(all(s[m[x][y]] == m[s[x]][s[y]] for x in m for y in m),"swap")
            print("Semigroup 1: singleton-moving involution verified.")
            continue
        sq = {x:m[x][x] for x in m}
        roots = {x for x in m if all(m[x][y] != x and
                 (sq[y] != sq[x] or y in (x,sq[x])) for y in m)}
        check(roots == {(0,1,0)}, (k,roots))
        true = {x for x in m if sum(x) == 1}
        nested = {x for x in m if any(m[x][y] == sq[y] for y in roots)}
        simple = {x for x in m if any(m[x][y]==y!=sq[y] for y in m) and
                  all(m[x][y] != sq[x] or y==x or sq[y] in (y,x) for y in m)}
        cubic = {x for x in m if x in roots or (sq[x]==x and
                 all(m[x][y]!=m[x][sq[y]] or sq[y]==m[y][sq[y]] for y in m))}
        quadratic = {x for x in m if x in roots or (sq[x]==x and
                     all(m[x][y] != x or sq[y] in (x,y) for y in m))}
        check(nested==true and (simple==true)==(k>=4) and
              (quadratic==true)==(k>=5) and (cubic==true)==(k==4),
              (k,nested^true,simple^true,cubic^true,quadratic^true))
        if k == 4:
            check(quadratic-true == {(0,0,4)}, "fourth cap exception")
        if k in (2,3,4):
            x,z=(1,0,0),(k,0,1)
            sets = [{a:diagram(m,t,a) for a in m} for t in (x,z)]
            expected = [(0,1,1),(1,0,1)] if k==4 else []
            for i in (0,1):
                right = set(sets[1-i].values())
                missing = sorted(y for y,u in sets[i].items() if u not in right)
                check(missing==expected,(k,i,missing))
        print("Semigroup %d: %d inputs, all four tests and their boundaries verified."%(k,len(m)))
    print("One-way simulations without loading the Lean tables:")
    m,n=saved[4],saved[5]
    compare(m,n,(0,0,1),(5,0,1),False)
    compare(m,n,(0,0,4),(1,0,0),False)
    compare(m,m,(1,0,0),(4,0,1),True)
    compare(m,m,(0,0,4),(1,0,0),True)

def larger_caps():
    # Here cc=c is the only nonzero product. Stream all pairs without a
    # quadratic multiplication table. Use the raw counts before capping.
    for k in range(8,13):
        base = bags(3,k)
        def times(x,y):
            c = x[2]*y[2]
            return (min(k,sum(x)*sum(y)-c),0,min(k,c))
        square = {x:times(x,x) for x in base}
        # Both elements are idempotent, so every one-input term has the
        # same value as its input. No quantifier-free test separates them.
        a,b = (1,0,0),(k,0,0)
        check(square[a]==a and square[b]==b and sum(a)==1!=sum(b), (k,a,b))
        for x in base:
            exists,universal = False,True
            xx = square[x]
            for y in base:
                xy,yy = times(x,y),square[y]
                if xy==y and y!=yy:
                    exists = True
                if xy==xx and y!=x and yy!=y and yy!=x:
                    universal = False
            check((exists and universal)==(sum(x)==1), (k,x))
        print(f"Semigroup {k}: displayed formula on all {len(base)**2} pairs; rank-zero obstruction verified.")


if __name__=="__main__":
    example()
    larger_caps()
