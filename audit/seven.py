"""Independent checks for the one-sided identity theorem and the seven-letter
example. Python standard library only. No Lean source, replies or tables read."""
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



def candidates(v,a):
    # Exactly the tables in which the distinguished right unit 0 acts trivially.
    for t in product(range(v),repeat=v*(a-1)):
        yield tuple((i,)+t[i*(a-1):(i+1)*(a-1)] for i in range(v))



def marked(m,f):
    return any(u != f and m[u][t] == u and
               all(m[y][t] != u or m[f][y] == y for y in m)
               for t,u in m[f].items())


def right(m):
    unit = any(all(m[y][e]==y for y in m) for e in m)
    if not unit:
        return set(m)
    good = [f for f in m if m[f][f] == f and not marked(m,f) and
            all(m[m[y][z]][f]==m[y][m[z][f]] for y in m for z in m)]
    accepted=set()
    for x in m:
        row=set(m[x].values())
        if any(all((y in row)==(m[y][f] in row) for y in m) for f in good):
            accepted.add(x)
    return accepted


def units():
    ntable=npoint=nonassoc=0
    for n,ks in ((1,range(2,7)),(2,range(2,5)),(3,(2,))):
        for s in candidates(n,n):
            assoc=all(s[s[i][j]][l]==s[i][s[j][l]] for i,j,l in product(range(n),repeat=3))
            for k in ks:
                m=table(s,k)
                rev={x:{y:m[y][x] for y in m} for x in m}
                letters={x for x in m if sum(x)==1}
                check(right(m)==letters and right(m) & right(rev)==letters,(s,k))
                # Distinguish precisely the hypotheses used by the proof.
                for f in m:
                    if sum(f)==1 and m[f][f]==f:
                        check(marked(m,f),("idempotent letter",s,k,f))
                    if sum(f)==k and k in f:
                        check(not marked(m,f),("full letter",s,k,f))
                ntable+=1
                npoint+=len(m)
                nonassoc+=not assoc
    print("One-sided units: %d tables with cap (%d nonassociative), %d pointed tests, both orientations."%
          (ntable,nonassoc,npoint),flush=True)


def structure(i,j):
    if max(i,j)<3:
        return 2 if i==j==2 else 0
    if min(i,j)<3:
        return min(i,j)
    return 3+min(3,(i-3)+(j-3))


def diagram(mul,x,y):
    ids,seen={},[]
    def idx(t):
        if t not in ids:
            ids[t]=len(seen)
            seen.append(t)
        return ids[t]
    code=[idx(x),idx(y)]
    i=0
    while i<len(seen):
        u=seen[i]
        # Traverse both directions, including all new terms. The table
        # and the two generator indices encode every atomic equation.
        for v in seen[:i]:
            code.extend((idx(mul(u,v)),idx(mul(v,u))))
        code.append(idx(mul(u,u)))
        i+=1
    return tuple(code)


def monoid(k):
    s=tuple(tuple(structure(i,j) for j in range(7)) for i in range(7))
    check(all(s[i][j]==s[j][i] and s[3][i]==i and
              s[i][s[j][l]]==s[s[i][j]][l] for i,j,l in product(range(7),repeat=3)),s)
    @lru_cache(60000)
    def mul(x,y):
        out=[0]*7
        for a in entries(x):
            for b in entries(y):
                out[s[a][b]]+=1
        return tuple(min(k,t) for t in out)

    zero=(1,0,0,0,0,0,0)
    other=(k,0,1,0,0,0,0)
    b=(0,1,0,0,0,0,0)
    probe=(0,k,0,0,k,0,0)
    def condition(y,z):
        yy,zz=mul(y,y),mul(z,z)
        return ((mul(zz,z)==zz or mul(y,zz)!=mul(yy,zz)) and
                (mul(y,z)!=yy or z==y or zz==z))

    A,B=set(),set()
    exc=0
    for w in bags(7,k):
        # Check the positive universal clause, and a refutation of
        # every incorrect candidate. No quadratic scan of all pairs.
        check(condition(b,w),("miss",w))
        if w!=b:
            rejects=(probe,(k,1,w[2],0,0,0,0),(k,2,w[2],0,0,0,0))
            check(any(not condition(w,z) for z in rejects),("marker",w))
        check((mul(w,b) in (b,zero))==(sum(w)==1),("test",w))
        a,t=diagram(mul,zero,w),diagram(mul,other,w)
        A.add(a)
        B.add(t)
        if any(w[3:]) and min(k,sum(w))==min(k,sum(w[2:])):
            check(a==t,("reply",w))
        else:
            exc+=1
    check(A==B and (len(A),exc)=={2:(11,58),3:(16,333)}[k],(k,len(A),len(B),exc))
    print("Seven: cap %d, %d inputs, %d diagrams on each side, %d moves outside the common rule per side."%
          (k,len(bags(7,k)),len(A),exc),flush=True)
    mul.cache_clear()


if __name__ == "__main__":
    units()
    monoid(2)
    monoid(3)
    print("All unit and monoid checks passed.",flush=True)
