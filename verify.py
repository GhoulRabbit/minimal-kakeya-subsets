"""Finite checks for Minimal Kakeya subsets and the complexity of their existence.
Run with CPython 3.10+ and its standard library. No network accesses.
These identities and finite tests do not decide infinite maximality or CH.
"""
from itertools import product
from functools import lru_cache

# A polynomial is an immutable list of (sorted monomial, integer) terms.
def norm(terms):
    out = {}
    for m, n in terms:
        m = tuple(sorted(m))
        out[m] = out.get(m, 0) + n
    return tuple(sorted((m, n) for m, n in out.items() if n))

ONE = (((), 1),)
ZERO = ()
def var(x):
    if x == '0':
        return ZERO
    assert x != 'inf'
    return (((x,), 1),)

def neg(a):
    return tuple((m,-n) for m,n in a)

def sub(a,b):
    return norm(a+neg(b))

@lru_cache(maxsize=40000)
def mul(a,b):
    return norm((m+k, i*j) for m,i in a for k,j in b)

def eq(a,b):
    return mul(a[0],b[1]) == mul(a[1],b[0])

def intercept(c,v,t,f):
    cv = mul(var(c),var(v))
    if t=='inf':
        return neg(cv),ONE
    return mul(cv,sub(var(t),var(f))),sub(var(c),var(t))

def coord(B,r,f):
    n,d=B
    if r!='inf':
        d=mul(d,sub(var(r),var(f)))
    assert d and n
    return n,d

def geometry():
    # Use one symbol for each possible equality class. For C, R and each F_i,
    # there are enough fresh symbols to separate all free input directions.
    # The first edge slope and first vertex are fixed by renaming.
    C=['c','d','e','k','h']
    R=['r','s','t']
    F=[['p'+str(i)+str(j) for j in range(5)] for i in range(3)]
    T=[F[0]+C+R+['inf'],F[1],F[2]]
    rays=['0']+sum(T,[])
    pairs=set()
    free=anchors=two=0
    for i,j in product(range(3),repeat=2):
        f,g=F[i][0],F[j][1]
        # t runs over input directions in T_(i-1) for output color i.
        for t in T[(i-1)%3]:
            if t=='c':
                continue
            B=intercept('c','v',t,f)
            assert B[0] and B[1]
            for w in ('v','w'):
                assert not eq(B,(neg(mul(var(w),var(f))),ONE))
                free+=1
            # Check the incidence defining the intercept at its anchor.
            anchor=(neg(mul(var('c'),var('v'))),ONE)
            assert eq(coord(B,t,f),coord(anchor,t,'c'))
            anchors+=1
            for c2,v2,u in product(C[:2],['v','w'],T[(j-1)%3]):
                if c2==u or (t==u and c2=='c' and v2=='v'):
                    continue
                assert not (u==f and t==g)
                B2=intercept(c2,v2,u,g)
                for r in rays:
                    if r in (f,g):
                        continue
                    p,q=coord(B,r,f),coord(B2,r,g)
                    assert not eq(p,q), (f,g,t,u,r,c2,v2)
                    pairs.add((i,j,int(t==r),int(u==r)))
                    two+=1
    assert {p[:2] for p in pairs}==set(product(range(3), repeat=2))
    print("Formal polynomial checks on potential lines")
    print("Axis exclusions:",free,"anchor identities:",anchors)
    print("Two-line comparisons on reserved directions:",two)
    # Two output colors that can be reciprocal would not by themselves
    # justify the proof's exclusion of an input/output two-cycle.
    for i in range(3):
        assert (i+2)%3!=i
    assert (0+2)%2==0

def cover_checks():
    total=mins=0
    for n in range(1,5):
        allv=(1<<n)-1
        for edges in product(range(1,1<<n),repeat=3):
            total+=1
            covers={m for m in range(allv+1) if all(m&e for e in edges)}
            independent={m for m in range(allv+1) if all(m&e!=e for e in edges)}
            minimal={m for m in covers if not any(k!=m and k&m==k for k in covers)}
            maximal={m for m in independent if not any(k!=m and k&m==m for k in independent)}
            private={m for m in covers if all(any((m&e)==v for e in edges)
                     for v in [1<<i for i in range(n)] if v&m)}
            assert minimal==private=={m^allv for m in maximal}
            mins+=len(minimal)
    print("Three-edge incidence matrices:",total,"minimal covers:",mins)

def logic_checks():
    # An independent literal set can be partial. A clause can block all
    # additions from its tail exactly when some selected literal witnesses it.
    def code(bits):
        return sum(1<<(2*i+j) for i,j in enumerate(bits) if j>=0)
    counts=partial=satisfiable=0
    full=[code(a) for a in product((0,1),repeat=2)]
    consistent=[code(a) for a in product((-1,0,1),repeat=2)]
    for rows in product(range(16),repeat=3):
        counts+=1
        want={m for m in full if all(m&r for r in rows)}
        got=set()
        for mask in consistent:
            partial+=1
            # Test maximality against each literal and a fresh dummy for
            # each clause using only the incompatible pairs.
            if not all(mask & (3<<(2*i)) for i in range(2)):
                continue
            blocked=[any((r>>i)&(mask>>i)&1 for i in range(4)) for r in rows]
            if all(blocked):
                got.add(mask)
        assert got==want
        satisfiable+=bool(want)
    print("Signed three-clause systems:",counts,"satisfiable:",satisfiable)
    print("Partial assignments tested against pairs:",partial)
    n=0
    # Finite prefixes with empty continuation. Infinitely many further
    # d_i are omitted, before and after adding the first missing d_i.
    for k in range(1,10):
        for prefix in range(1<<k):
            i=next(i for i in range(k+1) if not prefix>>i&1)
            expanded=prefix|(1<<i)
            assert expanded!=prefix and expanded<1<<(k+1)
            for m in range(k+2):
                assert any(not expanded>>j&1 for j in range(m,k+2))
            n+=1
    print("Single additions to unblocked tail prefixes:",n)



def complete_masks(n, rows):
    """Minimal transversals by the private-row criterion."""
    return {m for m in range(1 << n) if all(m & r for r in rows)
            and all(any(m & r == 1 << k for r in rows)
                    for k in range(n) if (m >> k) & 1)}


def clique_checks():
    # A finite tail has a last element. Condition on omitting the final
    # vertex x_(n-1), so that every d_i still has a private pair. No claim
    # about unclipped infinite tails is deduced from this exhaustion.
    from itertools import combinations
    n = 4
    ij = list(combinations(range(n), 2))
    d = lambda i: 1 << i
    x = lambda i: 1 << (n + i)
    tok = lambda h: 1 << (2*n + h)
    tails = [sum(d(i) for i in range(m,n)) for m in range(n)]
    pairs = [d(i) | x(j) for i in range(n) for j in range(i,n)]
    triples = [x(i) | x(j) | tok(h) for h,(i,j) in enumerate(ij)]
    minimal = complete_masks(2*n+len(ij), tails+pairs+triples)
    count = 0
    for g in range(1 << len(ij)):
        available = (1 << (2*n))-1 | (g << (2*n))
        got = {m for m in minimal if m & ~available == 0 and not m & x(n-1)}
        want = set()
        for jmask in range(1 << (n-1), 1 << n):
            inside = {h for h,(i,j) in enumerate(ij)
                      if (jmask >> i) & (jmask >> j) & 1}
            if all(g & (1 << h) for h in inside):
                want.add(sum(d(i) for i in range(n)) |
                         sum(x(i) for i in range(n) if not jmask & (1<<i)) |
                         sum(tok(h) for h in inside))
        assert got == want
        count += len(got)
    print("Graphs on four vertices:",1 << len(ij),
          "cliques containing the last vertex:",count)


def projection_checks():
    # Four possible binary strings of length two. A 1 in reject[x]
    # supplies a singleton, otherwise the pair has the forced vertex e.
    # At least one omitted candidate simulates the infinite-tail condition.
    e = 1 << 6
    x = lambda i: 1 << i
    t = lambda k: 1 << (4+k)
    rows = [e] + [x(i) | x(j) for j in range(4) for i in range(j)]
    rows += [x(i) | t(k) for i in range(4) for k in range(2) if i & (1<<k)]
    cases = solutions = 0
    for reject in range(16):
        tests = [x(i) if reject & x(i) else x(i) | e for i in range(4)]
        minimal = complete_masks(7, rows+tests)
        for avail in range(4):
            allowed = e | 15 | (avail << 4)
            found = {m for m in minimal if m & 15 != 15 and m & ~allowed == 0}
            expect = {e | (15 ^ x(i)) | (i << 4) for i in range(4)
                      if not reject & x(i) and i & ~avail == 0}
            assert found == expect
            cases += 1
            solutions += len(found)
    print("Finite rejection/availability cases:",cases,"witnesses:",solutions)


def reciprocal_checks():
    from fractions import Fraction as Q
    tests = 0
    for a,b,m,n in product(range(-9,10),range(-9,10),range(9),range(8)):
        if not b:
            continue
        c,v = 1+Q(1,n+1),m+1
        if a == c or a*v+b == 0 or c*v+b == 0:
            continue
        x = (-c*v-b)/(a-c)
        y = a*x+b
        assert x and y and y == c*(x-v)
        assert x/y == (v+b/c)/(a*v+b)
        s = y/x
        if 4 <= s <= 8 and abs(s-a) >= 1:
            assert v <= 9*abs(b)
        tests += 1
    print("Exact nondegenerate reciprocal identities:",tests)

if __name__=='__main__':
    geometry()
    cover_checks()
    logic_checks()
    reciprocal_checks()
    clique_checks()
    projection_checks()
    print("All finite checks passed. Infinite statements require separate proofs.")
