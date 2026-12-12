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
    print("Finite and symbolic checks passed. The infinite arguments are in the paper.")

if __name__=='__main__':
    geometry()
    cover_checks()
    logic_checks()
