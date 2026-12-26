"""Finite certificate replay for positive addition and multiplication chains."""
import sys
if sys.version_info < (3, 10):
    print('Python 3.10 or later required', file=sys.stderr)
    sys.exit(2)

import ast
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PINS = ('d165cceee55b946fa7c48b34030beb95eba6286222cd49cca6b2367a1d3164fe',
        'fe42aae0dceefe94ea1347b3cd09ea106b8c2e6c2ccf484f5fecc561a0516c57')
BASES = (2,3,5,7,11,13,17,19,23,29,31,37,41)
COVERS = [(3,2,79,[5]), (4,2,509,[44,101]), (3,3,653,[11,3])]


def require(ok):
    if not ok:
        raise ValueError('certificate mismatch')


def prime(p):
    # Sorenson and Webster, strong pseudoprime threshold for 13 bases.
    require(41 < p < 3317044064679887385961981 and p % 2)
    d = p-1
    while d % 2 == 0:
        d //= 2
    for a in BASES:
        x, t = pow(a,d,p), d
        while x not in (1,p-1) and t < (p-1)//2:
            x, t = x*x % p, 2*t
        require(x == p-1 or (x == 1 and t == d))


def chain(c):
    n = c['N']
    values, gens, exps = [1], [], [[]]
    used = set()
    for i,(op,u,v) in enumerate(c['ops'],1):
        require(op in (0,1) and 0 <= u < i and 0 <= v < i)
        used.update((u,v))
        a,b = values[u],values[v]
        x,y = (exps[j]+[0]*(len(gens)-len(exps[j])) for j in (u,v))
        if op:
            row = [s-t for s,t in zip(x,y)]
            left,right = (prod(g**max(0,e*sign) for g,e in zip(gens,row)) for sign in (1,-1))
            require(left*right*4 <= (left+right)**2)
            require(prod(g**abs(e) for g,e in zip(gens,row)) == left*right)
            gens.append(left+right)
            out = [min(s,t) for s,t in zip(x,y)]+[1]
            z = a+b
        else:
            out = [s+t for s,t in zip(x,y)]
            z = a*b
        require(1 <= z <= n and prod(g**e for g,e in zip(gens,out)) == z)
        values.append(z)
        exps.append(out)
    require(used == set(range(len(values)-1)))
    require(len(gens) == c['adds'] and values[-1] == n)


def box(bases,d):
    return [prod(t) for t in product(*[[a**i for i in range(1<<d)] for a in bases])]


def cover(k,d,q,units):
    prime(q)
    a = {v%q for v in box(BASES[:k],d)}
    for u in units:
        c = set(range(1,q))-a
        require(sum(sum(t*r%q in c for r in c) for t in range(1,q)) == len(c)**2)
        a |= {x*u%q for x in a}
        require((q-1-len(a))*(q-1) <= len(c)**2)
    require(a == set(range(1,q)))


def affine(g):
    k,d,h,q = (g[x] for x in ('K','d','h','q'))
    prime(q)
    a = box(BASES[1:1+k],d)
    b = box(BASES[1:1+h],1)
    require(len(set(a)) == 1<<(k*d) and len(set(b)) == 1<<h)
    require({(u+r*v+s)%q for r,s in g['maps'] for u in a for v in b} == set(range(q)))


def cross(a,b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v,z*u-x*w,x*v-y*u)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def norm(v,p):
    a = next((x for x in v if x%p),0)
    require(a != 0)
    r = pow(a,-1,p)
    return tuple(x*r%p for x in v)


def plane(g):
    p,v = g['p'],g['vectors']
    prime(p)
    e = (1,p-1,1)
    require(v == sorted(v) and all(len(t)==3 and all(0<=x<p for x in t) for t in v))
    pts = {norm(t,p) for t in v}
    require(len(pts)==len(v) and {e,(1,0,0),(0,1,0),(0,0,1)} <= pts)
    require(all(0 in t for t in pts-{e}))
    dirs = Counter(norm(cross(e,t),p) for t in pts-{e})
    require(sum(n>=2 for n in dirs.values()) == g['j'])
    total,grad,seen = 0,[[0]*3 for _ in v],set()
    for ids,w in g['dual']:
        i,j,k = ids
        require(0<=i<j<k<len(v) and 0<w<p and tuple(ids) not in seen)
        seen.add(tuple(ids))
        det = dot(v[i],cross(v[j],v[k]))
        require(det%p==0)
        total += w*(det//p)
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            for t,x in enumerate(cross(v[b],v[c])):
                grad[a][t] += w*x
    require(total%p != 0 and all(x%p == 0 for row in grad for x in row))
    if 'maps' in g:
        affine(g)


def triangles():
    tests = 0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        e = (1,-1,1)
        good = set()
        for i in range(1,p,2):
            if i**3<p:
                good.update([(1,-i,0),(-1,0,i),(0,1,-i),(0,1,-pow(i,-1,p))])
        for a,b in combinations(good,2):
            require(dot(e,cross(a,b))%p != 0)
        for x,y in product(range(1,p),repeat=2):
            a,b = (1,-x,0),(0,1,-y)
            require((dot(e,cross(a,b))%p == 0) == ((1-x)*y%p==1))
            for z in range(1,p):
                require((dot((-1,0,z),cross(a,b))%p == 0) == (x*y%p==z%p))
                tests += 1
    return tests


def blocks(rows,r,h,flip=False):
    width = len(rows[0])
    factors = BASES[:width]
    out = [1]*len(rows)
    m = u = f = 0
    t = (width+r-1)//r
    for group in range(h):
        pairs = {}
        for start in range(0,width,r):
            waiting = {}
            for i in range(group,len(rows),h):
                mask = rows[i][start:start+r]
                val = prod(a for a,b in zip(factors[start:start+r],mask) if b)
                if mask in waiting:
                    j = waiting.pop(mask)
                    pairs[j,i] = pairs.get((j,i),1)*val
                    m += 1
                else:
                    waiting[mask] = i
            for mask,i in waiting.items():
                out[i] *= prod(a for a,b in zip(factors[start:start+r],mask) if b)
                u += 1
        f += len(pairs)
        for (i,j),v in pairs.items():
            out[i] *= v
            out[j] *= v
    if flip:
        out[0] *= 2
    require(out == [prod(a**b for a,b in zip(factors,row)) for row in rows])
    require(t <= len(rows) and 2*m+u <= len(rows)**2)
    require(2*m+u == len(rows)*t and u <= h*t*(1<<r) and 2*h*f <= len(rows)**2)


def central():
    def small_prime(k):
        return k > 1 and all(k % j for j in range(2,isqrt(k)+1))
    for n in range(81):
        c = comb(2*n,n)
        d = prod(k for k in range(n+1,2*n+1) if small_prime(k))
        require(c % d == 0 and d <= c <= 4**n <= (2*n+1)*c)
    for u in range(65):
        for s in range(u+1):
            require(4*s*(u-s) <= u*u)


def constants(cut=8):
    # Two independent counts of signed vectors in an l1 ball.
    for m in range(9):
        for t in range(17):
            z = sum((1<<i)*comb(m,i)*comb(t,i) for i in range(min(m,t)+1))
            require(z <= (1<<m)*comb(t+m,m))
            if m<=3 and t<=5:
                require(z == sum(sum(map(abs,a))<=t for a in product(range(-t,t+1),repeat=m)))
    for a in range(1,65):
        require(max(Q(i*(a-i),2*a*a) for i in range(a+1)) <= Q(1,cut))
        for b in range(1,33):
            c,beta = Q(a,8),Q(b,16)
            rho = min(1,c*c*Q(1,cut),beta)
            require(8*rho<=c*c and rho<=beta and (8*rho==c*c or rho in (1,beta)))
    for n in [2**t+z for t in (16,35,64,129,255,511,1023) for z in range(64)]:
        v = n.bit_length()-1
        w = isqrt(v)//2
        c = 1-n%2
        u = 1
        for i in range(1,w):
            if ((n-c-u)>>i)&1:
                u *= 1+(1<<i)
        require(u<1<<(w*w) and n>c+u and (n-c-u)%(1<<w)==0)


def main():
    tree = ast.parse(Path(__file__).read_text(encoding='utf8'))
    require(not any(isinstance(x,ast.Div) or (isinstance(x,ast.Constant) and type(x.value)==float)
                    for x in ast.walk(tree)))
    records = []
    for filename,digest in zip(('chains','planes'),PINS):
        raw = ROOT.joinpath('data',filename+'.json').read_bytes()
        require(sha256(raw).hexdigest()==digest)
        # Decimal groups separated by underscores denote large integers.
        records.append(json.loads(raw))
        for item in records[-1]:
            stack = [item]
            while stack:
                node = stack.pop()
                for key in range(len(node)) if type(node)==list else node:
                    x = node[key]
                    if type(x) in (dict,list):
                        stack.append(x)
                    elif type(x)==str:
                        node[key] = int(x)
                    else:
                        require(type(x)==int)
    chains,planes = records
    require(len(chains)==18 and len(planes)==8)
    for c in chains:
        chain(c)
    for g in planes:
        plane(g)
    for args in COVERS:
        cover(*args)
    constants()
    central()
    require(sum(len(g['dual']) for g in planes)==3091)
    for group,steps in ((chains[:9],1552),(chains[9:],1615)):
        require(sum(len(c['ops']) for c in group)==steps)
        require(sum(c['adds'] for c in group)==477)
    rows = [tuple((i>>j)&1 for j in range(8)) for i in range(256)]
    for r,h in product((1,2,3,5),(1,2,7)):
        blocks(rows,r,h)
    tests = triangles()
    print('chains',len(chains),'ops',sum(len(x['ops']) for x in chains),
          'adds',sum(x['adds'] for x in chains),'planes',len(planes),
          'dual',sum(len(x['dual']) for x in planes),'triples',tests)
    require(sys.argv[1:] in ([],['--force-fail']))
    if sys.argv[1:]:
        corrupt = []
        for key,value in [('N',0),('adds',0),('ops',[])]:
            corrupt.append((chain,(dict(chains[0],**{key:value}),)))
        for op in ([0,0,0],[2,0,0],[1,1,0],[1,-1,0]):
            c = deepcopy(chains[0])
            c['ops'][0] = op
            corrupt.append((chain,(c,)))
        for i in range(6):
            g = deepcopy(planes[-1])
            if i==0:
                g['j'] += 1
            if i==1:
                g['dual'].pop()
            if i==2:
                g['vectors'].pop()
            if i==3:
                g['vectors'][1] = g['vectors'][0]
            if i==4:
                g['dual'][0][1] += 1
            if i==5:
                g['maps'] = [[1,1]]
            corrupt.append((plane,(g,)))
        corrupt.extend([(cover,(3,2,79,[1])),(blocks,(rows,3,2,True)),(constants,(9,))])
        bad = 0
        for fn,args in corrupt:
            try:
                fn(*args)
            except ValueError:
                bad += 1
        print('FloatOps=0 BAD=1 rejected=%d/%d'%(bad,len(corrupt)))
        return 1 if bad==len(corrupt) else 2
    print('FloatOps=0 BAD=0')
    return 0


if __name__=='__main__':
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, IndexError, OSError, ArithmeticError) as error:
        print('FloatOps=0 BAD=1', error)
        sys.exit(1)
