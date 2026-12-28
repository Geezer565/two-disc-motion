"""Finite-disc schedule tests. Python 3.10+, standard library, no optimizer.

Run from the workspace with python -B examples/check_schedule.py.
Each sample uses joint planar velocities. Complex numbers represent 2-vectors.
Feasibility is computed before and independently of the small-word oracle.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, permutations
from math import acos, atan2, cos, fsum, pi, sin, sqrt, tau
from random import Random

SEED = 20261228
EPS = 3e-10
ANGLE = 2e-11


def require(test, *context):
    if not test:
        raise AssertionError(context)


def dot(x, y):
    return x.real*y.real + x.imag*y.imag


def det(x, y):
    return x.real*y.imag - x.imag*y.real


def unit(t):
    return complex(cos(t), sin(t))


def angle(p):
    return atan2(p.imag, p.real)


def near(p, step):
    """Closest point on the entire closed segment p+[0,1]*step to zero."""
    if step == 0:
        return p
    c = -dot(p, step)/dot(step, step)
    return p + min(1, max(0, c))*step


@dataclass(frozen=True)
class Atom:
    a: complex
    b: complex
    duration: float

    @property
    def v(self):
        return complex((self.b - self.a)*self.duration)


@dataclass(frozen=True)
class Case:
    name: str
    radius: float
    start: complex
    goal: complex
    atoms: tuple
    expected: object = None
    lattice: object = None


def intersection(rows):
    """A point in a bounded intersection n.x <= b, with a dual check if empty."""
    corners = []
    for (n, b), (m, c) in combinations(rows, 2):
        den = det(n, m)
        if abs(den) < 1e-13:
            continue
        p = 1j*(c*n - b*m)/den
        if all(dot(a, p) <= d + EPS for a, d in rows):
            corners.append(p)
    if corners:
        return sum(corners, 0j)/len(corners), None
    # Independent infeasibility certificate. At most three nonnegative weights
    # sum to one, balance the normals, and give a strictly negative rhs.
    for (n, b), (m, c) in combinations(rows, 2):
        if abs(n+m) < 1e-12 and b+c < -EPS:
            return None, (2, -(b+c)/2)
    for (n, b), (m, c), (k, d) in combinations(rows, 3):
        w = det(m, k), det(k, n), det(n, m)
        if min(w) < 0 < max(w) or abs(sum(w)) < 1e-14:
            continue
        i, j, l = (u/sum(w) for u in w)
        cost = i*b + j*c + l*d
        if cost < -EPS/4 and abs(i*n + j*m + l*k) < 1e-12:
            return None, (3, -cost)
    raise AssertionError(("undecided half-planes", rows))


def candidate(p, g, radius, v):
    """Return the translation and the two chains, or a certificate of failure."""
    def half(x):
        return 0. if abs(abs(x)-radius) < 5e-13 else acos(radius/abs(x))
    A = angle(p) + half(p) + pi/2
    width = (angle(g)-angle(p)) % tau - half(p) - half(g)
    B = A+width
    require(0 < width < tau, "blocked angle", width)
    middle = (A+B)/2
    head, tail = [], []
    for i, z in enumerate(v):
        if z == 0:
            continue
        phase = (angle(-z)-A) % tau
        if phase >= tau-ANGLE or phase <= width+ANGLE:
            s = A if phase >= tau-ANGLE else min(B, A+phase)
            tail.append((s, i))
        else:
            head.append((A+phase-pi, i))
    head.sort()
    tail.sort()
    D = g-p
    psi = middle + ((angle(D)-middle+pi) % tau - pi)
    require(A-ANGLE <= psi <= B+ANGLE, "chord direction")
    edges = [v[i] for _, i in head]
    edges.extend(-D if i == -1 else v[i] for _, i in sorted(tail+[(psi, -1)]))
    # Sorted polygon W starts at the first J_0 edge. Include -D only here.
    if all(abs(det(e, D)) <= 1e-12*abs(e)*abs(D) for e in edges):
        return width, None, (1, 0.)
    pos = 0j
    rows = []
    for z in edges:
        n = -1j*z/abs(z)
        t = (angle(z)-A) % tau
        cap = radius if t <= width+ANGLE or t >= tau-ANGLE else max(dot(n,p), dot(n,g))
        # T subset p+q+W translates to (-n).q <= n.(p+pos)-h_T(n).
        rows.append((-n, dot(n,p+pos)-cap))
        pos += z
    require(abs(pos) < EPS, "closure", pos)
    q, cert = intersection(rows)
    return width, None if q is None else (A, B, head, tail, q), cert


def cut(data, v, count):
    A, B, head, tail, q = data
    mid = (A+B)/2
    halfturn = abs(B-A-pi) <= ANGLE
    if halfturn:
        count['halfturn'] += 1
    if not tail:
        count['empty_tail'] += 1
    # Z=sum[0,v_i]. Its edge normals suffice. Axial bounds handle rank 0 or 1.
    generators = [v[i] for _, i in tail]
    normals = [1, 1j] + [1j*z/abs(z) for z in generators]
    rows = [(n, fsum(max(0, dot(n,z)) for z in generators))
            for u in normals for n in (u,-u)]
    cone = [-1j*unit(t) for t in (A, mid, B)]
    rows.extend((-n, -dot(n,q)) for n in cone)
    q0, _ = intersection(rows)
    require(q0 is not None, "prefix feasibility", data)
    e = unit(mid)
    need = -dot(e,q0)
    coeff = {}
    for s, i in reversed(tail):
        weight = -dot(e,v[i])
        if halfturn and min(s-A, B-s) <= ANGLE:
            coeff[i] = float(s > mid)
            count['zero_weight'] += 1
            continue
        require(weight > 0, "negative knapsack weight", weight)
        f = min(1., max(0., need/weight))
        # Suppress an essentially zero run if its lost increment is tiny too.
        tiny = 2e-13/max(1.,abs(v[i]))
        coeff[i] = 0. if f < tiny else 1. if 1.-f < tiny else f
        need = need-weight if f == 1. else 0.
    q1 = sum((v[i]*coeff[i] for _, i in tail), 0j)
    require(abs(need) <= 8*EPS and abs(dot(e,q1-q0)) < 8*EPS, "prefix moment")
    require(min(dot(n,q1-q) for n in cone) >= -12*EPS, "prefix cone")
    prefix = [(i,coeff[i]) for _, i in tail if coeff[i] > 0.]
    suffix = [(i,1.-coeff[i]) for _, i in tail if coeff[i] < 1.]
    require(len(prefix)+len(suffix) <= len(tail)+1, "two split atoms")
    return prefix + [(i,1.) for _, i in head] + suffix


def solve(c, count):
    """ATOMS §§3–4. Fractions in the output word refer to original durations."""
    p, g, radius = c.start, c.goal, c.radius
    v = [a.v for a in c.atoms]
    require(abs(sum(v,0j)-(g-p)) <= EPS, "wrong input displacement")
    require(min(abs(p), abs(g)) >= radius-EPS, "illegal endpoints")
    fixed = [(i,1.) for i, z in enumerate(v) if not z]
    if fixed:
        count['has_zero_projection'] += 1
    n = near(p,g-p)
    if abs(n) >= radius-EPS:
        count['visible'] += 1
        key = lambda i: (angle(v[i])-angle(n)+pi/2) % tau
        full = sorted((i for i,z in enumerate(v) if z), key=key)
        return fixed + [(i,1.) for i in full]
    count['blocked'] += 1
    options = []
    for flip in (False, True):
        rot = complex.conjugate if flip else complex
        z = [rot(x) for x in v]
        width, data, failure = candidate(rot(p), rot(g), radius, z)
        if failure:
            count['failure_'+str(failure[0])] += 1
            if failure[0] != 1:
                count['smallest_dual_gap'] = min(count.get('smallest_dual_gap',1e99),failure[1])
        if data:
            options.append((flip,width,data,z))
    if not options:
        return None
    count['both_sides' if len(options)==2 else 'one_side'] += 1
    if any(w > pi+ANGLE for _,w,_,_ in options):
        count['long_turn_passed'] += 1
        require(len(options)==2, "larger cap without smaller cap")
    flip,width,data,z = next(item for item in options if item[1] <= pi+ANGLE)
    if flip:
        count['reflected'] += 1
    raw = fixed+cut(data,z,count)
    # For two commands §6 may strengthen a three-run schedule to two runs.
    if len(c.atoms)==2 and len(raw)>2:
        for i in (0,1):
            if min(abs(near(p,v[i])),abs(near(p+v[i],v[1-i]))) >= radius-EPS:
                count['two_fixed'] += 1
                return [(i,1.), (1-i,1.)]
        raise AssertionError("two atoms have no unsplit order")
    return raw


def replay(c, word, count):
    """Replay joint commands at the specified speeds, not just their projections."""
    t = [0.]*len(c.atoms)
    first = 0j
    second = c.start
    shortest = abs(c.start)
    directions = []
    used = []
    for i, frac in word:
        require(0 < frac <= 1., "bad fraction", frac)
        atom = c.atoms[i]
        dt = frac*atom.duration
        t[i] += dt
        da, db = dt*atom.a, dt*atom.b
        shortest = min(shortest, abs(near(second-first, db-da)))
        first += da
        second += db
        if atom.v != 0:
            directions.append(angle(atom.v))
        used.append(i)
    require(len(word) <= len(t)+int(len(t)>2), "too many runs", word)
    repetitions = [i for i in set(used) if used.count(i)>1]
    require(len(repetitions)<=1, "multiple cuts")
    active = [i for i in used if c.atoms[i].v != 0]
    if repetitions:
        require(active[0]==active[-1]==repetitions[0], "not a cyclic cut")
    if directions:
        def turns(sign):
            gaps = [(sign*(b-a))%tau for a,b in zip(directions,directions[1:]+directions[:1])]
            return sum(x for x in gaps if x < tau-ANGLE)
        require(min(turns(1),turns(-1)) <= tau+EPS, "bad angular order", directions)
    endpoint_a = sum((z.duration*z.a for z in c.atoms), 0j)
    endpoint_b = c.start+sum((z.duration*z.b for z in c.atoms), 0j)
    errors = [abs(t[i]-z.duration) for i,z in enumerate(c.atoms)]
    horizon = abs(fsum(t)-fsum(z.duration for z in c.atoms))
    endpoint = max(abs(first-endpoint_a), abs(second-endpoint_b), abs(second-first-c.goal))
    deficit = max(0., c.radius-shortest)
    for key, err in [('clock',horizon),('duration',max(errors,default=0.)),
                     ('endpoint',endpoint),('intrusion',deficit)]:
        require(err < 15*EPS, key, err, c.name, word)
        count[key] = max(count[key],err)
    count['runs'] += len(word)
    count['touch' if abs(shortest-c.radius)<15*EPS else 'clear'] += 1
    if repetitions:
        i = repetitions[0]
        positive = [f for k,f in word if k==i]
        count['splits'] += 1
        count['substantial_splits'] += min(positive) > 1e-8


def unsplit(c, count):
    """All n! words, with integer-only disc tests for lattice cases."""
    ok = 0
    n = len(c.atoms)
    if c.lattice is not None:
        start, radius, steps = c.lattice
        def safe(order):
            x,y = start
            for i in order:
                a,b = steps[i]
                d = a*a+b*b
                w = -(x*a+y*b)
                if 0 < w < d and (x*b-y*a)**2 < radius*radius*d:
                    return False
                x += a
                y += b
                if x*x+y*y < radius*radius:
                    return False
            return True
    else:
        v = [z.v for z in c.atoms]
        def safe(order):
            p = c.start
            for i in order:
                z = v[i]
                # No closest-point helper: use endpoint and cross-product tests.
                w = -dot(p,z)
                if 0 < w < dot(z,z) and abs(det(p,z)) < (c.radius-EPS)*abs(z):
                    return False
                p += z
                if abs(p) < c.radius-EPS:
                    return False
            return True
    for word in permutations(range(n)):
        ok += safe(word)
        count['unsplit_words'] += 1
    count['unsplit_cases'] += 1
    count['unsplit_found'] += bool(ok)
    return bool(ok)


def events(p, v, w, r):
    """Critical x of a translating segment p+x*v+[0,1]*w."""
    d = dot(v,v)
    for y in (p, p+w):
        rad = d*r*r-det(v,y)**2
        if rad >= -1e-13*d*(1+abs(y)**2+r*r):
            a, b = -dot(v,y)/d, sqrt(max(0.,rad))/d
            yield a-b
            yield a+b
    if det(w,v):
        h = r*abs(w)
        yield (h-det(w,p))/det(w,v)
        yield (-h-det(w,p))/det(w,v)


def continuous_cut_oracle(c, count):
    """No sorting or containment. Test all orders and all critical cut fractions.

    Each word (i, rest..., i) has initial fraction x and final fraction 1-x.
    The set of safe x in [0,1] is closed. Any internal boundary occurs at a
    vertex on the circle or a translating line tangent to it. The two end
    pieces slide on fixed lines and can change status only at vertex events.
    """
    count['cut_cases'] += 1
    used = [a.v for a in c.atoms if a.v!=0]
    if not used:
        return True
    for order in permutations(range(len(used))):
        v = used[order[0]]
        p = c.start
        middle = []
        roots = {0., 1.}
        for k in order[1:]:
            w = used[k]
            middle.append((p,w))
            roots.update(x for x in events(p,v,w,c.radius) if 0 < x < 1)
            p += w
        for x in sorted(roots):
            count['cut_events'] += 1
            if abs(near(c.start,x*v)) < c.radius-EPS:
                continue
            if abs(near(c.goal,(x-1)*v)) < c.radius-EPS:
                continue
            if all(abs(near(q+x*v,w)) >= c.radius-EPS for q,w in middle):
                return True
    return False


def instance(name, start, radius, atoms, goal=None, expected=None, lattice=None):
    atoms = tuple(atoms)
    require(len({(z.a,z.b) for z in atoms}) == len(atoms), name, "duplicate velocities")
    require(all(z.duration>0 for z in atoms), name, "nonpositive duration")
    if goal is None:
        goal = start + sum((u.v for u in atoms),0j)
    return Case(name, radius, complex(start), complex(goal), atoms, expected, lattice)


def asymmetric(steps, rng=None):
    """Make velocities with the requested increments and unequal centre motion."""
    for i, v in enumerate(steps):
        if rng:
            length = 10**rng.uniform(-1,1)
            a = complex(rng.uniform(-.6,.9), rng.uniform(-.9,.4))
        else:
            length = 1+(i%4)/2
            a = complex((i+1)/16,-(i+3)/8)
        yield Atom(a,a+v/length,length)


def named_cases():
    for name, p, steps, expected in [
        ('empty',2,[],True), ('stationary',1,[0j,0j,0j],True),
        ('point loop',1,[-2,1j,2,-1j],True),
        ('visible tangent',-2+1j,[2-1j,2+1j],True),
        ('visible near',-2+1.000001j,[4],True),
        ('blocked near',-2+.999999j,[4],False),
        ('diameter',-1,[2],False), ('collinear',-3,[2,-1,0,5],False),
        ('two starts inward',1,[-2+3j,-2-3j],False),
        ('two tangent',-2,[2-2j/sqrt(3),2+2j/sqrt(3)],True),
        ('two short',-2,[2-.7j,2+.7j],False),
        ('two loose',-2,[2-1.5j,2+1.5j],True),
        ('two-form false positive',1,[.25,-.75+1j,-.75-1j,-.75],False),
        ('halfturn ties',1,[.5,-1.25+5j/3,-1.25-5j/3,1j,-1j,0],True),
        ('equal directions',1,[.25,.25,-1.25+5j/3,-1.25-5j/3,0],True),
    ]:
        yield instance(name,p,1,asymmetric(steps),expected=expected)
    for n in range(3,25):
        k = n-2
        vel = [(-.75+(2*j-k+1)/(5*k)+1j,5/(3*k)) for j in range(k)]
        vel += [(-.75-1j,5/3)]
        atoms = [Atom(-.5,.5,.5)] + [Atom(-z/2,z/2,t) for z,t in vel]
        yield instance('sharp-'+str(n),1,1,atoms,-1,True)
    for eps in [-.2,-1e-5,-1e-7,0.,1e-7,1e-5,.3]:
        e = .5+eps
        for theta in [0.,.141,1.57,4.2]:
            rot = unit(theta)
            b = (1+e/2)*(-1+4j/3)
            yield instance(f'threshold {eps:g}@{theta:g}',rot,1,
                           asymmetric([e*rot,rot*b,rot*b.conjugate()]),-rot,eps>=0)


def small_lattice():
    # Integer lattice in [-2,2]^2, scaled by two for the exact word oracle.
    grid = [(i,j) for i in range(-4,5,2) for j in range(-4,5,2)]
    for n in (3,4):
        for k,edges in enumerate(combinations_with_replacement(grid,n)):
            if sum(a for a,_ in edges)!=-4 or sum(b for _,b in edges)!=0:
                continue
            yield instance(f'lattice-{n}-{k}',1,1,
                           asymmetric([complex(a,b)/2 for a,b in edges]),-1,
                           lattice=((2,0),2,edges))


def random_cases(rng, ncases):
    for k in range(ncases):
        n = rng.randrange(2,6) if k < ncases//4 else rng.randrange(2,17)
        radius = rng.uniform(.5,2.)
        h = rng.choice([0.,rng.uniform(-.93,.93),rng.uniform(-.9,.9)])*radius
        if k%9==8:
            h = radius*rng.uniform(1.02,1.7)
        a = sqrt(max(0.,radius**2-h**2))
        left = a + (0 if k%6 in (0,1) else rng.uniform(.1,3.))
        right = a + (0 if k%6 in (0,2) else rng.uniform(.1,3.))
        rot = unit(rng.uniform(-pi,pi))
        p,g = rot*complex(-left,h),rot*complex(right,h)
        scale = radius*rng.choice([.15,.5,1.,2.5])
        steps = [(g-p)/n + scale*complex(rng.gauss(0,1),rng.gauss(0,1))
                 for _ in range(n-1)]
        if n>=4 and k%11==0:
            steps[1] = .5*steps[0]
        if k%13==0:
            steps[-1] = 0j
        steps.append(g-p-sum(steps))
        yield instance('random-'+str(k),p,radius,asymmetric(steps,rng),g)


def check(c, count):
    n = len(c.atoms)
    word = solve(c,count)
    feasible = word is not None
    if c.expected is not None:
        require(c.expected==feasible, "known verdict",feasible)
    count['accepted' if feasible else 'rejected'] += 1
    if feasible:
        replay(c,word,count)
        if c.name.startswith('sharp-'):
            require(len(word)==n+1, "lower bound", word)
            if n==3:
                require(abs(word[0][1]-.5)<EPS, "forced split", word)
                print('sharp-3:',[(i+1, round(f*c.atoms[i].duration,12)) for i,f in word])
    if n <= 6 or c.name in ('sharp-7','sharp-8'):
        plain = unsplit(c,count)
        require(not plain or feasible, "missed an unsplit motion")
        if n<=2:
            require(plain==feasible, "two-command bound")
        if feasible and not plain:
            require(len(word)==n+1, "unexpected run count")
            count['need_split'] += 1
        if c.name.startswith('sharp-'):
            require(not plain, "sharp but permutation passed")
    if n<=5:
        found = continuous_cut_oracle(c,count)
        require(found==feasible, "cut disagreement", found, word)
        count['cut_found'] += found


def main():
    summary = Counter()
    print('seed',SEED)
    for label, group in [('fixed',named_cases()),('lattice',small_lattice()),
                         ('random',random_cases(Random(SEED),1600))]:
        count = Counter()
        for c in group:
            try:
                check(c,count)
            except Exception:
                print('FAIL',c)
                raise
        for key,value in count.items():
            if key in ('intrusion','clock','duration','endpoint'):
                summary[key] = max(summary[key],value)
            elif key=='smallest_dual_gap':
                summary[key] = min(summary.get(key,1e99),value)
            else:
                summary[key] += value
        print(label, dict(sorted(count.items())))
    for key in ('failure_1','failure_2','failure_3','zero_weight','long_turn_passed',
                'reflected','empty_tail','unsplit_found','need_split','clear','touch'):
        require(summary[key]>0, "coverage",key)
    print('PASS',dict(sorted(summary.items())))


if __name__ == '__main__':
    main()
