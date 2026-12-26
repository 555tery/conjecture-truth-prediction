import itertools
import json
import sys

def inv(w):
    return tuple(-a for a in reversed(w))

def reduce(w):
    out = []
    for a in w:
        if out and out[-1] == -a:
            out.pop()
        else:
            out.append(a)
    return tuple(out)

def sub(w, vs):
    return reduce(b for a in w for b in (vs[a-1] if a > 0 else inv(vs[-a-1])))

def at(f, x, y):
    return tuple(sub(w, x+y) for w in f)

def words(k, length):
    level = [()]
    out = list(level)
    for _ in range(length):
        level = [w+(s*a,) for w in level for a in range(1,k+1) for s in (1,-1)
                 if not w or w[-1] != -s*a]
        out.extend(level)
    return out

def synth(d):
    x = tuple((i+1,) for i in range(d))
    y = tuple((i+d+1,) for i in range(d))
    z = tuple((i+2*d+1,) for i in range(d))
    zero = ((),)*d
    all_words = words(2*d, 3)
    pools = [[w for w in all_words if sub(w,x+zero)==t] for t in x]
    stats = dict(d=d, words=len(all_words), pool_sizes=list(map(len,pools)),
                 tested=0,rack=0,action=0,faithful=0,winners=[])
    for f in itertools.product(*pools):
        stats['tested'] += 1
        if at(f,at(f,x,y),z) != at(f,at(f,x,z),at(f,y,z)):
            continue
        stats['rack'] += 1
        for c in range(d):
            def sec(g):
                return tuple(g if i==c else () for i in range(d))
            if at(f,x,y)!=at(f,x,sec(y[c])):
                continue
            g,h=(d+1,),(2*d+1,)
            if at(f,at(f,x,sec(g)),sec(h)) != at(f,x,sec(g+h)):
                continue
            stats['action'] += 1
            obs=at(f,zero,sec(g))
            if not any(o in (g,inv(g)) for o in obs):
                continue
            stats['faithful'] += 1
            stats['winners'].append(dict(f=f,c=c,obs=obs))
    return stats

def perm_group(n):
    P=list(itertools.permutations(range(n)))
    M=[[P.index(tuple(p[q[i]] for i in range(n))) for q in P] for p in P]
    I=[next(j for j in range(len(P)) if M[i][j]==0 and M[j][i]==0) for i in range(len(P))]
    return M,I

def finite_check(winner,n):
    f=winner['f']; c=winner['c']; d=len(f)
    M,I=perm_group(n)
    size=len(M); X=list(itertools.product(range(size),repeat=d))
    def val(w,args):
        t=0
        for a in w:
            t=M[t][args[a-1] if a>0 else I[args[-a-1]]]
        return t
    T=[[X.index(tuple(val(w,x+y) for w in f)) for x in X] for y in X]
    if not all(len(set(t))==len(X) for t in T):
        return dict(ok=False, reason='nonbijective translation')
    # Rack identity checks all triples, and r(x,y)=(y,T[y][x]).
    for x,y,z in itertools.product(range(len(X)),repeat=3):
        if T[z][T[y][x]]!=T[T[z][y]][T[z][x]]:
            return dict(ok=False,reason='rack countermodel', triple=[x,y,z])
    def sec(g):
        return X.index(tuple(g if i==c else 0 for i in range(d)))
    if any(T[y]!=T[sec(label[c])] for y,label in enumerate(X)):
        return dict(ok=False,reason='label countermodel')
    if any([T[sec(h)][i] for i in T[sec(g)]]!=T[sec(M[g][h])]
           for g,h in itertools.product(range(size),repeat=2)):
        return dict(ok=False,reason='action countermodel')
    return dict(ok=len(set(tuple(t) for t in T))==size, group_size=size,
                carrier_size=len(X), translations=len(set(tuple(t) for t in T)),
                rack_triples=len(X)**3)

def lean_word(w):
    args=['a','b','c','d']
    if not w:
        return '1'
    return '('+' * '.join(args[a-1] if a>0 else args[-a-1]+'⁻¹' for a in w)+')'

def emit_lean(winner):
    f=winner['f']; c=winner['c']
    assert len(f)==2
    # All formula-dependent definitions are emitted from the selected AST.
    label='g, 1' if c==0 else '1, g'
    pr='1' if c==0 else '2'
    idx,sgn=next((i, 1 if o==(3,) else -1) for i,o in enumerate(winner['obs']) if o in ((3,),(-3,)))
    obs=str(idx+1)
    observation='g' if sgn==1 else 'g⁻¹'
    return f'''import Mathlib

namespace BlindSynth
variable {{G : Type*}} [Group G]

def F (x y : G × G) : G × G :=
  let (a,b) := x
  let (c,d) := y
  ({lean_word(f[0])}, {lean_word(f[1])})

def sec (g : G) : G × G := ({label})

theorem rack (x y z : G × G) :
    F (F x y) z = F (F x z) (F y z) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨e,f⟩
  apply Prod.ext <;> simp only [F] <;> group

theorem unit (x : G × G) : F x (sec 1) = x := by
  rcases x with ⟨a,b⟩
  simp [F, sec]

theorem label (x y : G × G) : F x y = F x (sec y.{pr}) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [F, sec]

theorem sec_label (g : G) : (sec g).{pr} = g := rfl

theorem action (x : G × G) (g h : G) :
    F (F x (sec g)) (sec h) = F x (sec (g*h)) := by
  rcases x with ⟨a,b⟩
  apply Prod.ext <;> simp only [F, sec] <;> group

theorem witness_observation (g : G) : (F (1,1) (sec g)).{obs} = {observation} := by
  simp [F, sec]

def r (x y : G × G) : (G × G) × (G × G) := (y,F x y)
theorem inverse_action (x : G × G) (g : G) :
    F (F x (sec g)) (sec g⁻¹) = x := by
  rw [action, mul_inv_cancel, unit]

theorem ybe (x y z : G × G) :
    let a := r x y
    let b := r a.2 z
    let c := r a.1 b.1
    let d := r y z
    let e := r x d.1
    let f := r e.2 d.2
    (c.1,c.2,b.2) = (e.1,f.1,f.2) := by
  simp only [r]
  rw [rack]

#print axioms rack
#print axioms action
#print axioms witness_observation
#print axioms ybe
end BlindSynth
'''

def main():
    stats=[synth(d) for d in (1,2)]
    winners=[w for s in stats for w in s['winners']]
    if not winners:
        print(json.dumps(dict(status='UNKNOWN',dimensions=stats),indent=2))
        return
    if '--emit-lean' in sys.argv:
        print(emit_lean(winners[0]),end='')
        return
    checks=[dict(winner=i,models=[finite_check(w,n) for n in (2,3)]) for i,w in enumerate(winners)]
    assert all(m['ok'] for c in checks for m in c['models'])
    print(json.dumps(dict(status='CONDITIONAL',dimensions=stats,finite_checks=checks,
                          selection=0,assumption='opaque exponent-group identity premise',
                          certificate='exact free word reductions; Lean separate'),indent=2))

if __name__=='__main__':
    main()
