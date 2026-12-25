import numpy as np
import torch
import shared_gnn as m


def terminal_check():
    g={"schema":"lean-obligation-initial-state-v2","nodes":[{"tag":"obligationState","role":"shared"}],"edges":[],"root":0,"rootIds":[]}
    x=m.mk_graph(g)
    model=m.Encoder()
    z,h=model([x,x])
    assert z.shape==(2,m.LATENT) and torch.allclose(z[0],z[1])
    (1-(h[0]*torch.from_numpy(x[1])).sum()).backward()
    assert all(torch.isfinite(p.grad).all() for p in model.parameters() if p.grad is not None)
    assert abs(float(m.contrast(z,z,torch.ones((2,2),dtype=torch.bool))))<1e-6


def permutation_check():
    nodes=[{"tag":"obligationState","role":"shared"},{"tag":"expressionRoot","role":"goal","position":0},{"tag":"sort","role":"goal"}]
    edges=[{"a":0,"b":1,"kind":"goalRoot","index":0},{"a":1,"b":2,"kind":"rootExpr"}]
    g={"schema":"lean-obligation-initial-state-v2","nodes":nodes,"edges":edges,"root":0,"rootIds":[1]}
    q=[2,0,1]
    inverse={a:i for i,a in enumerate(q)}
    gg=dict(g,nodes=[nodes[i] for i in q],edges=[dict(e,a=inverse[e["a"]],b=inverse[e["b"]]) for e in edges],root=inverse[0],rootIds=[inverse[1]])
    x,y=m.mk_graph(g),m.mk_graph(gg)
    assert np.array_equal(x[1],y[1])
    z,_=m.Encoder()([x,y])
    assert torch.allclose(z[0],z[1],atol=1e-6)


def metric_check():
    r=[{"kind":"x"},{"kind":"x"}]
    a=np.zeros((2,3))
    s=m.scores(a,a,r,[0,1],None)
    assert s["top1"]==.5 and s["mrr"]==.75 and s["queries"]==4


if __name__=="__main__":
    torch.set_num_threads(1)
    torch.manual_seed(17)
    terminal_check()
    permutation_check()
    metric_check()
    print("Shared encoder invariants passed (synthetic unit tests only).")
