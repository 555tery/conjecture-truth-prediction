import unittest,itertools
import numpy as np
from post_gac_residual import post_gac_features,frontier_arrays,fit,predict,evaluate

class TestResidual(unittest.TestCase):
 def test_relabel(self):
  # Arc-consistent unequal domains and disjointness. Rename variables and colors independently.
  d=(0b0111,0b1101,0b1110);p=(0b1111,0b1111,0b1111)
  r=np.array([v for v in itertools.product(range(4),repeat=2)if v[0]!=v[1]])
  t=[((0,1),r),((1,2),r),((0,2),r)]
  x,s=post_gac_features(d,t,p)
  vp=(2,0,1);cp=(2,3,1,0)
  def mask(v):return sum(1<<cp[k]for k in range(4)if v>>k&1)
  dd=[0]*3;pp=[0]*3
  for i,j in enumerate(vp):dd[j]=mask(d[i]);pp[j]=mask(p[i])
  tt=[(tuple(vp[i]for i in scope),np.array([[cp[c]for c in row]for row in rows]))for scope,rows in t]
  xx,ss=post_gac_features(dd,tt,pp)
  np.testing.assert_allclose(x,xx,atol=1e-12);self.assertAlmostEqual(s,ss)
 def test_filter_and_complete(self):
  with self.assertRaises(ValueError):post_gac_features((1,1),[((0,1),np.array([[0,1],[1,0]]))])
  with self.assertRaises(ValueError):frontier_arrays([dict(completeSurvivorObserved=False,children=[])])
 def test_cost_order(self):
  gs=[]
  for i in range(10):
   cs=[dict(id=f'{i}-{j}',candidate=j,h=int(j>0),c=[2,10,1][j],priority=0.,features=[j,1.])for j in range(3)]
   gs.append(dict(id=str(i),presentation=str(i),completeSurvivorObserved=True,children=cs))
  d=frontier_arrays(gs);self.assertEqual(evaluate(d,d['base'])['totalWork'],120)
  model=fit(d,steps=200);self.assertEqual(evaluate(d,predict(d,model))['totalWork'],10)

if __name__=='__main__':unittest.main()
