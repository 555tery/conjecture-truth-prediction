import unittest
from diverse_dynamic_blind import plan,check_specs,witness_audit,summarize,BASELINES,REPEATS,bootstrap_delta
from native_exact_solver import exact_search

class TestBlindBookkeeping(unittest.TestCase):
 def synthetic_specs(self):
  # Invented finite fixture, not a heldout dataset. Gold counts only test wrapper isolation.
  return [dict(id=f'fixture-{i:02}',split='test',domainSizes=[2,2],tables=[dict(scope=[0,1],allowedRows=[[0,1],[1,0]])],fullSolutions=2)for i in range(64)]
 def test_no_gold_in_native_spec(self):
  s,t=check_specs(self.synthetic_specs());self.assertEqual(len(s),64);self.assertEqual(set(s['fixture-00']),{'id','domainSizes','tables'})
  for k in BASELINES:
   x=exact_search(s['fixture-00'],k);self.assertTrue(witness_audit(s['fixture-00'],x,t['fixture-00']))
 def test_fixed_complete_plan(self):
  models={(f'v{j}',s):{}for j in range(7)for s in (17,71,271)};ids=[x['id']for x in self.synthetic_specs()]
  p=plan(models,ids);self.assertEqual(p,plan(models,ids));self.assertEqual(len(p),3)
  for r in p:self.assertEqual(len(set(r['methods'])),46);self.assertEqual(set(r['rootOrder']),set(ids));self.assertEqual(len(r['rootOrder']),64)
 def test_bad_witness_reject(self):
  s,t=check_specs(self.synthetic_specs());self.assertRaises(AssertionError,witness_audit,s['fixture-00'],{'h':1,'witness':[0,0]},1)
 def test_aggregation_fixture(self):
  runs={m:[]for m in (*BASELINES,'demo/full')}
  for m in runs:
   for j in range(REPEATS):
    row=dict(id='fixture',work=3 if m=='demo/full'else 4,h=1,witness=[0,1],nativeCounts={'gacCalls':2},callbackCounts={},outerWallSeconds=.1 if m=='demo/full'else .2)
    runs[m].append(dict(rows=[row],totals={'outerWallSeconds':row['outerWallSeconds']}))
  a=summarize(runs);self.assertEqual(a['demo/full']['vs_scalar']['work']['totalDelta'],-1);self.assertEqual(a['demo/full']['verifiedPositiveRoots'],1)
if __name__=='__main__':unittest.main()
