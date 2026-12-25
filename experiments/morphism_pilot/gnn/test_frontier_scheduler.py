import threading
import unittest

from frontier_scheduler import (CheckResult, FrontierScheduler, SearchState, compare_matched)


def state(i, priority=None):
    return SearchState(str(i), i, i if priority is None else priority)


class ReverseRanker:
    def score_frontier(self, graphs):
        return [-float(g) for g in graphs], {"model_scored": len(graphs), "cache_hits": 0}


def verifier_factory():
    def verify(s):
        i = s.payload
        children = tuple(state(k) for k in (i*2+1, i*2+2, i//2) if k < 63)
        if i in (27, 38):
            return CheckResult("certified", children, f"certificate-{i}", 1)
        return CheckResult("expanded" if children else "rejected", children, proof_checks=1)
    return verify


class FrontierTests(unittest.TestCase):
    def test_matched_completeness_and_dedup(self):
        a,b = compare_matched(lambda: [state(0), state(0)], verifier_factory,
                              lambda x:x, ReverseRanker, total_workers=2, trace=True)
        self.assertTrue(a.report.complete)
        self.assertTrue(b.report.complete)
        self.assertEqual(a.completed,b.completed)
        self.assertEqual(a.completed,set(str(i) for i in range(63)))
        self.assertEqual(a.report.states_completed,63)
        self.assertEqual(b.report.states_completed,63)
        self.assertEqual(a.report.proof_checks,b.report.proof_checks)
        self.assertEqual(set(a.certificates),set(b.certificates))
        self.assertGreater(a.report.duplicates,0)
        self.assertGreater(b.report.duplicates,0)
        self.assertEqual(a.report.verifier_workers,2)
        self.assertEqual(b.report.verifier_workers,1)
        self.assertEqual(b.report.scorer_workers,1)
        self.assertEqual(len({k for k,_ in b.report.trace}),63)

    def test_async_does_not_wait_for_scorer(self):
        scoring = threading.Event()
        verified = threading.Event()
        def verify(s):
            if s.key=="5":
                if not scoring.wait(3):
                    raise RuntimeError("scorer did not run concurrently")
                verified.set()
            return CheckResult("rejected", proof_checks=1)
        def score_graphs(graphs):
            scoring.set()
            if not verified.wait(3):
                raise RuntimeError("verifier blocked on scorer")
            return [0.]*len(graphs), {}
        scheduler = FrontierScheduler(verify,build_graph=lambda x:x,score_graphs=score_graphs,
                                      total_workers=2,trace=True)
        result = scheduler.run([state(i) for i in range(6)])
        self.assertTrue(result.report.complete)
        self.assertTrue(verified.is_set())
        self.assertGreater(result.report.scorer_batches,0)
        self.assertGreater(result.report.symbolic_dispatches,0)
        self.assertEqual(result.report.scorer_errors,0)
        self.assertEqual(result.report.states_completed,6)

    def test_fifo_fairness_under_adversarial_scores(self):
        def verify(s):
            i = s.payload
            return CheckResult("expanded",(state(i+1000,1e9),)) if i else CheckResult("rejected")
        scheduler=FrontierScheduler(verify,build_graph=lambda x:x,
                                    score_graphs=lambda g:([1e99]*len(g),{}),
                                    fairness_every=3,total_workers=2,trace=True)
        result=scheduler.run([state(0,-1e9),state(1),state(2),state(3)],max_states=6)
        order=[k for k,_ in result.report.trace]
        self.assertIn("0",order[:3])
        self.assertFalse(result.report.complete)
        self.assertEqual(result.report.states_started,6)
        self.assertEqual(result.report.stop_reason,"state-budget")
        self.assertGreater(result.report.fifo_dispatches,0)

    def test_invalid_scorer_does_not_drop_work(self):
        def bad_score(_):
            raise RuntimeError("malformed score model")
        verify=lambda s: CheckResult("rejected")
        scheduler=FrontierScheduler(verify,build_graph=lambda x:x,score_graphs=bad_score,total_workers=2)
        result=scheduler.run([state(i) for i in range(30)])
        self.assertEqual(result.completed,set(str(i) for i in range(30)))
        self.assertTrue(result.report.complete)
        self.assertGreater(result.report.scorer_errors,0)

    def test_unknown_not_certain_and_stop_first(self):
        verify=lambda s: CheckResult("unknown",proof_checks=1)
        r=FrontierScheduler(verify,total_workers=2).run([state(1)])
        self.assertFalse(r.report.complete)
        self.assertEqual(r.report.status_counts,{"unknown":1})
        verify=lambda s: CheckResult("certified",certificate="checked",proof_checks=1)
        r=FrontierScheduler(verify,total_workers=2).run([state(i) for i in range(20)],stop_on_first=True)
        self.assertFalse(r.report.complete)
        self.assertEqual(r.report.stop_reason,"first-certificate")
        self.assertGreaterEqual(r.report.certified,1)
        self.assertIsNotNone(r.report.first_certificate_ms)
        self.assertLessEqual(r.report.states_completed,2)


if __name__=="__main__":
    unittest.main()
