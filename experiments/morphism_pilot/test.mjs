import assert from "node:assert/strict";
import { v, app, reduce, words, translate, solve, rack, quandle, semigroup, commutativeSemigroup, demo } from "./solver.mjs";

const canonical = solutions => solutions.map(m => JSON.stringify(Object.entries(m).sort())).sort();

function exhaustive(theory, maxLength, abelian) {
  const solutions = [];
  const mapping = {};
  function visit(i) {
    if (i === theory.signature.length) {
      if (theory.axioms.every(a => JSON.stringify(translate(a.left, mapping, abelian)) === JSON.stringify(translate(a.right, mapping, abelian)))) solutions.push({ ...mapping });
      return;
    }
    const s = theory.signature[i];
    for (const word of words(s.arity, maxLength, abelian)) {
      mapping[s.name] = word;
      visit(i + 1);
    }
  }
  visit(0);
  return solutions;
}

assert.deepEqual(reduce([1, 2, -2, -1]), []);
assert.deepEqual(reduce([1, 2, -1], true), [2]);
assert.equal(words(2, 3).length, 40);
assert.equal(words(2, 3, true).length, 12);

for (const theory of [rack, quandle, semigroup, commutativeSemigroup]) {
  for (const abelian of [false, true]) {
    const reference = canonical(exhaustive(theory, 3, abelian));
    for (const ordering of ["lex", "mrv"]) {
      const result = solve(theory, { abelian, ordering, score: m => Object.values(m).reduce((s, t) => s - t.length, 0) });
      assert.deepEqual(canonical(result.solutions), reference);
      assert.equal(result.exists, reference.length > 0);
      assert.equal(result.states[0].exists, result.exists);
      for (const state of result.states) {
        const expected = result.solutions.some(solution => Object.entries(state.mapping).every(([k, w]) => JSON.stringify(solution[k]) === JSON.stringify(w)));
        assert.equal(state.exists, expected);
      }
    }
  }
}

const r = solve(rack);
const first = solve(rack, { firstOnly: true });
assert.equal(first.complete, false);
assert.equal(first.solutions.length, 1);
assert.ok(canonical(r.solutions).includes(canonical(first.solutions)[0]));
assert.ok(first.stats.nodes < r.stats.nodes);
for (const state of first.states) {
  const expected = r.solutions.some(solution => Object.entries(state.mapping).every(([k,w]) => JSON.stringify(solution[k]) === JSON.stringify(w)));
  assert.equal(state.exists,expected);
}
const absent = solve(commutativeSemigroup, { firstOnly: true });
assert.equal(absent.complete, true);
assert.equal(absent.exists, false);
assert.equal(r.solutions.length, 3);
assert.ok(r.solutions.some(s => JSON.stringify(s.act) === "[1,2,-1]" && JSON.stringify(s.undo) === "[-1,2,1]"));
assert.equal(solve(rack, { fixed: { act: [1,2,-1] } }).solutions.length, 1);
assert.equal(solve(rack, { fixed: { act: [1,2] } }).exists, false);
assert.throws(() => solve(rack, { fixed: { act: [1] } }), /outside grammar/);
assert.equal(solve(commutativeSemigroup).exists, false);
assert.equal(solve(commutativeSemigroup, { abelian: true }).solutions.length, 1);

const names = { act: "p", undo: "q" };
function rename(t) {
  return "variable" in t ? v(t.variable) : app(names[t.symbol], ...t.args.map(rename));
}
const renamed = {
  signature: rack.signature.map(s => ({ ...s, name: names[s.name] })).reverse(),
  axioms: rack.axioms.map(a => ({ ...a, left: rename(a.left), right: rename(a.right) })).reverse()
};
assert.deepEqual(canonical(solve(renamed).solutions.map(s => ({ act: s.p, undo: s.q }))), canonical(r.solutions));
assert.throws(() => solve({signature: [], axioms: [{name:"bad", variables:1, left: v(2), right: v(0)}]}), /Invalid variable/);
console.log("All tests passed: exhaustive comparison, scalar ordering, exact partial-state labels, renaming and controls.");
console.log(JSON.stringify(demo(), null, 2));
