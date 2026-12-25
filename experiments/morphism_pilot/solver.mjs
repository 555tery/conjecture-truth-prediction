const v = i => ({ variable: i });
const app = (symbol, ...args) => ({ symbol, args });

function reduce(word, abelian = false) {
  if (abelian) {
    const counts = new Map();
    for (const x of word) counts.set(Math.abs(x), (counts.get(Math.abs(x)) || 0) + Math.sign(x));
    return [...counts.entries()].sort(([a], [b]) => a - b)
      .flatMap(([x, n]) => Array(Math.abs(n)).fill(Math.sign(n) * x));
  }
  const stack = [];
  for (const x of word) {
    if (stack.at(-1) === -x) stack.pop();
    else stack.push(x);
  }
  return stack;
}

function inverse(word) {
  return [...word].reverse().map(x => -x);
}

function equal(a, b) {
  return a.length === b.length && a.every((x, i) => x === b[i]);
}

function words(arity, maxLength, abelian = false) {
  const result = new Map();
  function visit(word) {
    const normal = reduce(word, abelian);
    const support = new Set(normal.map(Math.abs));
    if (support.size === arity) result.set(normal.join(","), normal);
    if (word.length === maxLength) return;
    for (let i = 1; i <= arity; i++) {
      for (const x of [i, -i]) {
        if (word.at(-1) !== -x) visit([...word, x]);
      }
    }
  }
  visit([]);
  return [...result.values()].sort((a, b) => a.length - b.length || a.join(",").localeCompare(b.join(",")));
}

function symbols(term) {
  return "variable" in term ? [] : [term.symbol, ...term.args.flatMap(symbols)];
}

function translate(term, mapping, abelian) {
  if ("variable" in term) return [term.variable + 1];
  const children = term.args.map(t => translate(t, mapping, abelian));
  return reduce(mapping[term.symbol].flatMap(x => x > 0 ? children[x - 1] : inverse(children[-x - 1])), abelian);
}

function validate(theory) {
  const arities = new Map(theory.signature.map(s => [s.name, s.arity]));
  if (arities.size !== theory.signature.length) throw new Error("Duplicate symbol");
  for (const arity of arities.values()) {
    if (!Number.isInteger(arity) || arity < 1) throw new Error("Only positive arities are supported");
  }
  function check(term, variables) {
    if ("variable" in term) {
      if (!Number.isInteger(term.variable) || term.variable < 0 || term.variable >= variables) throw new Error("Invalid variable");
    } else {
      if (arities.get(term.symbol) !== term.args.length) throw new Error("Invalid application");
      term.args.forEach(t => check(t, variables));
    }
  }
  for (const axiom of theory.axioms) {
    if (!Number.isInteger(axiom.variables) || axiom.variables < 1) throw new Error("Invalid variable count");
    check(axiom.left, axiom.variables);
    check(axiom.right, axiom.variables);
  }
}

function solve(theory, { maxLength = 3, abelian = false, ordering = "mrv", fixed = {}, score = null, firstOnly = false } = {}) {
  validate(theory);
  if (!Number.isInteger(maxLength) || maxLength < 1) throw new Error("Invalid length bound");
  if (!["lex", "mrv"].includes(ordering)) throw new Error("Invalid ordering");
  const domains = Object.fromEntries(theory.signature.map(s => [s.name, words(s.arity, maxLength, abelian)]));
  for (const [name, word] of Object.entries(fixed)) {
    if (!Object.hasOwn(domains, name) || !domains[name].some(x => equal(x, word))) throw new Error("Fixed value outside grammar");
    domains[name] = [word];
  }
  const constraints = theory.axioms.map(axiom => ({
    ...axiom, refs: [...new Set([...symbols(axiom.left), ...symbols(axiom.right)])]
  }));
  const mapping = Object.create(null);
  const solutions = [];
  const states = [];
  const stats = { nodes: 0, rejected: 0, checks: 0, leaves: 0 };
  function visit(pending, remaining) {
    stats.nodes++;
    const state = { mapping: { ...mapping }, exists: false };
    states.push(state);
    const next = [];
    for (const axiom of pending) {
      if (!axiom.refs.every(s => Object.hasOwn(mapping, s))) {
        next.push(axiom);
        continue;
      }
      stats.checks++;
      const left = translate(axiom.left, mapping, abelian);
      const right = translate(axiom.right, mapping, abelian);
      if (!equal(left, right)) {
        stats.rejected++;
        state.counterexample = { axiom: axiom.name, left, right };
        return false;
      }
    }
    if (!remaining.length) {
      stats.leaves++;
      state.exists = true;
      solutions.push({ ...mapping });
      return true;
    }
    const ordered = [...remaining].sort((a, b) => {
      if (ordering === "lex") return a.localeCompare(b);
      const degree = s => next.filter(c => c.refs.includes(s)).length;
      return domains[a].length - domains[b].length || degree(b) - degree(a) || a.localeCompare(b);
    });
    const name = ordered[0];
    let candidates = domains[name];
    if (score) candidates = candidates.map(word => {
      const priority = score({ ...mapping, [name]: word });
      if (!Number.isFinite(priority)) throw new Error("Non-finite priority");
      return { word, priority };
    }).sort((a, b) => b.priority - a.priority).map(x => x.word);
    for (const word of candidates) {
      mapping[name] = word;
      if (visit(next, ordered.slice(1))) state.exists = true;
      delete mapping[name];
      if (firstOnly && state.exists) break;
    }
    return state.exists;
  }
  const exists = visit(constraints, theory.signature.map(s => s.name));
  return { exists, complete: !firstOnly || !exists, solutions, states, stats, domainSizes: Object.fromEntries(Object.entries(domains).map(([s, d]) => [s, d.length])) };
}

const x = v(0), y = v(1), z = v(2);
const f = (a, b) => app("act", a, b);
const g = (a, b) => app("undo", a, b);
const rack = {
  signature: [{ name: "act", arity: 2 }, { name: "undo", arity: 2 }],
  axioms: [
    { name: "left_inverse", variables: 2, left: g(x, f(x, y)), right: y },
    { name: "right_inverse", variables: 2, left: f(x, g(x, y)), right: y },
    { name: "self_distributive", variables: 3, left: f(x, f(y, z)), right: f(f(x, y), f(x, z)) }
  ]
};
const quandle = { ...rack, axioms: [...rack.axioms, { name: "idempotent", variables: 1, left: f(x, x), right: x }] };
const m = (a, b) => app("combine", a, b);
const semigroup = {
  signature: [{ name: "combine", arity: 2 }],
  axioms: [{ name: "associative", variables: 3, left: m(m(x, y), z), right: m(x, m(y, z)) }]
};
const commutativeSemigroup = {
  ...semigroup, axioms: [...semigroup.axioms, { name: "commutative", variables: 2, left: m(x, y), right: m(y, x) }]
};

function demo() {
  return [
    ["rack/group", rack, false],
    ["quandle/group", quandle, false],
    ["semigroup/group", semigroup, false],
    ["commutative semigroup/group", commutativeSemigroup, false],
    ["commutative semigroup/abelian group", commutativeSemigroup, true]
  ].map(([name, theory, abelian]) => {
    const { exists, solutions, stats, domainSizes, states } = solve(theory, { abelian });
    return { name, exists, solutions, stats, domainSizes, positiveStates: states.filter(s => s.exists).length, negativeStates: states.filter(s => !s.exists).length };
  });
}

export { v, app, reduce, words, translate, solve, rack, quandle, semigroup, commutativeSemigroup, demo };
