function symmetricGroup3() {
  const permutations = [];
  for (let a = 0; a < 3; a++) {
    for (let b = 0; b < 3; b++) {
      if (a !== b) permutations.push([a, b, 3 - a - b]);
    }
  }
  const key = p => p.join(",");
  const index = new Map(permutations.map((p, i) => [key(p), i]));
  const multiply = permutations.map(p => permutations.map(q =>
    index.get(key(q.map(v => p[v])))
  ));
  const identity = index.get("0,1,2");
  return {
    multiply,
    identity,
    inverse: multiply.map(row => row.indexOf(identity)),
    generators: [index.get("1,0,2"), index.get("1,2,0")]
  };
}

function dihedralGroup8() {
  const multiply = Array.from({length: 8}, (_, a) =>
    Array.from({length: 8}, (_, b) => {
      const r = a % 4, q = a >> 2, s = b % 4, t = b >> 2;
      return (r + (q ? -s : s) + 4) % 4 + 4 * (q ^ t);
    })
  );
  return {multiply, identity: 0, inverse: multiply.map(row => row.indexOf(0)), generators: [1, 4]};
}

function wordsThrough(length) {
  const words = [[]];
  let frontier = [[]];
  for (let depth = 1; depth <= length; depth++) {
    const next = [];
    for (const word of frontier) {
      for (let letter = 0; letter < 8; letter++) {
        if (word.at(-1) !== (letter ^ 1)) next.push([...word, letter]);
      }
    }
    words.push(...next);
    frontier = next;
  }
  return words;
}

function evaluate(word, group, values) {
  return word.reduce((result, letter) => {
    const value = values[letter >> 1];
    return group.multiply[result][letter & 1 ? group.inverse[value] : value];
  }, group.identity);
}

function rackTable(word, group) {
  const size = group.multiply.length;
  return Array.from({length: 2 * size}, (_, a) =>
    Array.from({length: 2 * size}, (_, b) =>
      (b >= size ? size : 0) + evaluate(word, group, [
        group.generators[a >= size ? 1 : 0],
        group.generators[b >= size ? 1 : 0],
        a % size,
        b % size
      ])
    )
  );
}

function isRack(table) {
  const n = table.length;
  for (let a = 0; a < n; a++) {
    if (new Set(table[a]).size !== n) return false;
    for (let b = 0; b < n; b++) {
      for (let c = 0; c < n; c++) {
        if (table[a][table[b][c]] !== table[table[a][b]][table[a][c]]) return false;
      }
    }
  }
  return true;
}

function generatedWithInnerGroupOrder(table, group) {
  const n = table.length;
  const marked = [group.identity, n / 2 + group.identity];
  const orbit = new Set(marked);
  const frontier = [...marked];
  while (frontier.length) {
    const a = frontier.pop();
    for (const x of orbit) {
      for (const z of [table[a][x], table[x][a]]) {
        if (!orbit.has(z)) {
          orbit.add(z);
          frontier.push(z);
        }
      }
    }
  }
  if (orbit.size !== n) return false;

  const identity = Array.from({length: n}, (_, i) => i);
  const innerGroup = [identity];
  const seen = new Set([identity.join(",")]);
  for (let i = 0; i < innerGroup.length; i++) {
    for (const translation of table) {
      const product = innerGroup[i].map(v => translation[v]);
      const key = product.join(",");
      if (seen.has(key)) continue;
      seen.add(key);
      innerGroup.push(product);
      if (innerGroup.length > group.multiply.length) return false;
    }
  }
  return innerGroup.length === group.multiply.length;
}

function satisfiesSeed(word, group) {
  return group.generators.every(s =>
    group.generators.every(t =>
      group.multiply.every((_, h) =>
        evaluate(word, group, [s, t, group.identity, h]) === group.multiply[s][h]
      )
    )
  );
}

const groups = [symmetricGroup3(), dihedralGroup8()];
const words = wordsThrough(4);
const racks = words.filter(word => groups.every(group => isRack(rackTable(word, group))));
const generated = racks.filter(word =>
  groups.every(group => generatedWithInnerGroupOrder(rackTable(word, group), group))
);
const seeds = words.filter(word => groups.every(group => satisfiesSeed(word, group)));
const names = ["s", "s^-1", "t", "t^-1", "g", "g^-1", "h", "h^-1"];
const format = word => word.map(letter => names[letter]).join(" ");
const result = {
  all: words.length,
  rack: racks.length,
  generated: generated.map(format),
  seed: seeds.length,
  seedRack: seeds.filter(word => groups.every(group => isRack(rackTable(word, group)))).map(format)
};
if (result.all !== 3201 || result.rack !== 107 || result.generated.length !== 4 ||
    result.seed !== 26 || result.seedRack.join() !== "g s g^-1 h") {
  throw new Error("Unexpected enumeration result");
}
console.log(JSON.stringify(result, null, 2));
