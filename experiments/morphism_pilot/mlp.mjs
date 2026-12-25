
function rng(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), a | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function sigmoid(z) {
  if (z >= 0) return 1 / (1 + Math.exp(-z));
  const e = Math.exp(z);
  return e / (1 + e);
}

function normalized(x, m, s) {
  return Math.max(-8, Math.min(8, (x - m) / s));
}

export function train(rows, {seed = 42, epochs = 12, hidden = 16} = {}) {
  const n = rows.length;
  if (!n || !Number.isInteger(epochs) || epochs < 1 ||
      !Number.isInteger(hidden) || hidden < 1) throw new Error("invalid training configuration");
  const d = rows[0].features.length;
  if (!d) throw new Error("empty feature vector");
  const mean = new Float64Array(d), m2 = new Float64Array(d);
  let positives = 0;
  for (let i = 0; i < n; i++) {
    const {features, label} = rows[i];
    if (features.length !== d || (label !== 0 && label !== 1))
      throw new Error("invalid row");
    positives += label;
    for (let j = 0; j < d; j++) {
      const v = features[j];
      if (!Number.isFinite(v)) throw new Error("non-finite feature");
      const delta = v - mean[j];
      mean[j] += delta / (i + 1);
      m2[j] += delta * (v - mean[j]);
    }
  }
  const scale = Array.from(m2, v => Math.max(Math.sqrt(Math.max(0, v / n)), 1e-8));
  const base = {version: 1, kind: "mlp", input: d, hidden,
    mean: Array.from(mean), scale, score: "class-balanced-ranking"};
  if (positives === 0 || positives === n)
    return {...base, constant: (positives + 0.5) / (n + 1)};

  const x = new Float64Array(n * d), y = new Uint8Array(n), order = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    order[i] = i;
    y[i] = rows[i].label;
    for (let j = 0; j < d; j++)
      x[i*d + j] = normalized(rows[i].features[j], mean[j], scale[j]);
  }
  const random = rng(seed), stride = d + 1;
  const output = hidden * stride, size = output + hidden + 1;
  const p = new Float64Array(size), grad = new Float64Array(size);
  const a = new Float64Array(size), b = new Float64Array(size);
  const activation = new Float64Array(hidden);
  const s1 = Math.sqrt(6 / (d + hidden)), s2 = Math.sqrt(6 / (hidden + 1));
  for (let k = 0; k < hidden; k++) {
    for (let j = 0; j < d; j++) p[k*stride+j] = (2*random()-1)*s1;
    p[k*stride+d] = (2*random()-1)*0.1;
    p[output+k] = (2*random()-1)*s2;
  }
  const classWeights = [n/(2*(n-positives)), n/(2*positives)];
  const batch = 128, lr = 0.015;
  let decay1 = 1, decay2 = 1;
  for (let epoch = 0; epoch < epochs; epoch++) {
    for (let i = n - 1; i > 0; i--) {
      const j = Math.floor(random()*(i+1));
      const tmp = order[i]; order[i] = order[j]; order[j] = tmp;
    }
    for (let start = 0; start < n; start += batch) {
      grad.fill(0);
      const end = Math.min(start + batch, n);
      let totalWeight = 0;
      for (let t = start; t < end; t++) {
        const i = order[t], pos = i*d;
        let z = p[output+hidden];
        for (let k = 0; k < hidden; k++) {
          const off = k*stride;
          let h = p[off+d];
          for (let j = 0; j < d; j++) h += p[off+j]*x[pos+j];
          activation[k] = Math.max(0, h);
          z += activation[k]*p[output+k];
        }
        const weight = classWeights[y[i]];
        totalWeight += weight;
        const dz = weight*(sigmoid(z)-y[i]);
        grad[output+hidden] += dz;
        for (let k = 0; k < hidden; k++) {
          grad[output+k] += dz*activation[k];
          if (activation[k] === 0) continue;
          const dh = dz*p[output+k], off = k*stride;
          grad[off+d] += dh;
          for (let j = 0; j < d; j++) grad[off+j] += dh*x[pos+j];
        }
      }
      decay1 *= 0.9; decay2 *= 0.999;
      const factor = lr*Math.sqrt(1-decay2)/(1-decay1);
      for (let q = 0; q < size; q++) {
        const g = grad[q]/totalWeight;
        a[q] = 0.9*a[q] + 0.1*g;
        b[q] = 0.999*b[q] + 0.001*g*g;
        p[q] -= factor*a[q]/(Math.sqrt(b[q]) + 1e-8);
      }
    }
  }
  return {...base, parameters: Array.from(p)};
}

export function predict(model, features) {
  if (features.length !== model.input || !features.every(Number.isFinite))
    throw new Error("invalid feature vector");
  if (model.constant !== undefined) return model.constant;
  const {input: d, hidden, mean, scale, parameters: p} = model;
  const x = Array.from(features, (v,j) => normalized(v, mean[j], scale[j]));
  const stride = d + 1, output = hidden*stride;
  let z = p[output+hidden];
  for (let k = 0; k < hidden; k++) {
    const off = k*stride;
    let h = p[off+d];
    for (let j = 0; j < d; j++) h += p[off+j]*x[j];
    z += Math.max(0,h)*p[output+k];
  }
  return sigmoid(z);
}

