// Ground occurrence-level check of changing-requirements.md.
// Run: node changing-requirements-check.js
// No dependencies. Does not test unification or groupoid transport.
function subsets(xs) {
  return Array.from({length: 2 ** xs.length}, (_, i) =>
    xs.filter((_, j) => (i >> j) & 1));
}
function matchings(vs, edges) {
  if (!vs.length) return [[]];
  const [v, ...rest] = vs;
  const out = matchings(rest, edges);
  for (const w of rest)
    if (edges.some(e => e.includes(v) && e.includes(w)))
      for (const m of matchings(rest.filter(x => x !== w), edges))
        out.push([[v, w], ...m]);
  return out;
}
function add(map, key, w) { map.set(key, (map.get(key) || 0) + w); }
function canon(m) {
  return JSON.stringify([...m.entries()].sort((a, b) => a[0] - b[0]));
}
let schedules = 0, cases = 0;
for (const symbols of [[0, 0, 0, 0], [0, 0, 1, 1]]) {
  const signs = [1, -1, 1, -1], V = [0, 1, 2, 3], edges = [];
  for (const i of V)
    for (const j of V)
      if (i < j && symbols[i] === symbols[j] && signs[i] !== signs[j])
        edges.push([i, j]);
  const stages = [];
  for (const B of subsets([...new Set(symbols)])) {
    const A = V.filter(v => B.includes(symbols[v]));
    for (const Q of subsets(A)) stages.push({B, Q});
  }
  const allMasks = Array.from({length: 16}, (_, i) => i);
  const allMatch = new Map(allMasks.map(m =>
    [m, matchings(V.filter(v => (m >> v) & 1), edges)]));
  function rem(m, match) {
    for (const [a, b] of match) m &= ~((1 << a) | (1 << b));
    return m;
  }
  function step(st, stage) {
    const out = new Map();
    for (const [m, w] of st)
      for (const match of allMatch.get(m)) {
        if (!match.every(([a]) => stage.B.includes(symbols[a]))) continue;
        const n = rem(m, match);
        if (stage.Q.some(v => (n >> v) & 1)) continue;
        add(out, n, w);
      }
    return out;
  }
  for (const a of stages) for (const b of stages) for (const c of stages) {
    const S = [a, b, c], Q = new Set(S.flatMap(s => s.Q));
    const k = edges.map(([i, j]) => S.filter((s, h) =>
      s.B.includes(symbols[i]) &&
      !S.slice(0, h).some(t => t.Q.includes(i) || t.Q.includes(j))).length);
    schedules++;
    for (const m of allMasks) {
      const exact = S.reduce(step, new Map([[m, 1]])), norm = new Map();
      for (const match of allMatch.get(m)) {
        const n = rem(m, match);
        if ([...Q].some(v => (n >> v) & 1)) continue;
        const w = match.reduce((p, [i, j]) =>
          p * k[edges.findIndex(e => e.includes(i) && e.includes(j))], 1);
        if (w) add(norm, n, w);
      }
      if (canon(exact) !== canon(norm))
        throw Error(JSON.stringify({symbols, S, m, exact: [...exact], norm: [...norm]}));
      cases++;
    }
  }
}
console.log(JSON.stringify({schedules, cases, failures: 0}));
