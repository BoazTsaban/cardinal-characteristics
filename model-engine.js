const definitions = [
  ['addM', 'min', 'b', 'covM'],
  ['cofM', 'max', 'd', 'nonM'],
  ['min_e_addM', 'min', 'e', 'addM'],
  ['max_s_covM', 'max', 's', 'covM'],
  ['max_s_b', 'max', 's', 'b'],
  ['min_r_nonM', 'min', 'r', 'nonM'],
  ['min_b_nonN', 'min', 'b', 'nonN'],
];

const definedNodes = new Set(definitions.map(([id]) => id));
const mstSource = 'Machura–Shelah–Tsaban, Corollaries 2.3 and 2.13';
const mstUrl = 'https://shelah.logic.at/files/94558/1032.pdf';
const cutSource = 'AllResultsV3, Thick pseudointersections, basic bounds';
const cutUrl = 'https://drive.google.com/file/d/10lp_CgoZ7bITLzCZ7Fa2dIygSsUENQLl/view';
const smallMadSource = 'Pelayo-Gómez, Theorem 1.1 and Corollary 1.2';
const smallMadUrl = 'https://arxiv.org/abs/2610.00639';

export function independentNodes(nodes) {
  return nodes.filter(({ id }) => id !== 'aleph1' && !definedNodes.has(id));
}

function inequality(left, right, strict = false) {
  return { left, right, strict };
}

function equality(left, right) {
  return [inequality(left, right), inequality(right, left)];
}

function negate({ left, right, strict }) {
  return inequality(right, left, !strict);
}

function isIndex(value) {
  return Number.isSafeInteger(value) && value >= 1;
}

function valueLabel(value, mode) {
  return mode === 'relative' && value !== 1 ? `rank ${value}` : `ℵ${String(value).replace(/\d/g, digit => '₀₁₂₃₄₅₆₇₈₉'[digit])}`;
}

function deriveValues(input, activeDefinitions) {
  const values = { aleph1: 1, ...input };
  for (const [id, op, left, right] of activeDefinitions) {
    if (values[left] !== undefined && values[right] !== undefined) {
      values[id] = Math[op](values[left], values[right]);
    }
  }
  return values;
}

function makeRules(nodes, relations) {
  const ids = new Set(nodes.map(({ id }) => id));
  const labels = new Map(nodes.map(({ id, symbol, name }) => [id, symbol || name || id]));
  const activeDefinitions = definitions.filter(([id, , left, right]) => [id, left, right].every(key => ids.has(key)));
  const rules = [];
  const addRule = (title, alternatives, source, url, from, to) => {
    if (alternatives.flat().every(({ left, right }) =>
      [left, right].every(operand => typeof operand === 'number' || ids.has(operand)))) {
      rules.push({ title, alternatives, source, url, from, to });
    }
  };

  for (const key of ids) {
    if (key !== 'aleph1') addRule(`ℵ₁ ≤ ${labels.get(key)}`, [[inequality(1, key)]]);
    if (key !== 'c') addRule(`${labels.get(key)} ≤ 𝔠`, [[inequality(key, 'c')]]);
  }
  addRule('The first uncountable cardinal is ℵ₁', [equality('aleph1', 1)]);
  addRule('𝔭 = 𝔱', [equality('p', 't')], 'Malliaris–Shelah, Theorem 14.16', 'https://doi.org/10.1090/jams830');

  for (const [key, relation] of Object.entries(relations)) {
    if (relation.status !== 'proved' && relation.status !== 'zfc') continue;
    const [from, to] = key.split(':');
    addRule(`${labels.get(from)} ≤ ${labels.get(to)}`, [[inequality(from, to)]], relation.source, relation.url, from, to);
  }

  for (const [id, op, left, right] of activeDefinitions) {
    const entry = nodes.find(node => node.id === id);
    const title = `${labels.get(id)} = ${op}{${labels.get(left)}, ${labels.get(right)}}`;
    const bound = op === 'min' ? [inequality(id, left), inequality(id, right)] : [inequality(left, id), inequality(right, id)];
    const alternatives = op === 'min'
      ? [inequality(left, id), inequality(right, id)]
      : [inequality(id, left), inequality(id, right)];
    addRule(title, alternatives.map(edge => [...bound, edge]), entry?.source, entry?.url);
  }

  addRule('Aubrey’s inequality  min{𝔡, 𝔲} ≤ 𝔯', [[inequality('d', 'r')], [inequality('u', 'r')]],
    'Jason Aubrey, Combinatorics for the dominating and unsplitting numbers (2004)', 'https://doi.org/10.2178/jsl/1082418539');
  addRule('If 𝔭 = ℵ₁, then 𝔡* = 𝔡', [[inequality(1, 'p', true)], equality('dstar', 'd')], cutSource, cutUrl);
  addRule('If 𝔡 ≤ ℵ₂, then 𝔡* = 𝔡', [[inequality(2, 'd', true)], equality('dstar', 'd')], cutSource, cutUrl);
  addRule('If 𝔡 ≤ ℵ₂, then 𝔩𝔯 = 𝔩𝔵 = 𝔡', [[inequality(2, 'd', true)],
    [...equality('lr', 'd'), ...equality('lx', 'd')]], mstSource, mstUrl);
  addRule('If 𝔠 ≤ ℵ₂, then 𝔞 ≤ 𝔡', [[inequality(2, 'c', true)], [inequality('a', 'd')]], smallMadSource, smallMadUrl);
  addRule('If 𝔡 = ℵ₁, then 𝔞 = ℵ₁', [[inequality(1, 'd', true)], equality('a', 1)], smallMadSource, smallMadUrl);

  return { ids, labels, activeDefinitions, rules };
}

// Every edge encodes right ≥ left + offset. Fixed numerals are anchored at
// their actual ℵ index, so a strict chain also respects gaps between anchors.
function propagate(ids, constraints) {
  const domains = new Map([...ids].map(id => [id, { min: 1, max: Infinity }]));
  for (const { left, right } of constraints) {
    for (const term of [left, right]) {
      if (typeof term === 'number' && !domains.has(term)) domains.set(term, { min: term, max: term });
    }
  }

  for (let pass = 0; pass < domains.size; pass += 1) {
    let changed = false;
    for (const { left, right, strict } of constraints) {
      const low = domains.get(left);
      const high = domains.get(right);
      const offset = Number(strict);
      const nextMin = low.min + offset;
      const nextMax = high.max - offset;
      if (nextMin > high.max || nextMax < low.min) return null;
      if (nextMin > high.min) {
        high.min = nextMin;
        changed = true;
      }
      if (nextMax < low.max) {
        low.max = nextMax;
        changed = true;
      }
    }
    if (!changed) return domains;
  }
  return null;
}

function domainFor(domains, term) {
  return typeof term === 'number' ? { min: term, max: term } : domains.get(term);
}

function constraintState(domains, { left, right, strict }) {
  const low = domainFor(domains, left);
  const high = domainFor(domains, right);
  const offset = Number(strict);
  if (low.min + offset > high.max) return -1;
  if (low.max + offset <= high.min || (left === right && !strict)) return 1;
  return 0;
}

function alternativeState(domains, alternative) {
  let entailed = true;
  for (const constraint of alternative) {
    const state = constraintState(domains, constraint);
    if (state === -1) return -1;
    if (state === 0) entailed = false;
  }
  return entailed ? 1 : 0;
}

function compileRules(rules) {
  const fixed = [];
  const alternatives = [];
  for (const { alternatives: clauses } of rules) {
    if (clauses.length === 1) {
      fixed.push(...clauses[0]);
    } else {
      // Factor out constraints that occur in all alternatives.
      const common = clauses[0].filter(edge => clauses.every(clause => clause.includes(edge)));
      fixed.push(...common);
      alternatives.push(clauses.map(clause => clause.filter(edge => !common.includes(edge))));
    }
  }
  return { fixed, alternatives };
}

function solve(ids, constraints, groups) {
  const domains = propagate(ids, constraints);
  if (!domains) return null;
  const remaining = [];
  let selected;
  let selectedIndex;

  for (const group of groups) {
    const possibilities = [];
    let satisfied = false;
    for (const option of group) {
      const state = alternativeState(domains, option);
      if (state === 1) {
        satisfied = true;
        break;
      }
      if (state === 0) possibilities.push(option);
    }
    if (satisfied) continue;
    if (possibilities.length === 0) return null;
    if (!selected || possibilities.length < selected.length) {
      selected = possibilities;
      selectedIndex = remaining.length;
    }
    remaining.push(possibilities);
  }
  if (!selected) return domains;
  remaining.splice(selectedIndex, 1);
  for (const option of selected) {
    const answer = solve(ids, [...constraints, ...option], remaining);
    if (answer) return answer;
  }
  return null;
}

function queryConstraints(input, mode) {
  if (mode === 'exact') {
    return Object.entries(input).flatMap(([id, value]) => equality(id, value));
  }

  const groups = new Map();
  for (const [id, rank] of Object.entries(input)) {
    if (!groups.has(rank)) groups.set(rank, []);
    groups.get(rank).push(id);
  }
  const constraints = [];
  let prior;
  for (const rank of [...groups.keys()].sort((left, right) => left - right)) {
    const [head, ...others] = groups.get(rank);
    if (prior) constraints.push(inequality(prior, head, true));
    for (const id of others) constraints.push(...equality(head, id));
    prior = head;
  }
  return constraints;
}

function explainConflicts(context, values, mode) {
  const conflicts = [];
  const domain = new Map(Object.entries(values).map(([id, value]) => [id, { min: value, max: value }]));
  for (const rule of context.rules) {
    // Relative ranks ≥ 2 do not fix the actual ℵ index. Only rank 1 is ℵ₁.
    const alternatives = rule.alternatives.map(alternative => alternative.filter(({ left, right }) => {
      if (mode === 'relative' && (typeof left === 'number' && left > 1 || typeof right === 'number' && right > 1)) return false;
      return [left, right].every(term => typeof term === 'number' || domain.has(term));
    }));
    if (alternatives.some(alternative => alternativeState(domain, alternative) !== -1)) continue;

    const violated = alternatives.flatMap(alternative => alternative.filter(edge => constraintState(domain, edge) === -1));
    const unique = new Set(violated.flatMap(({ left, right }) => [left, right]).filter(term => typeof term === 'string'));
    const detail = [...unique].map(id => `${context.labels.get(id)} = ${valueLabel(values[id], mode)}`).join(', ');
    conflicts.push({ title: rule.title, detail: detail ? `Assigned ${detail}.` : 'The requested values violate this constraint.',
      source: rule.source, url: rule.url, from: rule.from, to: rule.to });
  }
  return conflicts;
}

function resolveTerm(term, parameter) {
  if (term === 'lambda') return parameter;
  if (term === 'lambda+1') return parameter === undefined ? undefined : parameter + 1;
  return isIndex(term) ? term : undefined;
}

function modelConstraints(model, parameter, ids) {
  const constraints = [];
  for (const [id, term] of Object.entries(model.values || {})) {
    if (!ids.has(id)) continue;
    const value = resolveTerm(term, parameter);
    if (value !== undefined) constraints.push(...equality(id, value));
  }
  for (const [id, terms] of Object.entries(model.bounds || {})) {
    if (!ids.has(id)) continue;
    const min = resolveTerm(terms.min, parameter);
    const max = resolveTerm(terms.max, parameter);
    if (min !== undefined) constraints.push(inequality(min, id));
    if (max !== undefined) constraints.push(inequality(id, max));
  }
  return constraints;
}

function parameterCandidates(model, input, mode, width) {
  const range = model.parameters?.lambda;
  if (!range) return [undefined];
  const min = range.min ?? 1;
  const max = range.max ?? Infinity;
  if (mode === 'exact') {
    const forced = Object.entries(model.values || {}).flatMap(([id, term]) => {
      if (input[id] === undefined) return [];
      if (term === 'lambda') return [input[id]];
      if (term === 'lambda+1') return [input[id] - 1];
      return [];
    });
    if (forced.length) {
      const candidate = forced[0];
      return candidate >= min && candidate <= max && forced.every(value => value === candidate) ? [candidate] : [];
    }
  }

  const anchors = new Set([1, 2, min]);
  if (Number.isFinite(max)) anchors.add(max);
  const terms = [
    ...Object.values(model.values || {}),
    ...Object.values(model.bounds || {}).flatMap(bound => [bound.min, bound.max]),
    ...(mode === 'exact' ? Object.values(input) : []),
  ];
  for (const term of terms) if (isIndex(term)) anchors.add(term);

  // For each branch, feasibility changes only when a fixed anchor and λ or λ+1
  // run out of space for a strict path. Its length is bounded by the number of
  // graph vertices. Check those neighborhoods and one point in each gap.
  const candidates = new Set();
  for (const anchor of anchors) {
    for (let offset = -width; offset <= width; offset += 1) {
      const candidate = anchor + offset;
      if (isIndex(candidate) && candidate >= min && candidate <= max) candidates.add(candidate);
    }
  }
  const sorted = [...candidates].sort((left, right) => left - right);
  for (let index = 1; index < sorted.length; index += 1) {
    if (sorted[index] > sorted[index - 1] + 1) candidates.add(sorted[index - 1] + 1);
  }
  return [...candidates].sort((left, right) => left - right);
}

function matchingModel(context, compiled, input, requested, mode, model) {
  const candidates = parameterCandidates(model, input, mode, context.ids.size + 2);
  let best;
  for (const parameter of candidates) {
    const fixed = [...compiled.fixed, ...modelConstraints(model, parameter, context.ids)];
    if (!solve(context.ids, [...fixed, ...requested], compiled.alternatives)) continue;
    const initial = propagate(context.ids, fixed);
    if (!initial) continue;
    const missing = new Set();
    for (const edge of requested) {
      if (constraintState(initial, edge) === 1) continue;
      if (!solve(context.ids, [...fixed, negate(edge)], compiled.alternatives)) continue;
      for (const operand of [edge.left, edge.right]) {
        if (typeof operand === 'string' && initial.get(operand).min !== initial.get(operand).max) missing.add(operand);
      }
    }

    const values = {};
    const bounds = {};
    for (const id of context.ids) {
      const { min, max } = initial.get(id);
      if (min === max) {
        values[id] = min;
      } else {
        bounds[id] = { min, ...(Number.isFinite(max) ? { max } : {}) };
        // If an explicitly requested precise value was entailed only after
        // reasoning across alternatives, report it alongside direct values.
        if (mode === 'exact' && input[id] !== undefined && !missing.has(id)) values[id] = input[id];
      }
    }
    const result = { model, values: deriveValues(values, context.activeDefinitions), missing: [...missing], bounds };
    if (parameter !== undefined) result.parameter = parameter;
    if (!missing.size) return result;
    if (!best || result.missing.length < best.missing.length) best = result;
  }
  return best;
}

export function evaluateAssignment({ nodes, relations = {}, assignment = {}, mode = 'exact', models = [] }) {
  const context = makeRules(nodes, relations);
  const input = {};
  const conflicts = [];
  for (const [id, value] of Object.entries(assignment)) {
    if (value === undefined || value === null || value === '') continue;
    if (!context.ids.has(id) || !isIndex(value)) {
      conflicts.push({ title: 'Invalid cardinal assignment', detail: `${context.labels.get(id) || id} needs a positive integer ${mode === 'relative' ? 'rank' : 'ℵ index'}.` });
    } else {
      input[id] = value;
    }
  }
  if (input.aleph1 !== undefined && input.aleph1 !== 1) {
    conflicts.push({ title: 'The first uncountable cardinal is fixed', detail: 'Assign ℵ₁ to the first level.' });
  }
  if (context.ids.has('aleph1')) input.aleph1 = 1;
  const values = deriveValues(input, context.activeDefinitions);
  for (const [id] of context.activeDefinitions) {
    if (input[id] !== undefined && values[id] !== input[id]) {
      conflicts.push({ title: `The value of ${context.labels.get(id)} is determined by its operands`,
        detail: `Assigned ${valueLabel(input[id], mode)}. The operands give ${valueLabel(values[id], mode)}.` });
    }
  }
  const result = { values, conflicts, matches: [], partial: [], checked: 0 };
  if (conflicts.length) return result;
  const compiled = compileRules(context.rules);
  const requested = queryConstraints(input, mode);
  const extension = solve(context.ids, [...compiled.fixed, ...requested], compiled.alternatives);
  if (!extension) {
    conflicts.push(...explainConflicts(context, values, mode));
    if (conflicts.length === 0) {
      conflicts.push({ title: 'The assignments conflict with the included ZFC constraints',
        detail: 'The requested values cannot be extended to satisfy all the proved relations and defining equalities together.' });
    }
    return result;
  }
  for (const model of models) {
    const entry = matchingModel(context, compiled, input, requested, mode, model);
    result.checked += 1;
    if (entry) result[entry.missing.length ? 'partial' : 'matches'].push(entry);
  }
  return result;
}
