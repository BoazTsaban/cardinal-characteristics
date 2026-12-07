import { evaluateAssignment, independentNodes } from './model-engine.js';

const SUBSCRIPT = '₀₁₂₃₄₅₆₇₈₉';
const MODES = {
  two: { label: 'Two levels', levels: [1, 2] },
  exact: { label: 'Exact levels', levels: [1, 2, 3] },
  rank: { label: 'Relative tiers', levels: [1, 2, 3] },
};

function element(tag, className, text) {
  const result = document.createElement(tag);
  if (className) result.className = className;
  if (text !== undefined) result.textContent = text;
  return result;
}

function button(text, className = 'model-button') {
  const result = element('button', className, text);
  result.type = 'button';
  return result;
}

function aleph(index) {
  return 'ℵ' + String(index).replace(/[0-9]/g, digit => SUBSCRIPT[Number(digit)]);
}

function displayValue(value, mode) {
  if (!Number.isSafeInteger(value)) return '';
  return mode === 'rank' ? 'L' + value : aleph(value);
}

function linkTo(href, text) {
  try {
    const url = new URL(href);
    if (url.protocol !== 'https:' && url.protocol !== 'http:') return null;
    const link = element('a', '', text);
    link.href = url.href;
    link.target = '_blank';
    link.rel = 'noopener noreferrer';
    return link;
  } catch {
    return null;
  }
}

function helpWidget() {
  const help = element('div', 'model-help');
  const trigger = button('?', 'model-help-button');
  const instructions = element('div', 'model-help-content');
  const title = element('strong', '', 'Assign values');
  const instruction = element('p', '', 'In Two levels, click a characteristic to switch between ℵ₁ and ℵ₂. In either of the other modes, choose a value and click a characteristic to assign it. Use the selector below to make changes from the keyboard.');
  const scope = element('p', '', 'The first uncountable cardinal and the continuum anchor the lowest and highest levels. Auxiliary max/min nodes follow their operands. The results compare all assigned values with the recorded models.');
  instructions.id = 'model-help-instructions';
  instructions.hidden = true;
  instructions.append(title, instruction, scope);
  trigger.setAttribute('aria-label', 'How to assign and compare cardinal values');
  trigger.setAttribute('aria-controls', instructions.id);
  trigger.setAttribute('aria-expanded', 'false');
  let hover = false;
  let focus = false;
  let pinned = false;
  let dismissed = false;

  function show() {
    const visible = pinned || (!dismissed && (hover || focus));
    instructions.hidden = !visible;
    trigger.setAttribute('aria-expanded', String(visible));
  }

  help.addEventListener('pointerenter', event => {
    if (event.pointerType !== 'touch') {
      hover = true;
      dismissed = false;
      show();
    }
  });
  help.addEventListener('pointerleave', () => {
    hover = false;
    show();
  });
  trigger.addEventListener('focus', () => {
    focus = true;
    dismissed = false;
    show();
  });
  trigger.addEventListener('blur', () => {
    focus = false;
    show();
  });
  trigger.addEventListener('click', () => {
    pinned = !pinned;
    dismissed = !pinned;
    show();
  });
  document.addEventListener('pointerdown', event => {
    if (!help.contains(event.target) && pinned) {
      pinned = false;
      dismissed = true;
      show();
    }
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && !instructions.hidden) {
      pinned = false;
      dismissed = true;
      show();
    }
  });

  help.append(trigger, instructions);
  return help;
}

function formatTerm(term) {
  if (Number.isSafeInteger(term)) return aleph(term);
  if (term === 'lambda') return 'λ';
  if (term === 'lambda+1') return 'λ⁺';
  if (typeof term === 'string') return term;
  if (!term || typeof term !== 'object') return String(term ?? '');
  if (Array.isArray(term)) return term.map(formatTerm).join(', ');
  if (term.min !== undefined || term.max !== undefined || term.lower !== undefined || term.upper !== undefined) {
    const lower = term.min ?? term.lower;
    const upper = term.max ?? term.upper;
    if (lower === undefined) return '≤ ' + formatTerm(upper);
    if (upper === undefined) return '≥ ' + formatTerm(lower);
    if (lower === upper) return formatTerm(lower);
    return formatTerm(lower) + '–' + formatTerm(upper);
  }
  if (term.exact !== undefined) return formatTerm(term.exact);
  if (term.gte !== undefined) return '≥ ' + formatTerm(term.gte);
  if (term.lte !== undefined) return '≤ ' + formatTerm(term.lte);
  if (term.label) return String(term.label);
  return Object.entries(term).map(([key, value]) => key + ' ' + formatTerm(value)).join(', ');
}

function formatParameter({ min, max }) {
  if (min === max) return formatTerm(min);
  if (max === undefined) return '≥ ' + formatTerm(min);
  if (min === undefined) return '≤ ' + formatTerm(max);
  return formatTerm(min) + '–' + formatTerm(max);
}

function notesText(notes) {
  if (Array.isArray(notes)) return notes.map(notesText).filter(Boolean).join(' · ');
  if (notes && typeof notes === 'object') {
    return Object.entries(notes).map(([key, value]) => key + ' ' + notesText(value)).join(' · ');
  }
  return String(notes ?? '');
}

export function createModelPanel({ panel, nodes, relations, onChange = () => {} }) {
  const byId = new Map(nodes.map(node => [node.id, node]));
  const coreIds = new Set(independentNodes(nodes).map(node => node.id));
  const editable = nodes.filter(node => node.id !== 'aleph1' && node.id !== 'c' && node.family !== 'lattice');
  const editableIds = new Set(editable.map(node => node.id));
  const byMode = Object.fromEntries(Object.entries(MODES).map(([id, mode]) => [
    id, { levels: [...mode.levels], selectedTier: mode.levels.at(-1), edits: new Map() },
  ]));

  let activeMode = 'two';
  let catalog = [];
  let catalogStatus = 'loading';
  let current = { values: {}, conflicts: [], matches: [], partial: [] };
  let activeAssignments = {};
  let selectedNode;
  const openGroups = new Map();
  const symbol = id => byId.get(id)?.symbol ?? id;
  const getConfig = () => byMode[activeMode];
  const modeLabel = value => displayValue(value, activeMode);

  panel.classList.add('model-panel');
  const header = element('div', 'model-panel-head');
  const heading = element('h3', '', 'Model matching');
  header.append(heading, helpWidget());
  const modeGroup = element('div', 'model-mode-group');
  modeGroup.setAttribute('role', 'group');
  modeGroup.setAttribute('aria-label', 'Assignment mode');
  for (const [id, mode] of Object.entries(MODES)) {
    const control = button(mode.label);
    control.dataset.mode = id;
    control.addEventListener('click', () => {
      if (activeMode === id) return;
      activeMode = id;
      selectedNode = undefined;
      update(true);
    });
    modeGroup.append(control);
  }

  const palette = element('div', 'model-palette');
  palette.setAttribute('role', 'group');
  palette.setAttribute('aria-label', 'Value to assign');
  const description = element('p', 'model-instruction');
  const levelForm = element('form', 'model-level-form');
  const levelLabel = element('label', '', 'New aleph index');
  levelLabel.htmlFor = 'model-level-index';
  const levelInput = element('input');
  levelInput.id = levelLabel.htmlFor;
  levelInput.type = 'number';
  levelInput.min = '2';
  levelInput.max = String(Number.MAX_SAFE_INTEGER);
  levelInput.step = '1';
  levelInput.placeholder = 'e.g. 5';
  levelInput.required = true;
  const levelButton = element('button', 'model-button', 'Add level');
  levelButton.type = 'submit';
  const levelError = element('p', 'model-level-error');
  levelError.setAttribute('role', 'status');
  levelForm.append(levelLabel, levelInput, levelButton, levelError);
  levelForm.addEventListener('submit', event => {
    event.preventDefault();
    const index = levelInput.valueAsNumber;
    if (!Number.isSafeInteger(index) || index < 2) {
      levelError.textContent = 'Use an integer greater than 1.';
      return;
    }
    if (getConfig().levels.includes(index)) {
      levelError.textContent = aleph(index) + ' is already a level.';
      return;
    }
    levelInput.value = '';
    levelError.textContent = '';
    addLevel(index);
  });

  const direct = element('div', 'model-direct');
  const pickLabel = element('label', '', 'Characteristic');
  pickLabel.htmlFor = 'model-node-select';
  const selectNode = element('select');
  selectNode.id = pickLabel.htmlFor;
  selectNode.append(element('option', '', 'Choose a characteristic'));
  selectNode.firstChild.value = '';
  for (const node of editable) {
    const option = element('option', '', node.symbol + ' · ' + node.name);
    option.value = node.id;
    selectNode.append(option);
  }
  selectNode.addEventListener('change', () => {
    selectedNode = selectNode.value || undefined;
    updateControls();
  });
  const apply = button('Toggle value');
  apply.addEventListener('click', () => activateNode(selectNode.value));
  const reset = button('Reset values');
  reset.addEventListener('click', () => {
    getConfig().edits.clear();
    update(true);
  });
  direct.append(pickLabel, selectNode, apply, reset);
  const live = element('p', 'model-live');
  live.setAttribute('role', 'status');
  const result = element('section', 'model-results');
  result.setAttribute('aria-label', 'Model matches and conflicts');

  const catalogDetails = element('details', 'model-catalog');
  const catalogSummary = element('summary', '', 'Browse recorded models');
  const catalogBody = element('div', 'model-catalog-body');
  catalogDetails.append(catalogSummary, catalogBody);
  panel.replaceChildren(header, modeGroup, description, palette, levelForm, direct, live, result, catalogDetails);

  function configAssignment() {
    const config = getConfig();
    const top = config.levels.at(-1);
    return {
      ...Object.fromEntries(editable.map(node => [node.id, config.edits.get(node.id) ?? top])),
      aleph1: 1,
      c: top,
    };
  }

  function nodeValue(id) {
    if (!byId.has(id)) return '';
    // The graph badges show the entered pattern, even when a ZFC identity rejects it.
    return modeLabel(activeAssignments[id] ?? current.values?.[id]);
  }

  function showSelection(message) {
    live.textContent = message ?? (selectedNode ? symbol(selectedNode) + ' = ' + nodeValue(selectedNode) : '');
  }

  function activateNode(id) {
    const node = byId.get(id);
    if (!node) return false;
    if (!editableIds.has(id)) {
      let reason = id === 'aleph1' ? 'fixed at the lowest level' : 'fixed at the highest level';
      if (node.family === 'lattice') reason = 'derived from ' + (node.operands ?? []).map(symbol).join(' and ');
      const value = nodeValue(id);
      showSelection(node.symbol + (value ? ' = ' + value : '') + ' is ' + reason + '.');
      return true;
    }

    selectedNode = id;
    const config = getConfig();
    const top = config.levels.at(-1);
    const previous = config.edits.get(id) ?? top;
    const value = activeMode === 'two' ? (previous === 1 ? 2 : 1) : config.selectedTier;
    if (activeMode === 'two' && value === top) config.edits.delete(id);
    else config.edits.set(id, value);
    update(true);
    return true;
  }

  function addLevel(index) {
    const config = getConfig();
    config.levels.push(index);
    config.levels.sort((a, b) => a - b);
    config.selectedTier = index;
    update(true);
  }

  function updateControls() {
    const config = getConfig();
    for (const control of modeGroup.children) control.setAttribute('aria-pressed', String(control.dataset.mode === activeMode));
    levelForm.hidden = activeMode !== 'exact';
    if (activeMode !== 'exact') levelError.textContent = '';
    const top = config.levels.at(-1);
    if (activeMode === 'two') {
      description.textContent = 'Click a node to toggle ℵ₁ or ℵ₂. The continuum stays at ℵ₂.';
      palette.hidden = true;
      palette.replaceChildren();
    } else {
      description.textContent = activeMode === 'rank'
        ? 'Choose an ordered tier, then click a node. Tiers fix the relative order, with ℵ₁ at the bottom and no exact ℵ values for the higher tiers.'
        : 'Choose a cardinal value, then click a node. The highest level is the continuum.';
      palette.hidden = false;
      const values = config.levels.map(value => {
        const control = button(modeLabel(value));
        control.dataset.level = String(value);
        control.setAttribute('aria-label', (activeMode === 'rank' ? 'Tier ' + value : aleph(value)) + (value === top ? ', continuum level' : ''));
        control.setAttribute('aria-pressed', String(value === config.selectedTier));
        control.addEventListener('click', () => {
          config.selectedTier = value;
          for (const choice of palette.querySelectorAll('[data-level]')) {
            choice.setAttribute('aria-pressed', String(Number(choice.dataset.level) === value));
          }
          apply.textContent = 'Assign ' + modeLabel(value);
        });
        return control;
      });
      if (activeMode === 'rank') {
        const addTier = button('Add tier');
        addTier.setAttribute('aria-label', 'Add a higher relative tier');
        addTier.addEventListener('click', () => {
          addLevel(top + 1);
          palette.querySelector('[aria-pressed="true"]')?.focus();
        });
        values.push(addTier);
      }
      palette.replaceChildren(...values);
    }
    selectNode.value = selectedNode ?? '';
    apply.disabled = !editableIds.has(selectNode.value);
    apply.textContent = activeMode === 'two' ? 'Toggle value' : 'Assign ' + modeLabel(config.selectedTier);
    reset.disabled = config.edits.size === 0;
  }

  function termTable(title, values, valueLabel = formatTerm, keyLabel = symbol) {
    if (!values || typeof values !== 'object' || !Object.keys(values).length) return null;
    const block = element('div', 'model-profile');
    block.append(element('p', 'model-profile-title', title));
    const terms = element('dl', 'model-profile-values');
    for (const [id, value] of Object.entries(values)) {
      terms.append(element('dt', '', keyLabel(id)), element('dd', '', valueLabel(value)));
    }
    block.append(terms);
    return block;
  }

  function catalogCard(model, entry) {
    const card = element('details', 'model-card');
    const summary = element('summary');
    summary.append(element('span', 'model-card-name', model.name ?? model.id));
    if (entry?.missing?.length) {
      summary.append(element('small', '', entry.missing.length + ' unverified'));
    } else if (model.family) {
      summary.append(element('small', '', model.family));
    }
    card.append(summary);
    const body = element('div', 'model-card-body');
    if (model.assumptions) body.append(element('p', '', notesText(model.assumptions)));
    if (entry?.parameter !== undefined && entry.parameter !== null) {
      body.append(element('p', '', 'Matching parameter λ = ' + aleph(entry.parameter)));
    }
    if (entry?.missing?.length) {
      body.append(element('p', '', 'Unverified values · ' + entry.missing.map(symbol).join(', ')));
    }
    for (const section of [
      termTable('Verified values', entry?.values),
      termTable('Recorded values', model.values),
      termTable('Recorded bounds', model.bounds),
      termTable('Parameters', model.parameters, formatParameter, id => id === 'lambda' ? 'λ' : id),
    ]) {
      if (section) body.append(section);
    }
    if (model.note) body.append(element('p', '', notesText(model.note)));
    if (model.reference || model.url) {
      const citation = element('p', 'model-reference');
      citation.append(linkTo(model.url, model.reference ?? 'Source') ?? document.createTextNode(model.reference ?? ''));
      body.append(citation);
    }
    card.append(body);
    return card;
  }

  function resultGroup(id, title, entries, initiallyOpen = false) {
    if (!entries.length) return null;
    const group = element('details', 'model-result-group');
    group.dataset.group = id;
    group.open = openGroups.get(id) ?? initiallyOpen;
    group.append(element('summary', '', title + ' · ' + entries.length));
    const list = element('div', 'model-card-list');
    for (const entry of entries) list.append(catalogCard(entry.model, entry));
    group.append(list);
    return group;
  }

  function conflictDescription(conflict) {
    const item = element('li');
    const path = conflict.path ?? conflict.chain ?? [];
    const pathIds = Array.isArray(path) ? path.map(node => typeof node === 'string' ? node : node.id).filter(Boolean) : [];
    const left = conflict.from ?? conflict.left ?? pathIds[0];
    const right = conflict.to ?? conflict.right ?? pathIds.at(-1);
    const text = conflict.detail ?? conflict.message ?? conflict.statement;
    if (conflict.title) item.append(element('strong', 'model-conflict-title', conflict.title));
    if (text) item.append(document.createTextNode(text));
    else if (left && right) {
      item.append(document.createTextNode(
        symbol(left) + ' = ' + nodeValue(left) + ' exceeds ' + symbol(right) + ' = ' + nodeValue(right) + '.',
      ));
    } else {
      item.append(document.createTextNode('This value conflicts with a ZFC relation.'));
    }
    if (pathIds.length > 1) item.append(element('span', 'model-conflict-path', pathIds.map(symbol).join(' ≤ ')));
    if (conflict.source) {
      const source = element('span', 'model-conflict-source');
      source.append(linkTo(conflict.url, conflict.source) ?? document.createTextNode(conflict.source));
      item.append(source);
    }
    return item;
  }

  function renderResults() {
    for (const group of result.querySelectorAll('[data-group]')) openGroups.set(group.dataset.group, group.open);
    result.replaceChildren();
    if (current.conflicts.length) {
      result.append(element('h4', '', 'Conflicts with ZFC'));
      const first = element('ul', 'model-conflicts');
      first.append(...current.conflicts.slice(0, 5).map(conflictDescription));
      result.append(first);
      if (current.conflicts.length > 5) {
        const extra = element('details', 'model-result-group');
        const remaining = current.conflicts.slice(5);
        const list = element('ul', 'model-conflicts');
        list.append(...remaining.map(conflictDescription));
        extra.append(element('summary', '', 'More conflicts · ' + remaining.length), list);
        result.append(extra);
      }
      return;
    }
    if (catalogStatus === 'loading') {
      result.append(element('p', '', 'Loading the model catalog…'));
      return;
    }
    if (catalogStatus === 'error') {
      result.append(element('p', '', 'The model catalog could not be loaded. ZFC checks are still available.'));
      return;
    }
    if (!current.matches.length) {
      result.append(element('p', 'model-no-match', 'No recorded model verifies all of these assignments.'));
    }
    const matches = resultGroup('matches', 'Verified matches', current.matches, true);
    const partial = resultGroup('partial', 'Partial matches', current.partial);
    if (matches) result.append(matches);
    if (partial) result.append(partial);
  }

  function update(notify = false) {
    activeAssignments = configAssignment();
    current = evaluateAssignment({
      nodes,
      relations,
      assignment: activeAssignments,
      mode: activeMode === 'rank' ? 'relative' : 'exact',
      models: catalog,
    });
    updateControls();
    showSelection();
    renderResults();
    if (notify) onChange();
  }

  function renderCatalog() {
    catalogBody.replaceChildren();
    catalogSummary.textContent = catalogStatus === 'ready'
      ? 'Browse recorded models · ' + catalog.length
      : 'Browse recorded models';
    if (catalogStatus !== 'ready') {
      catalogBody.append(element('p', '', catalogStatus === 'loading' ? 'Loading…' : 'Model catalog unavailable.'));
      return;
    }
    for (const model of catalog) catalogBody.append(catalogCard(model));
  }

  update();
  renderCatalog();
  fetch(new URL('./model-catalog.json', import.meta.url))
    .then(response => {
      if (!response.ok) throw new Error('Model catalog HTTP ' + response.status);
      return response.json();
    })
    .then(data => {
      catalog = Array.isArray(data) ? data : data.models;
      if (!Array.isArray(catalog)) throw new Error('Model catalog has no model list');
      catalogStatus = 'ready';
      renderCatalog();
      update();
    })
    .catch(() => {
      catalog = [];
      catalogStatus = 'error';
      renderCatalog();
      update();
    });

  return {
    activateNode,
    nodeValue,
    hasAssigned: id => Boolean(nodeValue(id)),
    isEditable: id => editableIds.has(id),
    isIndependent: id => coreIds.has(id),
  };
}
