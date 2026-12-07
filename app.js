import { createModelPanel } from "./model-ui.js";

const SVG = "http://www.w3.org/2000/svg";
const familyLabels = {
  bounds: ["Bounds", "#a3b7c4"],
  ideals: ["Measure & category", "#7cbdaf"],
  order: ["Order & refinement", "#9bb6df"],
  combinatorial: ["Combinatorial", "#d1bd8a"],
  qsets: ["Gaps & Q-sets", "#e6aa7a"],
  lattice: ["Lattice nodes", "#c4a7e2"],
};
const statusLabels = {
  proved: "ZFC proved",
  open: "Published open",
  audit: "Unresolved in audit",
  refuted: "Consistent counterexample",
  unknown: "Unclassified",
};
const viewLabels = {
  layered: "Layered diagram",
  extended: "Extended lattice diagram",
  cichon: "Cichoń’s diagram",
};
const sourcePages = [
  {
    name: "LayerdDiagram.tex",
    description: "Editable source for the default view’s 11 rows, 51 arrows, and 23 crossing gaps.",
    url: "https://drive.google.com/file/d/1qa1jQoOd0evG0Xmm2JHzJKwss2GLDkHi/view",
  },
  {
    name: "AllResultsV3.tex",
    description: "MinTP’s consolidated results, forcing models, and research checkpoints. The final checkpoint leaves the original 16 question arrows unresolved.",
    url: "https://drive.google.com/file/d/10lp_CgoZ7bITLzCZ7Fa2dIygSsUENQLl/view",
  },
  {
    name: "Cardinal_Characteristics_Diagram(1).tex",
    description: "MinTP, revision 10. Source of the expanded layout with 33 vertices, including four auxiliary max/min expressions.",
    url: "https://chatgpt.com/library?file_id=libfile_fde3_f-54355d708048819186ff4648ec42b694_745c969a2d588191b4d4c30e51881a93&account_id=personal",
  },
  {
    name: "Cardinal_Characteristics_Relation_Audit(1).csv",
    description: "MinTP, revision 10. Source of the ordered-pair classifications, proof references and consistency witnesses.",
    url: "https://chatgpt.com/library?file_id=libfile_fde3_f-18e5386161788191b09ba636953cee4c_745c969a2d588191b4d4c30e51881a93&account_id=personal",
  },
  {
    name: "Goldstern, Kellner, Mejía & Shelah",
    description: "Preservation of splitting families and cardinal characteristics of the continuum, Figures 1 and 2. Cichoń equalities include add(ℳ) = min{𝔟, cov(ℳ)} and cof(ℳ) = max{𝔡, non(ℳ)}.",
    url: "https://shelah.logic.at/files/239101/20240417splitting.pdf#page=3",
  },
];
const graph = document.getElementById("graph");
const scroller = document.getElementById("graph-scroll");
const search = document.getElementById("node-search");
const results = document.getElementById("search-results");
const from = document.getElementById("from");
const to = document.getElementById("to");
const inspector = document.getElementById("inspector");
const detail = document.getElementById("detail");
const compareResult = document.getElementById("compare-result");
const questions = document.getElementById("questions");
const sourceDialog = document.getElementById("source-dialog");
const state = {
  view: "layered", tab: "detail", families: new Set(Object.keys(familyLabels)),
  statuses: new Set(["proved", "open"]), selection: null, zoom: 1,
  compare: null,
};

let nodes;
let relations;
let views;
let masks;
let graphNodeElements;
let graphEdgeElements;
let modelPanel;

function html(tag, value, className) {
  const element = document.createElement(tag);
  if (value != null) element.textContent = value;
  if (className) element.className = className;
  return element;
}

function svg(tag, attrs = {}) {
  const element = document.createElementNS(SVG, tag);
  for (const [name, value] of Object.entries(attrs)) element.setAttribute(name, value);
  return element;
}

function control(label, handler, className = "quiet") {
  const button = html("button", label, className);
  button.type = "button";
  button.addEventListener("click", handler);
  return button;
}

function link(text, url) {
  const anchor = html("a", text);
  anchor.href = url;
  anchor.target = "_blank";
  anchor.rel = "noopener noreferrer";
  return anchor;
}

function paragraph(parent, text, className) {
  if (text) parent.append(html("p", text, className));
}

function current() {
  return views[state.view];
}

function key(left, right) {
  return left + ":" + right;
}

function label(id) {
  return nodes.get(id)?.symbol ?? id;
}

function inequality(left, right) {
  return label(left) + " ≤ " + label(right);
}

function relation(left, right) {
  if (left === right) return { status: "proved", source: "Reflexivity of ≤", detail: "Every cardinal is at most itself." };
  return relations[key(left, right)] ?? { status: "unknown" };
}

function graphButton(element, action) {
  element.setAttribute("role", "button");
  element.setAttribute("tabindex", "0");
  element.addEventListener("click", action);
  element.addEventListener("keydown", event => {
    if (event.key === "Enter" || event.key === " ") {
      event.preventDefault();
      action();
    }
  });
}

function makeDefs(layout) {
  const defs = svg("defs");
  for (const [type, fill] of Object.entries({
    proved: "#4d6674", open: "#aa5d1e", audit: "#795a9c", active: "#087b6c",
  })) {
    const marker = svg("marker", {
      id: "arrow-" + type, viewBox: "0 0 10 10", refX: 9.5, refY: 5,
      markerUnits: "userSpaceOnUse", markerWidth: 11, markerHeight: 10, orient: "auto",
    });
    marker.append(svg("path", { d: "M 0 0 L 10 5 L 0 10 L 2 5 Z", fill }));
    defs.append(marker);
  }
  masks = [];
  const maskByEdge = new Map();
  for (const crossing of layout.crossings ?? []) {
    const under = key(...crossing.under);
    const over = key(...crossing.over);
    let mask = maskByEdge.get(under);
    if (!mask) {
      mask = svg("mask", { id: "crossing-" + under.replace(":", "-"), maskUnits: "userSpaceOnUse" });
      mask.append(svg("rect", { x: 0, y: 0, width: layout.viewBox[2], height: layout.viewBox[3], fill: "white" }));
      defs.append(mask);
      maskByEdge.set(under, mask);
    }
    const cut = svg("ellipse", { cx: crossing.x, cy: crossing.y, rx: crossing.rx + 1.7, ry: crossing.ry + 1.7, fill: "black" });
    mask.append(cut);
    masks.push({ under, over, cut });
  }
  return { defs, maskByEdge };
}

function fitGraph() {
  if (!views) return;
  const [, , width, height] = current().viewBox;
  const minimum = window.matchMedia("(max-width: 760px)").matches ? .68 : .60;
  const fit = Math.min(scroller.clientWidth / width, scroller.clientHeight / height);
  const scale = Math.max(minimum, fit) * state.zoom;
  graph.setAttribute("width", Math.floor(width * scale));
  graph.setAttribute("height", Math.floor(height * scale));
  document.getElementById("zoom-in").disabled = state.zoom >= 2.3;
  document.getElementById("zoom-out").disabled = state.zoom <= .58;
}

function resizeGraph(factor) {
  const oldWidth = graph.clientWidth || 1;
  const oldHeight = graph.clientHeight || 1;
  const centerX = (scroller.scrollLeft + scroller.clientWidth / 2) / oldWidth;
  const centerY = (scroller.scrollTop + scroller.clientHeight / 2) / oldHeight;
  state.zoom = factor ? Math.max(.58, Math.min(2.4, state.zoom * factor)) : 1;
  fitGraph();
  scroller.scrollLeft = factor ? centerX * graph.clientWidth - scroller.clientWidth / 2 : 0;
  scroller.scrollTop = factor ? centerY * graph.clientHeight - scroller.clientHeight / 2 : 0;
}

function edgeElement(edge, maskByEdge) {
  const relationKey = key(edge.from, edge.to);
  const group = svg("g", {
    class: "edge-item", "data-status": edge.status, "data-edge": relationKey,
    "aria-label": inequality(edge.from, edge.to) + " · " + statusLabels[edge.status],
  });
  const title = svg("title");
  title.textContent = inequality(edge.from, edge.to) + " · " + statusLabels[edge.status];
  const line = svg("path", { class: "edge-line", d: edge.path });
  if (maskByEdge.has(relationKey)) line.setAttribute("mask", "url(#" + maskByEdge.get(relationKey).id + ")");
  group.append(title, line, svg("path", { class: "edge-hit", d: edge.path }));
  if (edge.status !== "proved" && Number.isFinite(edge.labelX) && Number.isFinite(edge.labelY)) {
    const audit = edge.status === "audit";
    const mark = svg("g", { class: "edge-label", transform: "translate(" + edge.labelX + " " + edge.labelY + ")" });
    const text = svg("text", { "text-anchor": "middle", "dominant-baseline": "central", y: -1 });
    text.textContent = audit ? "?†" : "?";
    mark.append(svg("rect", { x: audit ? -13 : -9, y: -10, width: audit ? 26 : 18, height: 20, rx: 4 }), text);
    group.append(mark);
  }
  graphButton(group, () => selectEdge(edge.from, edge.to, true));
  return group;
}

function nodeElement(position) {
  const node = nodes.get(position.id);
  const group = svg("g", {
    class: "node", "data-node": node.id, "data-family": node.family,
    transform: "translate(" + position.x + " " + position.y + ")",
    "aria-label": node.symbol + " · " + node.name,
  });
  const width = position.width ?? 110;
  const height = position.height ?? 30;
  const title = svg("title");
  title.textContent = node.symbol + " · " + node.name;
  const text = svg("text", { "text-anchor": "middle", "dominant-baseline": "central", y: -1 });
  text.textContent = node.symbol;
  group.append(title, svg("rect", { x: -width / 2, y: -height / 2, width, height, rx: 6 }), text);
  const value = svg("text", {
    class: "model-node-value", "text-anchor": "middle", "dominant-baseline": "hanging",
    x: 0, y: height / 2 + 3, "aria-hidden": "true",
  });
  group.append(value);
  graphButton(group, () => selectNode(node.id, true));
  return group;
}

function renderGraph() {
  const layout = current();
  graph.setAttribute("viewBox", layout.viewBox.join(" "));
  graph.setAttribute("aria-label", viewLabels[state.view] + " interactive directed graph");
  graph.replaceChildren();
  graphNodeElements = new Map();
  graphEdgeElements = new Map();
  const { defs, maskByEdge } = makeDefs(layout);
  graph.append(defs);
  const guides = svg("g", { "aria-hidden": "true" });
  for (const row of layout.rows ?? []) {
    const caption = svg("text", { class: "row-number", x: 16, y: row.y + 4 });
    caption.textContent = row.number;
    guides.append(svg("line", { class: "row-guide", x1: 40, y1: row.y, x2: layout.viewBox[2] - 33, y2: row.y }), caption);
  }
  graph.append(guides);
  for (const status of ["audit", "open", "proved"]) {
    const edges = svg("g");
    for (const edge of layout.edges.filter(value => value.status === status)) {
      const element = edgeElement(edge, maskByEdge);
      graphEdgeElements.set(key(edge.from, edge.to), { edge, element });
      edges.append(element);
    }
    graph.append(edges);
  }
  const vertices = svg("g", { "aria-label": "Characteristics" });
  for (const position of layout.nodes) {
    const element = nodeElement(position);
    graphNodeElements.set(position.id, element);
    vertices.append(element);
  }
  graph.append(vertices);
  document.getElementById("diagram-title").textContent = viewLabels[state.view];
  fitGraph();
  updateGraph();
  updateModelBadges();
}

function setGraphItemVisible(element, visible) {
  element.style.display = visible ? "" : "none";
  element.setAttribute("aria-hidden", String(!visible));
  element.setAttribute("tabindex", visible ? "0" : "-1");
}

function updateGraph() {
  const visibleNodes = new Set();
  for (const [id, element] of graphNodeElements) {
    const visible = state.families.has(nodes.get(id).family);
    setGraphItemVisible(element, visible);
    if (visible) visibleNodes.add(id);
  }
  const visibleEdges = new Set();
  for (const [id, { edge, element }] of graphEdgeElements) {
    const visible = isVisibleEdge(edge);
    setGraphItemVisible(element, visible);
    if (visible) visibleEdges.add(id);
  }
  for (const mask of masks) mask.cut.style.display = visibleEdges.has(mask.under) && visibleEdges.has(mask.over) ? "" : "none";
  document.getElementById("graph-empty").hidden = visibleNodes.size > 0;
  document.getElementById("diagram-meta").textContent = visibleNodes.size + " characteristics · " + visibleEdges.size + " visible arrows";
  for (const button of document.querySelectorAll("[data-family-filter]")) {
    button.setAttribute("aria-pressed", state.families.has(button.dataset.familyFilter));
  }
  for (const button of document.querySelectorAll("#legend [data-status]")) {
    const status = button.dataset.status;
    button.disabled = !current().edges.some(edge => edge.status === status);
    button.setAttribute("aria-pressed", !button.disabled && state.statuses.has(status));
  }
  updateHighlight();
}

function updateHighlight() {
  const selection = state.selection;
  const activeNodes = new Set();
  const activeEdges = new Set();
  if (selection?.type === "node") {
    activeNodes.add(selection.id);
    for (const [id, { edge }] of graphEdgeElements) {
      if (edge.from === selection.id || edge.to === selection.id) {
        activeEdges.add(id);
        activeNodes.add(edge.from);
        activeNodes.add(edge.to);
      }
    }
  } else if (selection?.type === "edge") {
    activeNodes.add(selection.from);
    activeNodes.add(selection.to);
    activeEdges.add(key(selection.from, selection.to));
  } else if (selection?.type === "pair") {
    const path = selection.path ?? [selection.from, selection.to];
    path.forEach((id, i) => {
      activeNodes.add(id);
      if (i) activeEdges.add(key(path[i - 1], id));
    });
  }

  for (const [id, element] of graphNodeElements) {
    element.classList.toggle("active", activeNodes.has(id));
    element.classList.toggle("dimmed", !!selection && !activeNodes.has(id));
    element.setAttribute("aria-pressed", activeNodes.has(id));
  }
  for (const [id, { element }] of graphEdgeElements) {
    element.classList.toggle("active", activeEdges.has(id));
    element.classList.toggle("dimmed", !!selection && !activeEdges.has(id));
    element.setAttribute("aria-pressed", activeEdges.has(id));
  }
}

function setView(view, keepSelection = false) {
  state.view = view;
  state.zoom = 1;
  if (!keepSelection) state.selection = null;
  for (const button of document.querySelectorAll("#views [data-view]")) {
    button.setAttribute("aria-pressed", button.dataset.view === view);
  }
  renderGraph();
  scroller.scrollLeft = 0;
  scroller.scrollTop = 0;
  renderDetail();
}

function updateModelBadges() {
  if (!graphNodeElements) return;
  const assigning = state.tab === "models";
  graph.classList.toggle("model-assignment", assigning);
  for (const [id, element] of graphNodeElements) {
    const node = nodes.get(id);
    const value = assigning ? modelPanel?.nodeValue(id) ?? "" : "";
    element.querySelector(".model-node-value").textContent = value;
    element.dataset.modelValue = value;
    element.setAttribute("aria-label", node.symbol + " · " + node.name + (value ? " · " + value : ""));
  }
}

function setTab(tab, focus = false) {
  const enteringModels = tab === "models" && state.tab !== tab;
  state.tab = tab;
  for (const button of document.querySelectorAll("#tabs [role=tab]")) {
    const selected = button.dataset.tab === tab;
    button.setAttribute("aria-selected", selected);
    button.tabIndex = selected ? 0 : -1;
    document.getElementById(button.getAttribute("aria-controls")).hidden = !selected;
    if (selected && focus) button.focus();
  }
  if (enteringModels) {
    state.selection = null;
    updateHighlight();
  }
  updateModelBadges();
}

function showInspector(isGraphAction) {
  if (isGraphAction && window.matchMedia("(max-width: 760px)").matches) {
    inspector.scrollIntoView({ block: "start" });
    inspector.focus({ preventScroll: true });
  }
}

function isVisibleEdge(edge) {
  return state.families.has(nodes.get(edge.from).family)
    && state.families.has(nodes.get(edge.to).family)
    && state.statuses.has(edge.status);
}

function revealNode(id) {
  const element = graphNodeElements.get(id);
  if (!element) return;
  const rectangle = element.getBoundingClientRect();
  const viewport = scroller.getBoundingClientRect();
  if (rectangle.left < viewport.left || rectangle.right > viewport.right) {
    scroller.scrollLeft += (rectangle.left + rectangle.right - viewport.left - viewport.right) / 2;
  }
  if (rectangle.top < viewport.top || rectangle.bottom > viewport.bottom) {
    scroller.scrollTop += (rectangle.top + rectangle.bottom - viewport.top - viewport.bottom) / 2;
  }
}

function selectNode(id, fromGraph = false) {
  if (state.tab === "models" && modelPanel?.activateNode(id)) {
    state.families.add(nodes.get(id).family);
    if (!graphNodeElements.has(id)) setView("extended", true);
    updateGraph();
    revealNode(id);
    return;
  }
  state.selection = { type: "node", id };
  state.families.add(nodes.get(id).family);
  if (!graphNodeElements.has(id)) setView("extended", true);
  setTab("detail");
  updateGraph();
  renderDetail();
  if (!fromGraph) revealNode(id);
  showInspector(fromGraph);
}

function selectEdge(left, right, fromGraph = false) {
  state.selection = { type: "edge", from: left, to: right };
  state.families.add(nodes.get(left).family);
  state.families.add(nodes.get(right).family);
  const edgeKey = key(left, right);
  if (!graphEdgeElements.has(edgeKey) && views.extended.edges.some(edge => key(edge.from, edge.to) === edgeKey)) {
    setView("extended", true);
  }
  const edge = graphEdgeElements.get(edgeKey)?.edge;
  if (edge) state.statuses.add(edge.status);
  setTab("detail");
  updateGraph();
  renderDetail();
  showInspector(fromGraph);
}

function badge(parent, status, text) {
  parent.append(html("span", text ?? statusLabels[status], "badge " + status));
}

function appendSource(parent, entry) {
  const source = entry.source ?? entry.citation;
  if (!source) return;
  const urls = [...new Set([entry.url, ...(entry.urls ?? [])].filter(url => typeof url === "string" && url.startsWith("https://")))];
  const p = html("p", null, "source-line");
  p.append("Source · ");
  if (urls.length) {
    p.append(link(source, urls[0]));
    urls.slice(1).forEach((url, index) => {
      p.append(" · ", link("Reference " + (index + 2), url));
    });
  } else {
    p.append(source);
  }
  parent.append(p);
}

function pairCard(left, right, description) {
  const button = control(null, () => selectEdge(left, right), "");
  button.append(html("span", inequality(left, right), "math"));
  if (description) button.append(html("small", description));
  return button;
}

function nodeCard(id) {
  const button = control(null, () => selectNode(id), "");
  button.append(html("span", label(id), "math"), html("small", nodes.get(id).name));
  return button;
}

function solidPath(left, right, edges) {
  if (left === right) return [left];
  const visited = new Set([left]);
  const queue = [[left]];
  for (const path of queue) {
    for (const edge of edges) {
      if (edge.status !== "proved" || edge.from !== path.at(-1) || visited.has(edge.to)) continue;
      const step = [...path, edge.to];
      if (edge.to === right) return step;
      visited.add(edge.to);
      queue.push(step);
    }
  }
  return null;
}

function proofPath(left, right) {
  return solidPath(left, right, current().edges) ?? solidPath(left, right, views.extended.edges);
}

function pathCard(parent, path) {
  if (!path || path.length < 3) return;
  parent.append(html("h4", "ZFC proof path"));
  const route = html("div", null, "route");
  path.forEach((id, index) => {
    if (index) route.append(" ≤ ");
    route.append(control(label(id), () => selectNode(id)));
  });
  parent.append(route);
  const list = html("div", null, "card-list");
  for (let index = 1; index < path.length; index++) list.append(pairCard(path[index - 1], path[index], "Inspect proof step"));
  parent.append(list);
}

function renderRelation(parent, left, right, path, showProof = true) {
  const entry = relation(left, right);
  badge(parent, entry.status);
  parent.append(html("h3", inequality(left, right), "math"));
  const explanation = {
    open: "The literature poses this as a ZFC question.",
    audit: "The MinTP audit leaves this comparison unresolved.",
    unknown: "The relation audit has no classification for this pair.",
  };
  if (entry.model && entry.model !== entry.detail) {
    parent.append(html("h4", "Countermodel"));
    paragraph(parent, entry.model);
  }
  paragraph(parent, entry.detail ?? explanation[entry.status]);
  appendSource(parent, entry);
  if (showProof && entry.status === "proved") pathCard(parent, path);
}

function openCompare(left, right) {
  from.value = left ?? "";
  to.value = right ?? "";
  setTab("compare");
  if (left && right) comparePair();
  else {
    compareResult.replaceChildren();
    to.focus();
  }
}

function renderDetail() {
  detail.replaceChildren();
  const selection = state.selection;
  if (!selection || selection.type === "pair") {
    detail.append(html("h3", "Inspect a node or arrow"));
    paragraph(detail, "Select a characteristic for its definition and incident inequalities. Select an arrow for its statement and source.");
    const actions = html("div", null, "action-row");
    actions.append(control("Compare two characteristics", () => openCompare()), control("Browse open questions", () => setTab("questions", true)));
    detail.append(actions);
    return;
  }
  const actions = html("div", null, "action-row");
  if (selection.type === "edge") {
    const { from: left, to: right } = selection;
    renderRelation(detail, left, right, proofPath(left, right));
    actions.append(control("Compare reverse", () => openCompare(right, left)));
    detail.append(actions);
    const entries = html("div", null, "card-list");
    entries.append(nodeCard(left), nodeCard(right));
    detail.append(html("h4", "Endpoints"), entries);
    return;
  }
  const node = nodes.get(selection.id);
  badge(detail, "", familyLabels[node.family]?.[0] ?? node.family);
  detail.append(html("h3", node.symbol, "math"), html("h3", node.name));
  paragraph(detail, node.definition, "definition");
  appendSource(detail, node);
  if (node.operands?.length) {
    detail.append(html("h4", "Operands"));
    const list = html("div", null, "card-list");
    node.operands.forEach(id => list.append(nodeCard(id)));
    detail.append(list);
  }
  actions.append(control("Compare from " + node.symbol, () => openCompare(node.id)));
  detail.append(actions, html("h4", "Incident arrows in this view"));
  const edges = current().edges.filter(edge => (edge.from === node.id || edge.to === node.id) && isVisibleEdge(edge));
  const list = html("div", null, "card-list");
  for (const edge of edges) list.append(pairCard(edge.from, edge.to, statusLabels[edge.status]));
  if (edges.length) detail.append(list);
  else paragraph(detail, "No incident arrows are visible with these filters.");
}

function comparePair() {
  if (!from.value || !to.value) return;
  const left = from.value;
  const right = to.value;
  state.compare = { left, right };
  const entry = relation(left, right);
  const path = entry.status === "proved" ? proofPath(left, right) : null;
  const highlightPath = path ?? [left, right];
  if (!highlightPath.every(id => graphNodeElements.has(id))) setView("extended");
  for (const id of highlightPath) state.families.add(nodes.get(id).family);
  if (entry.status === "proved" || entry.status === "open" || entry.status === "audit") state.statuses.add(entry.status);
  state.selection = { type: "pair", from: left, to: right, path };
  compareResult.replaceChildren();
  renderRelation(compareResult, left, right, path);
  updateGraph();
}

function renderQuestions() {
  const open = views.extended.edges.filter(edge => edge.status === "open");
  const audit = views.extended.edges.filter(edge => edge.status === "audit");
  questions.replaceChildren(html("h3", "Published open questions"));
  paragraph(questions, "Three arrows represent two questions. The two 𝔮₀ inequalities are ZFC-equivalent.");
  const list = html("div", null, "card-list");
  for (const edge of open) list.append(pairCard(edge.from, edge.to, "Published open"));
  questions.append(list, html("h4", "Unresolved in the MinTP audit"));
  paragraph(questions, "The audit tracks these comparisons. The extended lattice view can display them.");
  const auditList = html("div", null, "card-list");
  for (const edge of audit) auditList.append(pairCard(edge.from, edge.to, "Audit lead"));
  questions.append(auditList);
}

function normalize(value) {
  return value.normalize("NFKD").toLowerCase().replace(/[\u0300-\u036f]/g, "").replace(/[^a-z0-9ℵ*]+/g, "");
}

function hideResults() {
  results.hidden = true;
}

function searchOptions() {
  const query = normalize(search.value);
  results.replaceChildren();
  if (!query) {
    hideResults();
    return;
  }
  const matches = [...nodes.values()].map(node => {
    const names = [node.id, node.symbol, node.name, ...(node.aliases ?? [])].map(normalize);
    const rank = names.includes(query) ? 0 : names.some(name => name.startsWith(query)) ? 1 : names.some(name => name.includes(query)) ? 2 : 3;
    return { node, rank };
  }).filter(value => value.rank < 3).sort((a, b) => a.rank - b.rank).slice(0, 8);
  for (const { node } of matches) {
    const button = control(null, () => {
      selectNode(node.id, true);
      revealNode(node.id);
      search.value = "";
      hideResults();
      if (!window.matchMedia("(max-width: 760px)").matches) graphNodeElements.get(node.id)?.focus({ preventScroll: true });
    }, "");
    button.append(html("span", node.symbol, "search-symbol"), html("span", node.name));
    results.append(button);
  }
  if (!matches.length) results.append(html("p", "No matching characteristic."));
  results.hidden = false;
}

function configureControls() {
  for (const [id, [name, color]] of Object.entries(familyLabels)) {
    const button = control(name, () => {
      if (state.families.has(id)) state.families.delete(id);
      else state.families.add(id);
      updateGraph();
      renderDetail();
    }, "");
    button.dataset.familyFilter = id;
    const dot = html("span", null, "filter-dot");
    dot.style.setProperty("--family-color", color);
    dot.setAttribute("aria-hidden", "true");
    button.prepend(dot);
    document.getElementById("families").append(button);
  }
  for (const button of document.querySelectorAll("#views [data-view]")) {
    button.addEventListener("click", () => setView(button.dataset.view));
  }
  for (const button of document.querySelectorAll("#legend [data-status]")) {
    button.addEventListener("click", () => {
      const status = button.dataset.status;
      if (state.statuses.has(status)) state.statuses.delete(status);
      else state.statuses.add(status);
      updateGraph();
      renderDetail();
    });
  }
  document.getElementById("zoom-in").addEventListener("click", () => resizeGraph(1.23));
  document.getElementById("zoom-out").addEventListener("click", () => resizeGraph(1 / 1.23));
  document.getElementById("zoom-fit").addEventListener("click", () => resizeGraph(0));
  document.getElementById("reset").addEventListener("click", () => {
    state.families = new Set(Object.keys(familyLabels));
    state.statuses = new Set(["proved", "open"]);
    state.selection = null;
    state.compare = null;
    from.value = "";
    to.value = "";
    compareResult.replaceChildren();
    search.value = "";
    hideResults();
    setView(state.view);
    setTab("detail");
  });
  new ResizeObserver(fitGraph).observe(scroller);
  scroller.addEventListener("click", event => {
    if (event.target.closest("[data-edge], [data-node]")) return;
    state.selection = null;
    updateHighlight();
    renderDetail();
  });

  const tabs = [...document.querySelectorAll("#tabs [role=tab]")];
  tabs.forEach((button, index) => {
    button.addEventListener("click", () => setTab(button.dataset.tab));
    button.addEventListener("keydown", event => {
      const destinations = {
        ArrowLeft: (index + tabs.length - 1) % tabs.length,
        ArrowRight: (index + 1) % tabs.length,
        Home: 0,
        End: tabs.length - 1,
      };
      if (!(event.key in destinations)) return;
      event.preventDefault();
      setTab(tabs[destinations[event.key]].dataset.tab, true);
    });
  });
  document.getElementById("compare-form").addEventListener("submit", event => {
    event.preventDefault();
    comparePair();
  });
  document.getElementById("swap").addEventListener("click", () => {
    [from.value, to.value] = [to.value, from.value];
    comparePair();
  });
  for (const input of [from, to]) {
    input.append(new Option("Select a characteristic", ""));
    for (const node of nodes.values()) input.append(new Option(node.symbol + " · " + node.name, node.id));
    input.addEventListener("change", () => {
      if (state.compare?.left !== from.value || state.compare?.right !== to.value) compareResult.replaceChildren();
    });
  }
  search.addEventListener("input", searchOptions);
  search.addEventListener("focus", searchOptions);
  search.addEventListener("keydown", event => {
    if (event.key === "Escape") hideResults();
    if (event.key === "Enter" && !results.hidden) {
      event.preventDefault();
      results.querySelector("button")?.click();
    }
    if (event.key === "ArrowDown" && !results.hidden) {
      event.preventDefault();
      results.querySelector("button")?.focus();
    }
  });
  results.addEventListener("keydown", event => {
    const buttons = [...results.querySelectorAll("button")];
    const index = buttons.indexOf(document.activeElement);
    if (event.key === "ArrowDown" || event.key === "ArrowUp") {
      event.preventDefault();
      const next = index + (event.key === "ArrowDown" ? 1 : -1);
      (buttons[next] ?? search).focus();
    }
    if (event.key === "Escape") {
      search.focus();
      hideResults();
    }
  });
  document.addEventListener("focusin", event => {
    if (!event.target.closest(".find")) hideResults();
  });
  document.addEventListener("pointerdown", event => {
    if (!event.target.closest(".find")) hideResults();
  });
  document.addEventListener("keydown", event => {
    if (event.key === "/" && !sourceDialog.open && !event.target.closest("input, select, textarea, [contenteditable]")) {
      event.preventDefault();
      search.focus();
    }
  });
  document.getElementById("show-sources").addEventListener("click", () => sourceDialog.showModal());
  const sourceList = document.getElementById("source-list");
  for (const source of sourcePages) {
    const title = html("h3");
    title.append(link(source.name, source.url));
    sourceList.append(title);
    paragraph(sourceList, source.description);
  }
  paragraph(sourceList, "Only solid arrows contribute to ZFC proof paths. For countermodels, compare any two characteristics in order.");
}

async function readData(path) {
  const response = await fetch(new URL(path, import.meta.url));
  if (!response.ok) throw new Error("Could not load " + path + " (" + response.status + ")");
  return response.json();
}

async function init() {
  const [layered, extended, cichon] = await Promise.all([
    readData("layered-data.json"),
    readData("extended-data.json"),
    readData("cichon-data.json"),
  ]);
  nodes = new Map(extended.nodes.map(node => [node.id, node]));
  relations = extended.relations;
  views = { layered, extended: { viewBox: [0, 0, 1120, 720], ...extended }, cichon };
  modelPanel = createModelPanel({
    panel: document.getElementById("models"),
    nodes: extended.nodes,
    relations,
    onChange: updateModelBadges,
  });
  configureControls();
  renderQuestions();
  setView("layered");
}

async function shareExplorer() {
  const url = new URL("index.html", window.location.href).href;
  const status = document.getElementById("share-status");
  status.textContent = "";

  if (typeof navigator.share === "function") {
    try {
      await navigator.share({ title: document.title, url });
      return;
    } catch (error) {
      if (error.name === "AbortError") return;
    }
  }

  if (navigator.clipboard?.writeText) {
    try {
      await navigator.clipboard.writeText(url);
      status.textContent = "Link copied.";
      return;
    } catch {
      // The browser can block clipboard access.
    }
  }

  const field = document.getElementById("share-url");
  field.value = url;
  document.getElementById("share-dialog").showModal();
  field.select();
}

document.getElementById("share-site")?.addEventListener("click", shareExplorer);

init().catch(error => {
  document.getElementById("diagram-meta").textContent = "The diagram data could not be loaded.";
  console.error(error);
});
