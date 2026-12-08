// Shared by Studio and VS Code. Compiler and source text never become HTML.
const node = (tag, cls, text) => {
  const n = document.createElement(tag);
  if (cls) n.className = cls;
  if (text != null) n.textContent = String(text);
  return n;
};
const labels = {
  ready: 'Static OK', blocked: 'Blocked', incomplete: 'Empty',
  checked: 'Checked in Lean', not_checked: 'Not checked in Lean',
  not_executed: 'Not run', planned: 'Not run', verified: 'Verified in Lean',
  conditional: 'Conditional', cited: 'Cited', declared: 'Declared',
  calculated: 'Calculated', simulated: 'Estimate', refuted: 'Refuted',
  unresolved_obligation: 'Unresolved', backend_error: 'Check failed', needs_lean: 'Needs Lean',
};
const words = status => labels[status] || String(status).replaceAll('_', ' ');
const viewStates = new WeakMap();
function action(text, callback, cls = '') {
  const b = node('button', 'goal-action ' + cls, text);
  b.type = 'button';
  b.addEventListener('click', e => { e.stopPropagation(); callback(); });
  return b;
}
function list(box, title, entries, render = x => node('li', '', x)) {
  if (!entries?.length) return;
  const details = node('details', 'goal-section');
  details.append(node('summary', '', title + ' (' + entries.length + ')'));
  const ul = node('ul');
  entries.forEach(item => ul.append(render(item)));
  details.append(ul);
  box.append(details);
}
function valuePreview(value) {
  return JSON.stringify(value, (_key, v) => Array.isArray(v) && v.length > 20
    ? [...v.slice(0, 20), '… ' + (v.length - 20) + ' more entries'] : v, 2);
}
const mathematical = text => text.replaceAll('<=', '≤').replaceAll('>=', '≥');

export function renderGoals(host, snapshot, options = {}) {
  const {focus, pin, onPin = () => {}, onReveal = () => {}, onRun = () => {},
    execution, history, stale = false, running = false, updating = false, showRun = true, error} = options;
  const saved = viewStates.get(host) || {expanded: new Map(), scroll: 0};
  const folds = [...host.querySelectorAll('details[data-fold]')];
  if (folds.length) {
    saved.expanded = new Map(folds.map(d => [d.dataset.fold, d.open]));
    saved.active = new Set([...host.querySelectorAll('.goal-selected')].map(d => d.dataset.goalId));
    saved.scroll = host.scrollTop;
  }
  viewStates.set(host, saved);
  const fold = (cls, key, title, open = false) => {
    const d = node('details', cls);
    d.dataset.fold = key;
    d.open = saved.expanded.has(key) ? saved.expanded.get(key) : open;
    if (title) d.append(node('summary', '', title));
    return d;
  };
  host.replaceChildren();
  host.classList.add('goal-view');
  const toolbar = node('div', 'goal-toolbar');
  const run = action(running ? 'Running…' : 'Run', onRun);
  run.title = 'Run checks';
  run.disabled = running || updating || !snapshot?.declarations.length || snapshot.diagnostics.some(d => d.severity === 'error');
  toolbar.append(run);
  if (showRun) host.append(toolbar);
  const current = Boolean(snapshot && execution && !stale && !updating &&
    execution.source_sha256 === snapshot.source_sha256);
  if (error) host.append(node('p', 'goal-notice', error));
  if (!snapshot || updating) {
    if (!error) host.append(node('p', 'goal-notice', 'Updating goals…'));
  } else {
    const declaration = snapshot.declarations.find(d => d.name === focus);
    const atCursor = snapshot.requests.filter(g => g.id === focus ||
      g.names.includes(focus) || declaration?.requests_here?.includes(g.id));
    const pinned = [snapshot.design, ...snapshot.requests,
      ...snapshot.declarations.map(d => d.local_goal)].find(g => g?.id === pin);
    const primaryRequests = atCursor.filter(g => !pinned || g.id === pin);
    const primaryIds = new Set(primaryRequests.map(g => g.id));
    const globalHost = node('section', 'goal-global');
    const pinnedHost = node('section', 'goal-pinned');
    if (pin) {
      const line = node('div', 'goal-pin');
      line.append(node('span', '', pinned ? 'Pinned' : 'Pinned goal unavailable'));
      if (!pinned) line.append(action('Unpin', () => onPin(null)));
      pinnedHost.append(line);
      host.append(pinnedHost);
    }
    const localHost = node('section', 'goal-local');
    const primaryHost = node('section', 'goal-primary');
    host.append(localHost, primaryHost);
    const contextDetails = fold('goal-context-details', 'context:' + focus, 'Context');
    if (declaration) {
      const context = node('section', 'goal-context');
      context.append(action(declaration.name + ' : ' + declaration.type,
        () => onReveal(declaration.source)));
      if (current && Object.hasOwn(execution.values || {}, declaration.name)) {
        const recorded = fold('goal-section', 'value:' + declaration.name, 'Value');
        recorded.append(node('pre', 'goal-output', valuePreview(execution.values[declaration.name])));
        contextDetails.append(recorded);
      }
      for (const [title, names] of [['Uses', declaration.available_dependencies || declaration.dependencies],
        ['Unavailable', declaration.unavailable_dependencies || []]]) {
        if (!names.length) continue;
        const row = node('div', 'goal-links');
        row.append(node('span', '', title + ': '));
        names.forEach(name => {
          const target = snapshot.declarations.find(d => d.name === name);
          if (title === 'Unavailable') row.append(node('span', 'goal-unavailable', name));
          else row.append(action(name, () => target && onReveal(target.source)));
        });
        contextDetails.append(row);
      }
      const namesList = (title, names) => list(contextDetails, title, names, name => {
        const li = node('li');
        const target = snapshot.declarations.find(d => d.name === name);
        li.append(action(name, () => target && onReveal(target.source)));
        return li;
      });
      namesList('Earlier declarations', declaration.available || []);
      namesList('Used later', declaration.dependents.filter(name => {
        const target = snapshot.declarations.find(d => d.name === name);
        return target?.source.line >= declaration.source.end_line;
      }));
      list(contextDetails, 'Fields', Object.entries(declaration.fields), ([name, type]) => node('li', 'goal-field', name + ' : ' + type +
        (declaration.field_values?.[name] != null ? ' = ' + declaration.field_values[name] : '')));
      for (const contract of declaration.contracts || (declaration.contract ? [declaration.contract] : [])) {
        list(contextDetails, 'Derivation', contract.steps, step => node('li', '', step.conclusion));
      }
      // A request already supplies the goal for this declaration. Do not repeat
      // its local compatibility as a second open goal.
      if (pinned || atCursor.length) contextDetails.append(context);
      else localHost.append(context);
    }
    const otherRequests = snapshot.requests.filter(g => !primaryIds.has(g.id) && g.id !== pin);
    const overview = fold('goal-overview', 'requests', 'Requests (' + otherRequests.length + ')');
    const localGoal = !atCursor.length && !pinned ? declaration?.local_goal : null;
    const displayed = new Map([snapshot.design, localGoal,
      pinned?.kind === 'declaration' ? pinned : null, ...snapshot.requests].filter(Boolean).map(g => [g.id, g]));
    for (const goal of displayed.values()) {
      const design = goal.id === 'design';
      const local = goal.kind === 'declaration';
      const selected = pinned ? pin === goal.id : design ? !declaration && !primaryRequests.length
        : local || primaryIds.has(goal.id);
      const result = current && !local ? (design ? execution.design : execution.requests[goal.id]) : null;
      const matching = design || !result || JSON.stringify(result.claim) === JSON.stringify(goal.claim);
      const actual = matching ? result : null;
      const status = actual?.status || (design || local ? goal.status : goal.status === 'blocked' ? 'blocked' : 'not_executed');
      const card = fold('goal-card', goal.id, null, selected);
      card.dataset.goalId = goal.id;
      card.dataset.status = status;
      card.dataset.scope = design ? 'whole-specification' : local ? 'declaration' : 'request';
      card.classList.toggle('goal-selected', Boolean(selected));
      // Cursor movement opens the new active goal, while preserving detail folds.
      if (selected) card.open = true;
      else if (saved.active?.has(goal.id)) card.open = false;
      const summary = node('summary', 'goal-head');
      summary.append(node('span', 'goal-name', design ? 'Design' : local ? 'Compatibility' : goal.title),
        node('span', 'goal-status', (design && goal.requirements.length ? goal.requirements.length + ' · ' : '') + words(status)));
      card.append(summary);
      const body = node('div', 'goal-body');
      const tools = node('div', 'goal-links goal-tools');
      const pinButton = action(pin === goal.id ? 'Unpin' : 'Pin', () => onPin(pin === goal.id ? null : goal.id));
      pinButton.setAttribute('aria-pressed', String(pin === goal.id));
      tools.append(pinButton);
      if (goal.source) tools.append(action('Source', () => onReveal(goal.source)));
      // Pin remains the first action for keyboard users and both clients.
      body.append(tools);
      const inputs = node('div', 'goal-inputs');
      const goalDeclaration = local && snapshot.declarations.find(d => d.local_goal?.id === goal.id);
      const dependencies = local ? goalDeclaration?.available_dependencies || [] : goal.dependencies || [];
      for (const name of dependencies) {
        const input = snapshot.declarations.find(d => d.name === name);
        if (input) inputs.append(action(name + ' : ' + input.type, () => onReveal(input.source)));
      }
      if (inputs.childElementCount) body.append(inputs);
      const target = design ? 'Compatible design' : local ? goal.title.replace('Compatibility of ', '') + ' is compatible'
        : goal.operation === 'verify' ? goal.goal : goal.expression || goal.goal;
      const symbol = design || local || goal.operation === 'verify' ? '⊢' : goal.operation === 'simulate' ? '≈' : '→';
      const targetLine = node('div', 'goal-target');
      targetLine.append(node('span', 'goal-turnstile', symbol), node('span', '', mathematical(target)));
      body.append(targetLine);
      if (goal.requirements.length) {
        const obligations = node('ul', 'goal-obligations');
        goal.requirements.forEach(item => {
          const li = node('li');
          const message = action(item.message.split(/(?<=[.!?])\s/)[0], () => onReveal(item.source));
          message.title = item.code + ': ' + item.message;
          li.append(message);
          obligations.append(li);
        });
        body.append(obligations);
      }
      if (actual?.decision) body.append(node('p', 'goal-result', actual.decision.replaceAll('_', ' ')));
      if (actual?.calculation || actual?.counterexample) {
        const data = fold('goal-section', 'output:' + goal.id, actual.counterexample ? 'Counterexample' : 'Output');
        data.append(node('pre', 'goal-output', valuePreview(actual.counterexample || actual.calculation)));
        body.append(data);
      }
      if (actual?.message && ['backend_error', 'refuted', 'unresolved_obligation'].includes(status)) {
        body.append(node('p', 'goal-notice', actual.message));
      }
      const details = fold('goal-details', 'details:' + goal.id, 'Details');
      details.append(node('p', 'goal-caption', goal.goal));
      if (goal.scope) details.append(node('p', 'goal-caption', goal.scope.replaceAll('_', ' ')));
      if (local) details.append(node('p', 'goal-caption', 'Static checks · earlier dependencies'));
      if (design) {
        list(details, 'Checks', goal.checks);
        details.append(node('p', 'goal-caption', goal.declarations + ' declarations · ' + goal.contracts + ' contracts'));
        details.append(node('p', 'goal-caption', snapshot.scope_note));
      }
      list(details, 'Assumptions', goal.assumptions);
      list(details, 'Coverage', goal.coverage_notes, item => node('li', '', item.declaration + ' · ' + item.constructor + ': ' + item.note));
      list(details, 'Obligations', goal.requirements, item => node('li', '', item.code + ': ' + item.message));
      for (const item of goal.requirements) {
        list(details, item.code, item.related, related => {
          const li = node('li');
          li.append(action(related.message, () => onReveal(related.source)));
          return li;
        });
      }
      if (actual) {
        if (actual.message) details.append(node('p', 'goal-caption', actual.message));
        list(details, 'Established', actual.established);
        list(details, 'Outside Lean', Object.entries(actual.outside_lean || {}).map(([name, reason]) => name + ': ' + reason));
        if (actual.certificate) details.append(node('p', 'goal-certificate', 'Certificate: ' + actual.certificate));
      }
      body.append(details);
      card.append(body);
      if (pin === goal.id) pinnedHost.append(card);
      else if (design) globalHost.append(card);
      else if (local) localHost.append(card);
      else if (primaryIds.has(goal.id)) primaryHost.append(card);
      else overview.append(card);
    }
    if (declaration) host.append(contextDetails);
    if (globalHost.childElementCount) host.append(globalHost);
    if (otherRequests.length) host.append(overview);
  }
  const historical = execution && !current ? execution : history;
  if (historical) {
    const old = fold('goal-history', 'history', 'Previous run · stale');
    old.append(node('p', 'goal-caption', 'Source: ' + historical.source_sha256));
    old.append(node('p', '', 'Design: ' + words(historical.design.status)));
    Object.entries(historical.requests).forEach(([id, result]) => old.append(node('p', '', id + ': ' + words(result.status))));
    host.append(old);
  }
  host.scrollTop = saved.scroll;
}
