import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { test } from 'node:test';
import { Window } from 'happy-dom';
import { renderGoals } from '../goals.js';

const root = new URL('../../', import.meta.url);
const python = fileURLToPath(new URL('.venv/bin/python', root));
const fixture = fileURLToPath(new URL('studio/tests/dispatch.py', root));
const source = readFileSync(new URL('examples/tutorial/01_first_claim.stat', root), 'utf8');
function dispatch(path, options = {}) {
  const reply = spawnSync(python, [fixture], {encoding: 'utf8', input: JSON.stringify({
    path, method: options.method || 'GET', body: options.body || '', backend: 'browser',
  })});
  assert.equal(reply.status, 0, reply.stderr);
  const result = JSON.parse(reply.stdout);
  return new Response(result.body, {status: result.status});
}
async function goals(text = source) {
  return (await (await dispatch('/api/compile', {method: 'POST', body: JSON.stringify({source: text})})).json()).goals;
}
async function until(predicate, message) {
  const deadline = Date.now() + 7000;
  while (!predicate()) {
    if (Date.now() > deadline) assert.fail(message);
    await new Promise(resolve => setTimeout(resolve, 20));
  }
}
function install(window) {
  for (const key of ['window', 'document', 'HTMLElement', 'HTMLInputElement', 'CSS', 'MutationObserver', 'localStorage', 'Event']) {
    globalThis[key] = key === 'window' ? window : window[key];
  }
}
function visibleText(element) {
  if (element.hidden) return '';
  if (element.tagName === 'DETAILS' && !element.open) return element.querySelector('summary').textContent;
  return [...element.childNodes].map(child => child.nodeType === 3 ? child.textContent : visibleText(child)).join(' ');
}

test('active goal stays visible with secondary information collapsed', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  const snapshot = await goals();
  renderGoals(host, snapshot, {focus: 'verification'});
  assert.equal(host.querySelectorAll('.goal-selected').length, 1);
  assert.equal(host.querySelector('.goal-local .goal-card'), null, 'no duplicate compatibility goal for a request');
  const active = host.querySelector('.goal-primary .goal-card');
  assert.equal(active.open, true);
  assert.match(visibleText(active), /⊢.*Null rejection probability ≤ 1\/20/);
  assert.equal(active.querySelector('.goal-details').open, false);
  assert.equal(host.querySelector('.goal-context-details').open, false);
  assert.equal(host.querySelector('.goal-global .goal-card').open, false);
  assert.doesNotMatch(visibleText(host), /stated assumptions|Scientific|Editing does not|No known static|well formed|guarantee scope/i);
  assert.ok(visibleText(host).length < 500, 'the active view stays compact');
  active.querySelector('.goal-details').open = true;
  renderGoals(host, snapshot, {updating: true});
  renderGoals(host, snapshot, {focus: 'verification'});
  assert.equal(host.querySelector('.goal-primary .goal-details').open, true, 'detail disclosure survives edits');
  renderGoals(host, snapshot);
  assert.match(visibleText(host), /⊢.*Compatible design/, 'the design is the visible fallback outside a declaration');
  renderGoals(host, snapshot, {focus: 'verification'});
  assert.equal(host.querySelector('.goal-global .goal-card').open, false, 'the former active design returns to its compact summary');
  host.querySelector('.goal-global .goal-card').open = true;
  renderGoals(host, snapshot, {focus: 'analysis'});
  assert.equal(host.querySelector('.goal-global .goal-card').open, true, 'manually expanded summaries stay open');
});

test('numerical goals use the DSL expression and keep the full explanation in Details', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  const demo = readFileSync(new URL('examples/goal_view.stat', root), 'utf8');
  const snapshot = await goals(demo);
  renderGoals(host, snapshot, {focus: 'estimated'});
  const active = host.querySelector('.goal-primary .goal-card');
  assert.match(visibleText(active), /≈.*simulate\(meets\(analysis=score_test, target=target\), seed=2026, runs=1000\)/);
  assert.doesNotMatch(visibleText(active), /Two-sided pooled|Monte Carlo/);
  assert.match(active.querySelector('.goal-details').textContent, /Monte Carlo/);
  renderGoals(host, snapshot, {focus: 'observed'});
  assert.match(visibleText(host.querySelector('.goal-primary .goal-card')), /→.*calculate\(result\(counts\)\)/);
});

test('shared renderer separates goals, assumptions and current or historical execution', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  document.body.append(host);
  const snapshot = await goals();
  const request = snapshot.requests[0];
  const execution = {source_sha256: snapshot.source_sha256, design: {status: 'checked'}, values: {analysis: 'snapshot value'},
    requests: {[request.id]: {status: 'verified', claim: request.claim, established: ['Bound proved']}}};
  let pin;
  renderGoals(host, snapshot, {focus: 'analysis', onPin: id => {pin = id;}});
  assert.match(host.textContent, /Design/);
  assert.match(host.querySelector('.goal-context').textContent, /analysis : Analysis/);
  assert.match(host.textContent, /1\/20/);
  assert.match(host.textContent, /Not run/);
  assert.doesNotMatch(host.textContent, /Verified in Lean/);
  host.querySelector('.goal-global .goal-card').open = false;
  renderGoals(host, snapshot, {focus: 'analysis', onPin: id => {pin = id;}});
  assert.equal(host.querySelector('.goal-global .goal-card').open, false, 'a collapsed design stays collapsed while following the cursor');
  renderGoals(host, snapshot, {updating: true});
  renderGoals(host, snapshot, {focus: 'analysis', onPin: id => {pin = id;}});
  assert.equal(host.querySelector('.goal-global .goal-card').open, false, 'typing preserves the design fold across the updating placeholder');
  const card = host.querySelector('.goal-overview .goal-card');
  assert.equal(host.querySelector('.goal-overview').open, false);
  assert.equal(host.querySelector('.goal-local .goal-card').dataset.scope, 'declaration');
  card.querySelector('.goal-action').click();
  assert.equal(pin, request.id);
  renderGoals(host, snapshot, {execution, pin});
  assert.match(host.textContent, /Verified in Lean/);
  assert.equal(host.querySelector('.goal-selected').dataset.goalId, request.id);
  renderGoals(host, snapshot, {execution, focus: 'analysis'});
  assert.match(host.querySelector('.goal-context-details').textContent, /snapshot value/);
  renderGoals(host, snapshot, {execution, stale: true});
  assert.doesNotMatch([...host.querySelectorAll('.goal-card')].map(n => n.textContent).join(''), /Verified in Lean/);
  assert.match(host.querySelector('.goal-history').textContent, /Verified in Lean/);
  renderGoals(host, await goals(source.replace('alpha=1/20', 'alpha=1/100')), {execution});
  assert.match(host.textContent, /Previous run · stale/);
  assert.match(host.textContent, /1\/100/);
  renderGoals(host, snapshot, {execution, updating: true});
  assert.equal(host.querySelectorAll('.goal-card').length, 0);
  assert.match(host.textContent, /Updating goals/);
  renderGoals(host, {...snapshot, requests: []}, {pin});
  assert.match(host.textContent, /Pinned goal unavailable/);
});

test('shared renderer rejects mismatched claims and inserts messages safely', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  const snapshot = await goals();
  const request = snapshot.requests[0];
  snapshot.design.goal = '<img src=x onerror="alert(1)">';
  renderGoals(host, snapshot, {execution: {source_sha256: snapshot.source_sha256,
    design: {status: 'not_checked'}, requests: {[request.id]: {status: 'verified', claim: {wrong: true}}}}});
  assert.equal(host.querySelectorAll('img').length, 0);
  assert.match(host.textContent, /<img/);
  assert.doesNotMatch(host.textContent, /Verified in Lean/);
  const invalid = await goals(source.replace('equal_proportions(model=study)', 'proportion_difference(model=study, value=1/10)'));
  let revealed;
  renderGoals(host, invalid, {onReveal: span => {revealed = span;}});
  const location = invalid.design.requirements.find(d => d.code === 'hypothesis_mismatch').related[0];
  const related = [...host.querySelectorAll('.goal-action')].find(b => b.textContent === location.message);
  assert.ok(related, 'a mismatched null links to its original declaration');
  related.click();
  assert.equal(revealed.line, location.source.line);
  const blocked = await goals(source.replace('fixed(', 'adaptive('));
  renderGoals(host, blocked, {focus: 'analysis'});
  const local = host.querySelector('.goal-local .goal-card');
  assert.match(visibleText(local), /sampling depends on the data/);
  assert.doesNotMatch(visibleText(local), /This is not evidence/);
  assert.match(local.querySelector('.goal-details').textContent, /This is not evidence/);
});

test('cursor focus keeps later failures global and later requests in a collapsed overview', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  const snapshot = await goals(source + '\nlet future = missing\n');
  renderGoals(host, snapshot, {focus: 'analysis'});
  assert.equal(host.querySelector('.goal-global .goal-card').dataset.status, 'blocked');
  assert.equal(host.querySelector('.goal-global .goal-card').open, false);
  const local = host.querySelector('.goal-local .goal-card');
  assert.equal(local.dataset.goalId, 'declaration:analysis');
  assert.equal(local.dataset.status, 'ready');
  assert.match(local.textContent, /analysis is compatible/);
  assert.doesNotMatch(local.textContent, /unknown_name|future/);
  assert.equal(host.querySelectorAll('.goal-primary .goal-card').length, 0);
  assert.equal(host.querySelector('.goal-overview').open, false);
  assert.equal(host.querySelector('.goal-overview .goal-card').dataset.goalId, snapshot.requests[0].id);
  const available = [...host.querySelectorAll('.goal-context-details .goal-section')].find(d => d.querySelector('summary').textContent.startsWith('Earlier declarations'));
  assert.doesNotMatch(available.textContent, /verification|claim|future/);
  assert.match(host.querySelector('.goal-context-details').textContent, /Used later/);
  renderGoals(host, snapshot, {focus: 'verification'});
  assert.equal(host.querySelector('.goal-primary .goal-card').dataset.goalId, snapshot.requests[0].id);
  assert.equal(host.querySelector('.goal-overview'), null);
});

test('pins keep downstream requests and declaration goals primary while moving the cursor', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  const snapshot = await goals();
  const requested = snapshot.requests[0];
  renderGoals(host, snapshot, {focus: 'study', pin: requested.id});
  assert.equal(host.querySelector('.goal-pinned .goal-card').dataset.goalId, requested.id);
  assert.equal(host.querySelector('.goal-pinned .goal-card').open, true);
  assert.equal(host.querySelectorAll('.goal-primary .goal-card').length, 0);
  assert.match(host.querySelector('.goal-context').textContent, /study : Model/);
  renderGoals(host, snapshot, {focus: 'study', pin: 'declaration:analysis'});
  assert.equal(host.querySelector('.goal-pinned .goal-card').dataset.goalId, 'declaration:analysis');
  assert.match(host.querySelector('.goal-pinned').textContent, /analysis is compatible/);
  assert.match(host.querySelector('.goal-pinned .goal-inputs').textContent, /design : StudyDesign/);
  assert.match(host.querySelector('.goal-pinned .goal-inputs').textContent, /null : Hypothesis/);
  renderGoals(host, snapshot, {focus: 'study'});
  assert.equal(host.querySelector('.goal-pinned'), null);
  assert.equal(host.querySelector('.goal-overview').open, false);
  renderGoals(host, snapshot, {focus: 'analysis', pin: 'request:deleted'});
  assert.match(visibleText(host), /Pinned goal unavailable/);
  assert.match(visibleText(host), /⊢.*analysis is compatible/, 'a missing pin does not hide the current goal');
});

test('forward references are unavailable locally and nested requests stay at their declaration', async t => {
  const window = new Window();
  t.after(() => window.happyDOM.close());
  install(window);
  const host = document.createElement('div');
  renderGoals(host, await goals('let first = later\nlet later = 1\n'), {focus: 'first'});
  assert.match(host.querySelector('.goal-context-details').textContent, /Unavailable: later/);
  assert.equal(host.querySelector('.goal-unavailable').tagName, 'SPAN');
  const text = source.replace('let verification = verify(claim)', 'let verification = verify(claim).status');
  const snapshot = await goals(text);
  renderGoals(host, snapshot, {focus: 'verification'});
  assert.equal(host.querySelector('.goal-primary .goal-card').dataset.goalId, snapshot.requests[0].id);
});

test('Studio keeps Goals beside Code, follows the cursor, pins across edits and checks design-only files', async t => {
  const window = new Window({url: 'http://localhost/'});
  t.after(() => window.happyDOM.close());
  install(window);
  globalThis.fetch = dispatch;
  document.body.innerHTML = readFileSync(new URL('studio/index.html', root), 'utf8').replace(/<script\b[^>]*>[\s\S]*?<\/script>/g, '');
  await import('../editor.js');
  const el = id => document.getElementById(id);
  const event = type => new window.Event(type, {bubbles: true});
  const src = el('source');
  const host = el('lessonBlocks');
  const ready = () => until(() => !host.inert && el('report').dataset.state !== 'pending', 'Studio stayed busy');
  await until(() => !el('lesson').disabled && host.querySelector('.stack'), 'Studio did not load');
  el('lesson').value = '01_first_claim.stat';
  el('lesson').dispatchEvent(event('change'));
  await ready();
  assert.equal(el('toggleGoals').textContent.trim(), 'Goals');
  assert.equal(el('showReadings').getAttribute('aria-pressed'), 'false');
  assert.equal(host.classList.contains('hide-readings'), true);
  el('showReadings').click();
  assert.equal(host.classList.contains('hide-readings'), false);
  el('showReadings').click();
  el('tab-code').click();
  assert.equal(el('panel-code').hidden, false);
  assert.equal(el('toggleGoals').getAttribute('aria-expanded'), 'true');
  el('toggleGoals').click();
  assert.equal(el('goals').hidden, true);
  el('toggleGoals').click();
  el('goalResizer').dispatchEvent(new window.KeyboardEvent('keydown', {key: 'ArrowUp', bubbles: true}));
  assert.equal(el('goalResizer').getAttribute('aria-valuenow'), '49');
  assert.match(el('goals').textContent, /Design/);
  src.setSelectionRange(src.value.indexOf('let verification'), src.value.indexOf('let verification'));
  src.dispatchEvent(event('click'));
  await until(() => el('goals').querySelector('.goal-selected'), 'cursor did not focus the requested goal');
  el('goals').querySelector('.goal-selected .goal-action').click();
  src.value = source.replace('alpha=1/20', 'alpha=1/100');
  src.dispatchEvent(event('input'));
  await ready();
  assert.equal(el('goals').querySelector('.goal-pinned .goal-card').dataset.goalId, 'request:verify:verification:1');
  assert.match(el('goals').textContent, /1\/100/);
  src.value = source.replace('fixed(', 'adaptive(').replace(/let verification[^\n]*/, '');
  src.dispatchEvent(event('input'));
  await ready();
  assert.match(el('goals').textContent, /sampling depends on the data/);
  assert.match(el('goals').textContent, /Pinned goal unavailable/);
  src.value = source.replace(/let verification[^\n]*/, '');
  src.dispatchEvent(event('input'));
  await ready();
  assert.equal(el('runChecks').disabled, false);
  el('runChecks').click();
  await until(() => /Needs Lean/.test(el('goals').textContent), 'design-only run status was missing');
  assert.doesNotMatch(el('goals').textContent, /Verified in Lean/);
  src.value = source + 'let label = "🧪"\n';
  src.dispatchEvent(event('input'));
  await ready();
  const end = src.value.length - 1;
  src.setSelectionRange(end, end);
  src.dispatchEvent(event('click'));
  assert.match(el('goals').querySelector('.goal-context').textContent, /label : string/);
});

test('source text, highlighting and line numbers stay aligned at scroll limits and after resizing', async t => {
  const window = new Window({url: 'http://localhost/'});
  t.after(() => window.happyDOM.close());
  install(window);
  globalThis.fetch = dispatch;
  let resized;
  window.ResizeObserver = class {
    constructor(callback) { resized = callback; }
    observe() {}
  };
  document.body.innerHTML = readFileSync(new URL('studio/index.html', root), 'utf8').replace(/<script\b[^>]*>[\s\S]*?<\/script>/g, '');
  await import('../editor.js?scroll-limits');
  const src = document.getElementById('source');
  const highlight = document.getElementById('highlight');
  const gutter = document.getElementById('gutter');
  await until(() => !src.disabled && !document.getElementById('lessonBlocks').inert &&
    document.getElementById('report').dataset.state !== 'pending', 'Studio did not load');
  document.getElementById('tab-code').click();
  // happy-dom has no layout. Model native scrollbar space and scroll clamping:
  // without matching viewports the overlays stop 15px before the textarea.
  let viewportHeight = 220, viewportWidth = 320;
  Object.defineProperties(src, {
    clientHeight: {get: () => viewportHeight}, clientWidth: {get: () => viewportWidth},
  });
  for (const layer of [highlight, gutter]) {
    let top = 0, left = 0;
    Object.defineProperties(layer, {
      scrollTop: {get: () => top, set: value => { top = Math.min(value, 624 - (parseFloat(layer.style.height) || 220)); }},
      scrollLeft: {get: () => left, set: value => { left = Math.min(value, 800 - (parseFloat(layer.style.width) || 320)); }},
    });
  }
  const assertAligned = () => {
    assert.equal(highlight.scrollTop, src.scrollTop, 'highlighting reaches the caret at the bottom');
    assert.equal(gutter.scrollTop, src.scrollTop, 'line numbers reach the same bottom offset');
    assert.equal(highlight.scrollLeft, src.scrollLeft, 'highlighting reaches the caret on the right');
  };
  const scrollToEnd = () => {
    src.scrollTop = 624 - viewportHeight;
    src.scrollLeft = 800 - viewportWidth;
    src.dispatchEvent(new window.Event('scroll'));
    assertAligned();
  };
  scrollToEnd();
  viewportHeight -= 15; viewportWidth -= 15;
  scrollToEnd();
  viewportHeight -= 40; viewportWidth -= 60;
  src.scrollTop = 624 - viewportHeight; src.scrollLeft = 800 - viewportWidth;
  resized();
  assertAligned();
  viewportHeight = 220; viewportWidth = 320;
  resized();
  scrollToEnd();
});
