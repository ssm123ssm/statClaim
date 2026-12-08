const vscode = require('vscode');
const fs = require('node:fs');
const path = require('node:path');
const { randomBytes } = require('node:crypto');

class GoalsView {
  constructor(context, client, states, hash) {
    Object.assign(this, { context, client, states, hash, sequence: 0, pins: new Map() });
    this.disposables = [
      vscode.window.onDidChangeActiveTextEditor(() => this.schedule()),
      vscode.window.onDidChangeTextEditorSelection(event => {
        if (event.textEditor.document === this.document) this.schedule();
      }),
      vscode.workspace.onDidChangeTextDocument(event => {
        if (event.contentChanges.length && event.document === this.document) this.schedule();
      }),
      vscode.workspace.onDidCloseTextDocument(document => {
        this.pins.delete(document.uri.toString());
        if (document === this.document) { this.document = undefined; this.schedule(); }
      }),
    ];
  }
  show() {
    if (this.panel) this.panel.reveal(vscode.ViewColumn.Beside, true);
    else {
      const shared = path.resolve(this.context.extensionPath, '../../studio');
      const assets = fs.existsSync(path.join(shared, 'goals.js')) ? shared : path.join(this.context.extensionPath, 'media');
      this.panel = vscode.window.createWebviewPanel('statclaim.goals', 'StatClaim Goals',
        { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true }, {
          enableScripts: true,
          localResourceRoots: [vscode.Uri.file(assets)],
        });
      const webview = this.panel.webview;
      const uri = name => webview.asWebviewUri(vscode.Uri.file(path.join(assets, name))).toString();
      const nonce = randomBytes(18).toString('base64');
      webview.html = `<!doctype html><html><head><meta charset="utf-8">
        <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src ${webview.cspSource}; script-src 'nonce-${nonce}' ${webview.cspSource};">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <link rel="stylesheet" href="${uri('goals.css')}"></head>
        <body><main id="goals" aria-label="Specification goals"></main>
        <script type="module" nonce="${nonce}">
          import { renderGoals } from ${JSON.stringify(uri('goals.js'))};
          const api = acquireVsCodeApi();
          const host = document.getElementById('goals');
          window.addEventListener('message', ({data}) => {
            if (data.type !== 'goals') return;
            renderGoals(host, data.snapshot, {...data,
              onPin: id => api.postMessage({type: 'pin', id}),
              onReveal: source => api.postMessage({type: 'reveal', source}),
              onRun: () => api.postMessage({type: 'run'}),
            });
            if (${this.context.extensionMode === vscode.ExtensionMode.Test}) api.postMessage({
              type: 'rendered', version: data.snapshot?.version, text: host.textContent,
              focus: data.focus,
              local: host.querySelector('.goal-local .goal-card')?.dataset.goalId,
              localStatus: host.querySelector('.goal-local .goal-card')?.dataset.status,
              globalStatus: host.querySelector('.goal-global .goal-card')?.dataset.status,
              primary: [...host.querySelectorAll('.goal-primary .goal-card')].map(e => e.dataset.goalId),
              pinned: [...host.querySelectorAll('.goal-pinned .goal-card')].map(e => e.dataset.goalId),
              overviewOpen: host.querySelector('.goal-overview')?.open,
              targets: [...host.querySelectorAll('.goal-selected .goal-target')].map(e => e.textContent),
              detailsOpen: host.querySelector('.goal-selected .goal-details')?.open,
              contextOpen: host.querySelector('.goal-context-details')?.open,
            });
          });
          api.postMessage({type: 'ready'});
        </script></body></html>`;
      this.panel.onDidDispose(() => { this.panel = undefined; ++this.sequence; clearTimeout(this.timer); });
      this.panel.onDidChangeViewState(() => this.schedule());
      webview.onDidReceiveMessage(async message => {
        if (message.type === 'ready') this.schedule();
        if (message.type === 'rendered' && this.context.extensionMode === vscode.ExtensionMode.Test) this.rendered = message;
        if (message.type === 'pin') this.pin(message.id);
        if (message.type === 'reveal' && this.document && message.source) {
          const s = message.source;
          if (![s.line, s.column, s.end_line, s.end_column].every(n => Number.isInteger(n) && n > 0)) return;
          const at = (line, column) => new vscode.Position(line - 1,
            Array.from(this.document.lineAt(line - 1).text).slice(0, column - 1).join('').length);
          if (s.line > this.document.lineCount || s.end_line > this.document.lineCount) return;
          await vscode.window.showTextDocument(this.document, { selection: new vscode.Range(
            at(s.line, s.column), at(s.end_line, s.end_column)) });
        }
        if (message.type === 'run' && this.document && !this.document.isClosed) {
          await vscode.window.showTextDocument(this.document);
          await vscode.commands.executeCommand('statclaim.verifyFile');
        }
      });
    }
    this.schedule();
  }
  pin(id) {
    if (!this.document) return;
    const snapshot = this.data?.snapshot;
    const declaration = snapshot?.declarations.find(d => d.name === this.data.focus);
    if (id === undefined) id = snapshot?.requests.find(g =>
      g.names.includes(this.data.focus) || declaration?.requests_here.includes(g.id) || g.id === this.data.focus)?.id ||
      declaration?.local_goal.id || 'design';
    const choices = [snapshot?.design, ...(snapshot?.requests || []),
      ...(snapshot?.declarations || []).map(d => d.local_goal)];
    if (id !== null && !choices.some(g => g?.id === id)) return;
    if (id === null) this.pins.delete(this.document.uri.toString());
    else this.pins.set(this.document.uri.toString(), id);
    this.schedule();
  }
  post(data) {
    this.data = {type: 'goals', ...data};
    this.panel?.webview.postMessage(this.data);
  }
  schedule() {
    clearTimeout(this.timer);
    const sequence = ++this.sequence;
    const editor = vscode.window.activeTextEditor;
    if (editor?.document.languageId === 'statclaim') this.document = editor.document;
    if (!this.panel) return;
    const document = this.document;
    if (!document || document.isClosed) {
      this.post({snapshot: null, error: 'Open a .stat document to inspect its goals.'});
      return;
    }
    const uri = document.uri.toString(), version = document.version;
    const sha256 = this.hash(document.getText());
    const state = this.states.get(uri);
    const execution = state?.report?.goal_results;
    const stale = Boolean(state?.stale || state?.version !== version || state?.sha256 !== sha256 ||
      state?.report?.source?.sha256 !== sha256);
    const position = editor?.document === document ? {
      line: editor.selection.active.line, character: editor.selection.active.character,
    } : this.position;
    this.position = position;
    const base = {execution, stale, pin: this.pins.get(uri), running: state?.status === 'checking'};
    const cached = this.data?.snapshot?.uri === uri && this.data.snapshot.version === version &&
      this.data.snapshot.source_sha256 === sha256 ? this.data.snapshot : null;
    this.post({...base, snapshot: cached, focus: cached?.focus, updating: !cached});
    this.timer = setTimeout(async () => {
      try {
        const snapshot = await this.client.sendRequest('statclaim/goals', {textDocument: {uri}, position, version});
        if (sequence !== this.sequence || document.isClosed || document.version !== version || this.document !== document) return;
        if (!snapshot || snapshot.uri !== uri || snapshot.version !== version || snapshot.source_sha256 !== sha256) return this.schedule();
        this.post({...base, snapshot, focus: snapshot.focus});
      } catch (error) {
        if (sequence === this.sequence) this.post({...base, snapshot: null, error: 'Goals unavailable: ' + error.message});
      }
    }, 70);
  }
  dispose() {
    clearTimeout(this.timer);
    ++this.sequence;
    this.panel?.dispose();
    this.disposables.forEach(item => item.dispose());
  }
}
module.exports = { GoalsView };
