const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { runTests } = require('@vscode/test-electron');

const root = path.resolve(__dirname, '../../..');
const localCode = [
  path.join(os.homedir(), 'Applications/Visual Studio Code.app/Contents/MacOS/Code'),
  '/Applications/Visual Studio Code.app/Contents/MacOS/Code'
].find(file => fs.existsSync(file));
const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'statclaim-vscode-test-'));
runTests({
  vscodeExecutablePath: process.env.VSCODE_EXECUTABLE_PATH || localCode,
  extensionDevelopmentPath: path.resolve(__dirname, '..'),
  extensionTestsPath: path.join(__dirname, 'suite.js'),
  // VS Code can filter individual inherited Git config values while retaining
  // their count. The isolated host needs none of the launcher’s inline config.
  extensionTestsEnv: { STATCLAIM_TEST_ROOT: root, GIT_CONFIG_COUNT: '0' },
  launchArgs: [root, '--disable-extensions', '--disable-workspace-trust',
    '--skip-welcome', '--skip-release-notes', '--user-data-dir=' + profile]
}).catch(error => { console.error(error); process.exitCode = 1; });
