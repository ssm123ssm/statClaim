// Bundle the shared, dependency-free Studio goal renderer in the standalone VSIX.
const fs = require('node:fs');
const path = require('node:path');
const target = path.resolve(__dirname, '../media');
fs.mkdirSync(target, {recursive: true});
for (const name of ['goals.js', 'goals.css']) fs.copyFileSync(path.resolve(__dirname, '../../../studio', name), path.join(target, name));
