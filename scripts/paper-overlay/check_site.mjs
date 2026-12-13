// Load a built site with the viewer's own code, as the page does, and fail unless every
// annotation becomes an item with a box and Lean links, and every proof step finds its statement.
//
// usage: node scripts/paper-overlay/check_site.mjs SITE
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const root = path.join(process.argv[2], 'pdf-overlay');
const core = await import(pathToFileURL(path.join(root, 'viewer/viewer-core.js')));
const read = (f) => fs.readFileSync(path.join(root, f));
const json = (f) => JSON.parse(read(f));

const problems = [];
const config = core.readConfig(json('overlay.config.json'));
const generated = core.readAnnotationsBlock(json('GENERATED.json'));
const raw = read(generated.bundle.path);
if ((await core.sha256Hex(raw)) !== generated.bundle.sha256) problems.push('the bundle does not match GENERATED.json');

const origin = 'http://127.0.0.1:8000';
const files = core.parseBundle(raw.toString(), generated).map(({ annotation, path: p }) => ({
  folder: core.itemFolder(p, generated.directory), path: p, records: [annotation], url: `${origin}/${p}`,
}));
const index = core.buildIndex(files, config, { pageOrigin: origin, siteUrl: `${origin}/` });
if (!(await core.verifyPdfBytes(read('paper.pdf'), index.sha256)).ok) problems.push('paper.pdf does not match its sha256');
for (const w of index.warnings) problems.push(`viewer: ${typeof w === 'string' ? w : JSON.stringify(w)}`);

const items = [...index.items.values()];
if (items.length !== files.length) problems.push(`${files.length} annotations but ${items.length} items`);
for (const item of items) {
  if (!item.cards.length || !item.cards.every((c) => c.href && c.snippet)) problems.push(`${item.id}: no Lean link`);
  if (core.isStep(item) && !item.stepOf) problems.push(`${item.id}: proof step without its statement`);
}
const steps = items.filter(core.isStep).length;
console.log(`${items.length} items (${steps} proof steps), ${index.regions.length} regions`);
if (problems.length) {
  for (const p of problems) console.error(p);
  process.exit(1);
}
