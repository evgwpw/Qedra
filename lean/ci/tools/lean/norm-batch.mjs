// LEAN.NORM: второй проход прямо на раннере — переписывает пакеты пилота закрывателем.
// Запуск (в CI, после unpack): node tools/lean/norm-batch.mjs lean/pilot/shard-0001.lean ...
// Для каждой теоремы пакета вызывает closeTheorem (normlib) и подменяет её блок закрытым;
// index.jsonl получает поля norm/bases/nz/nzSources, рядом пишется norm-summary.json.
//
// Lisp для шага C (poly-quotient) берётся из LISP_EXE (в CI — собранный Qedra/Lisp),
// Lean — из PATH (elan) либо LEAN_BIN.
import { readFileSync, writeFileSync, mkdirSync, existsSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { closeTheorem, narrowSrc, makeLean } from './normlib.mjs';

const files = process.argv.slice(2).filter((f) => f.endsWith('.lean'));
if (!files.length) { console.error('нужны файлы пакета (*.lean)'); process.exit(2); }

const root = process.cwd();
const lisp = process.env.LISP_EXE || join(root, 'qedra', 'Lisp');
const lean = makeLean({ root, leanBin: process.env.LEAN_BIN });
const genDir = join(root, '.norm');
mkdirSync(genDir, { recursive: true });

const HDR = /\nset_option maxHeartbeats \d+ in\n/;

// пакет: шапка, блоки «set_option … in / theorem …», затем строки #print axioms
function splitPack(text) {
  const m = HDR.exec(text);
  if (!m) return null;
  const start = m.index + 1;
  const header = text.slice(0, start);
  const rest = text.slice(start);
  const axAt = rest.indexOf('\n#print axioms');
  const body = axAt >= 0 ? rest.slice(0, axAt) : rest;
  const axioms = axAt >= 0 ? rest.slice(axAt) : '';
  const blocks = body.split(/\n(?=set_option maxHeartbeats \d+ in\n)/)
    .filter((b) => /theorem qedra_int_/.test(b) && b.trim());
  return { header, blocks, axioms };
}

const blockId = (b) => {
  const m = /theorem qedra_int_([A-Za-z0-9_]+)/.exec(b);
  return m ? m[1] : null;
};

const statuses = new Map();
const bases = new Map();
const closedInfo = {};
let total = 0;
let passed = 0;

for (const f of files) {
  const text = readFileSync(f, 'utf8').replace(/\r\n/g, '\n');
  const pack = splitPack(text);
  if (!pack) { console.log(`${f}: не пакет (нет set_option maxHeartbeats) — пропуск`); continue; }
  const out = [];
  for (const b of pack.blocks) {
    total += 1;
    const id = blockId(b);
    if (!id) { out.push(b); continue; }
    const res = closeTheorem({ id, src: narrowSrc(`${pack.header}${b}`), genDir, lisp, lean });
    statuses.set(res.status, (statuses.get(res.status) || 0) + 1);
    if (res.closedSrc) {
      const at = res.closedSrc.indexOf('set_option maxHeartbeats');
      out.push((at >= 0 ? res.closedSrc.slice(at) : res.closedSrc).trimEnd());
      passed += 1;
      const k = String(res.bases);
      bases.set(k, (bases.get(k) || 0) + 1);
      closedInfo[id] = { norm: res.status, bases: res.bases, nz: res.nz, nzSources: res.nzSources || [] };
      console.log(`  ${id}: ${res.status} (связей ${res.bases})`);
    } else {
      out.push(b.trimEnd());
      closedInfo[id] = { norm: res.status, bases: res.bases, nz: res.nz, nzSources: res.nzSources || [] };
      console.log(`  ${id}: ${res.status}`);
    }
  }
  const text2 = `${pack.header}${out.join('\n')}\n${pack.axioms}`.replace(/\n{3,}/g, '\n\n');
  writeFileSync(f, text2, 'utf8');
}

// index.jsonl: добавляем к теоремам поля закрывателя
const dir = dirname(files[0]);
const idxPath = join(dir, 'index.jsonl');
if (existsSync(idxPath)) {
  const lines = readFileSync(idxPath, 'utf8').split(/\r?\n/).filter(Boolean).map((l) => {
    const r = JSON.parse(l);
    const k = String(r.theorem || '').replace(/^qedra_int_/, '').replace(/_ne$/, '');
    return { ...r, ...(closedInfo[k] || {}) };
  });
  writeFileSync(idxPath, lines.map((x) => JSON.stringify(x)).join('\n') + '\n', 'utf8');
}

const summary = {
  files: files.length, theorems: total, passed,
  statuses: Object.fromEntries([...statuses].sort((a, b) => b[1] - a[1])),
  bases: Object.fromEntries([...bases].sort((a, b) => a[0].localeCompare(b[0]))),
};
writeFileSync(join(dir, 'norm-summary.json'), JSON.stringify(summary, null, 1), 'utf8');
console.log(`norm: закрыто ${passed} из ${total} (${JSON.stringify(summary.statuses)})`);
