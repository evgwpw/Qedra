// Сводка .trx (dotnet test --logger trx) в Markdown для GITHUB_STEP_SUMMARY: число тестов по сборкам и все падения.
// --annotations: вместо Markdown — строки ::error на каждое падение; их видно через API check-runs
// (логи и артефакты лежат в blob-хранилище, которое из внутренней сети недоступно).
import { readdirSync, readFileSync } from 'node:fs';
import { join } from 'node:path';

const dir = process.argv[2] ?? 'TestResults';
const annotate = process.argv.includes('--annotations');
let files = [];
try { files = readdirSync(dir).filter(f => f.endsWith('.trx')); } catch { }
const attr = (s, name) => (s.match(new RegExp(`${name}="([^"]*)"`)) ?? [])[1];
const unxml = s => s.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&apos;/g, "'").replace(/&amp;/g, '&');
const escData = s => s.replace(/%/g, '%25').replace(/\r/g, '').replace(/\n/g, '%0A');
const escProp = s => escData(s).replace(/:/g, '%3A').replace(/,/g, '%2C');
const rows = [], fails = [], times = [], heavy = [], heavyMeasured = [], fileSec = new Map();
// список heavyCases — из исходника раздачи (в CI корень репозитория — текущий каталог)
let heavyCases = [];
try {
  const fs = readFileSync('tests/LispShards/LispFileTests.fs', 'utf8');
  const blk = fs.slice(fs.indexOf('heavyCases :'), fs.indexOf('let private fileWeights'));
  heavyCases = [...blk.matchAll(/"([^"]+\.lisp)", "([^"]*)", [0-9.]+/g)].map(m => ({ file: m[1], name: m[2] }));
} catch { }
for (const f of files) {
  const x = readFileSync(join(dir, f), 'utf8');
  const c = x.match(/<Counters [^>]*>/)?.[0] ?? '';
  const storage = attr(x, 'storage') ?? f;
  const asm = storage.split(/[\\/]/).pop();
  // время сборки (осколка): Times start … finish в .trx — по нему видно перекос раздачи тестов по осколкам
  const tm = x.match(/<Times [^>]*>/)?.[0] ?? '';
  const min = (Date.parse(attr(tm, 'finish')) - Date.parse(attr(tm, 'start'))) / 60000;
  const mins = Number.isFinite(min) ? min.toFixed(1) : '?';
  times.push(`${asm.replace(/\.dll$/, '')} ${mins}`);
  rows.push(`| ${asm} | ${attr(c, 'total')} | ${attr(c, 'passed')} | ${attr(c, 'failed')} | ${mins} |`);
  // TEST.DET.2: порядок выполнения в процессе (тесты осколка идут в одном процессе, статика F# общая): для каждого падения —
  // файлы, пройденные до него, и последние тесты; так нестабильное падение (rubi/S7) связывается с тем, что шло раньше
  const all = [...x.matchAll(/<UnitTestResult [^>]*>/g)].map(m => ({ name: unxml(attr(m[0], 'testName') ?? '?'), start: attr(m[0], 'startTime') ?? '' }))
    .sort((a, b) => (a.start < b.start ? -1 : a.start > b.start ? 1 : 0));
  const fileOf = n => (n.match(/file: "([^"]*)"/) ?? [])[1];
  // веса раздачи (tests/LispShards/LispFileTests.fs): секунды по файлам без тестов из heavyCases, сами heavyCases отдельно,
  // и долгие тесты (≥ 9 с) вне heavyCases — кандидаты; имя теста в trx может быть обрезано («…"···»), сверка по префиксу
  for (const m of x.matchAll(/<UnitTestResult [^>]*>/g)) {
    const name = unxml(attr(m[0], 'testName') ?? ''), fl = fileOf(name);
    const d = (attr(m[0], 'duration') ?? '0:0:0').split(':').reduce((acc, v) => acc * 60 + Number(v), 0);
    if (!fl) continue;
    const nm = name.match(/name: "(.*?)"(···)?\)$/), tn = nm ? nm[1] : name, cut = !!(nm && nm[2]);
    const hc = heavyCases.find(h => h.file === fl && (cut ? h.name.startsWith(tn) : h.name === tn));
    if (hc) heavyMeasured.push(`${fl} | ${tn} | ${d.toFixed(1)}`);
    else {
      fileSec.set(fl, (fileSec.get(fl) ?? 0) + d);
      if (d >= 9) heavy.push(`${fl} | ${tn} | ${d.toFixed(0)}`);
    }
  }
  for (const m of x.matchAll(/<UnitTestResult [^>]*outcome="Failed"[^>]*>([\s\S]*?)<\/UnitTestResult>/g)) {
    const name = unxml(attr(m[0], 'testName') ?? '?');
    const msg = unxml((m[1].match(/<Message>([\s\S]*?)<\/Message>/) ?? [])[1] ?? '').slice(0, 1500);
    const i = all.findIndex(a => a.name === name);
    const before = i < 0 ? [] : all.slice(0, i);
    const files = [...new Set(before.map(a => fileOf(a.name)).filter(Boolean))];
    const last = before.slice(-6).map(a => a.name.replace(/^LispFileTests\.Lisp-тест\(file: "([^"]*)", name: "/, '$1: ').replace(/"\)$/, '').slice(0, 90));
    fails.push({ asm, name, msg, files, last, index: i, total: all.length });
  }
}
if (annotate) {
  // время осколков — заметкой (её видно через API check-runs, как и падения)
  if (times.length) console.log(`::notice title=время осколков (мин)::${escData(times.join('; '))}`);
  const fw = [...fileSec].sort((p, q) => q[1] - p[1]).map(([f, v]) => `${f} ${v.toFixed(1)}`);
  if (fw.length) console.log(`::notice title=веса файлов (с)::${escData(fw.join('; '))}`);
  if (heavyMeasured.length) console.log(`::notice title=веса тяжёлых (с)::${escData(heavyMeasured.join(' ;; '))}`);
  if (heavy.length) console.log(`::notice title=долгие тесты вне heavyCases (с)::${escData(heavy.join(' ;; '))}`);
  for (const f of fails.slice(0, 50)) console.log(`::error title=${escProp(`${f.asm}: ${f.name}`.slice(0, 200))}::${escData(`${f.msg}\n[порядок: тест ${f.index + 1} из ${f.total}; файлы до него: ${f.files.join(', ')}; последние: ${f.last.join(' | ')}]`.slice(0, 3500))}`);
  process.exit(0);
}
console.log('| сборка | всего | прошло | упало | мин |\n|---|---|---|---|---|');
console.log(rows.join('\n') || '| (нет .trx) | | | |');
console.log(fails.length
  ? `\n## Падения (${fails.length})\n\n` + fails.map(f => `### ${f.asm}: ${f.name}\n\n\`\`\`\n${f.msg}\n\`\`\`\n\n`
      + `Порядок в процессе: тест ${f.index + 1} из ${f.total}; файлы до него: ${f.files.join(', ') || '—'}; последние тесты: ${f.last.join(' | ') || '—'}`).join('\n\n')
  : '\nПадений нет.');
