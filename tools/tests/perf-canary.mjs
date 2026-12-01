// tools/tests/perf-canary.mjs — канарейка скорости (TEST.DET.2): видна регрессия времени и «перестала браться», сборку не роняет.
//   node tools/tests/perf-canary.mjs [--baseline tools/tests/perf-baseline.json] [--save] [--reps 1] [--warn-ratio 2]
//        [--warn-steps 1.5] [--tasks tools/tests/perf-canary-tasks.tsv] [--exe <Lisp.exe>] [--limit-mult M] [--md] [--timeout-min 20]
// Зачем. Тесты TEST.DET получили большой бюджет и больше не замечают замедления кода (r168 → r171: 38 задач главы 4,
// бравшихся за 5–6 с, перестали браться — ни один тест не покраснел). Канарейка гоняет фиксированный набор задач с
// УМОЛЧАНИЯМИ движка (бюджеты как у стенда): 11 задач тестов TEST.DET и 16 задач корпуса (по пилотам r168/r171, разные главы;
// 4 из них — потери главы 4, их статус в базе «не берётся»). Задачи — tools/tests/perf-canary-tasks.tsv (столбцы name, group, input,
// … пилот мс — справочно). Каждая задача — math-eval "integrate(<вход>, x)", один процесс Lisp.exe, после прогрева (загрузка правил
// вне замера). Статус: answer (ответ без integrate) | unknown | error.
// Машинная независимость. Миллисекунды Qedra и локальной машины различаются в разы, поэтому сравнивается не мс, а отношение
// к «метроному» ТОГО ЖЕ прогона — чистому циклу интерпретатора (fib 25, не зависит от кода integrate/rubi):
//     отн = мс_задачи / мс_метронома;   отношение = отн_сейчас / отн_в_базе.
// База (perf-baseline.json) хранит мс и мс метронома своей машины; её можно снять где угодно (--save), CI пересчёт не требует.
// Предел метода: замедление самого интерпретатора метроном тоже замедлит и скроет — оно видно лишь по абсолютным мс и по тестам
// самого интерпретатора. Метроном — минимум из 6 замеров (3 до и 3 после набора); задача — минимум из --reps прогонов.
// Предупреждение: отношение > --warn-ratio (2) при мс ≥ 300; либо в базе задача бралась (answer), а теперь нет.
// Информация (не предупреждение): задача, не бравшаяся в базе, теперь берётся. Выход всегда 0; при --md — таблица Markdown
// (для $GITHUB_STEP_SUMMARY), при GITHUB_ACTIONS — ещё и аннотации ::warning::.
// Шаги (STEPS.COUNT.1): рядом с мс — число шагов интерпретатора (eval + builtins + match; builtin step-count) и процессорное время.
// Шаги детерминированы (одинаковы на любой машине, в Debug и Release, под нагрузкой), поэтому сравниваются с базой точно, без
// метронома; предупреждение «ШАГОВ БОЛЬШЕ» — рост > --warn-steps (1,5) у задачи, бравшейся и в базе, и теперь. Лимитов по шагам нет.
// Искусственное замедление для проверки: --limit-mult 0.25 (все лимиты каскада и Rubi ×0,25 → задачи обрываются).
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.join(here, '..', '..');
const args = process.argv.slice(2);
const opt = (n, d) => { const i = args.indexOf(n); return i >= 0 ? args[i + 1] : d; };
const flag = (n) => args.includes(n);
// Release по умолчанию: тестируем и меряем то, что поставляется (CI Qedra собирает только Release; Debug ≈ 4,5× медленнее)
const exe = opt('--exe', path.join(repoRoot, 'src', 'Lisp.Host', 'bin', 'Release', 'net10.0', process.platform === 'win32' ? 'Lisp.exe' : 'Lisp'));
const tasksPath = opt('--tasks', path.join(here, 'perf-canary-tasks.tsv'));
const basePath = opt('--baseline', path.join(here, 'perf-baseline.json'));
const reps = Math.max(1, Number(opt('--reps', 1)));
const warnRatio = Number(opt('--warn-ratio', 2));
const warnSteps = Number(opt('--warn-steps', 1.5));
const mult = Number(opt('--limit-mult', 1));
const timeoutMin = Number(opt('--timeout-min', 20));
const md = flag('--md'), save = flag('--save');
const MIN_MS = 300;

const NL = '\n', TAB = '\t';
const lines = (t) => t.split(NL).map((l) => (l.endsWith('\r') ? l.slice(0, -1) : l)).filter(Boolean);
const tasks = lines(fs.readFileSync(tasksPath, 'utf8')).slice(1).map((l) => {
  const c = l.split(TAB);
  return { name: c[0], group: c[1], input: c[2], pilot: c[4] ? Number(c[4]) : null };
});

const driver = `
(define (pc-fib n) (if (< n 2) n (+ (pc-fib (- n 1)) (pc-fib (- n 2)))))
(define (pc-metro)
  (let ((t0 (clock-us)))
    (pc-fib 25)
    (quotient (- (clock-us) t0) 1000)))
(define (pc-metro3) (min (pc-metro) (pc-metro) (pc-metro)))
(define (pc-scale! m)
  (set! integrate::int-time-limit (* m integrate::int-time-limit))
  (set! integrate::int-rubi-time-limit (* m integrate::int-rubi-time-limit))
  (set! integrate::int-rubi-ne-time-limit (* m integrate::int-rubi-ne-time-limit))
  (set! integrate::int-rubi-doubt-time-limit (* m integrate::int-rubi-doubt-time-limit))
  (set! integrate::int-rubi-nested-time-limit (* m integrate::int-rubi-nested-time-limit))
  (set! integrate::int-ansatz-time-limit (* m integrate::int-ansatz-time-limit))
  (set! integrate::int-blake-time-limit (* m integrate::int-blake-time-limit))
  (set! integrate::int-heur-time-limit (* m integrate::int-heur-time-limit))
  (set! integrate::int-subst-time-limit (* m integrate::int-subst-time-limit))
  (set! integrate::int-dimensional-time-limit (* m integrate::int-dimensional-time-limit))
  (set! integrate::int-rs-radical-time-limit (* m integrate::int-rs-radical-time-limit))
  (set! rubi::rubi-time-limit (* m rubi::rubi-time-limit)))
(define (pc-one line)
  (let* ((p (string-split line "\\t"))
         (name (car p)) (input (cadr p))
         (z (step-count-reset!))
         (c0 (cpu-us))
         (t0 (clock-us))
         (r (try (math-eval (string-append "integrate(" input ", x)")) (lambda (e) (list (quote pc-error) e))))
         (ms (quotient (- (clock-us) t0) 1000))
         (cpu (quotient (- (cpu-us) c0) 1000))
         (sc (step-count))
         (st (cond ((and (pair? r) (equal? (car r) (quote pc-error))) "error")
                   ((or (not r) (equal? r (quote unknown))) "unknown")
                   ((contains-sym? r (quote integrate)) "unknown")
                   (else "answer"))))
    ; шаги (STEPS.COUNT.1): eval, builtins, match, total; tries — попытки правил Rubi последнего вызова движка (сбрасываются на задачу)
    (display (string-append "T\\t" name "\\t" st "\\t" (to-string ms) "\\t" (to-string cpu) "\\t"
                            (to-string (cdr (assoc (quote eval) sc))) "\\t" (to-string (cdr (assoc (quote builtins) sc))) "\\t"
                            (to-string (cdr (assoc (quote match) sc))) "\\t" (to-string (cdr (assoc (quote total) sc))) "\\t"
                            (to-string rubi::*rubi-tries*)))
    (newline)))
(define (pc-run path reps m)
  (let ((t0 (clock-us)))
    (math-eval "integrate(x*sin(x), x)")
    (rubi-integrate 1 (quote x))
    (display (string-append "W\\t" (to-string (quotient (- (clock-us) t0) 1000)))) (newline))
  (if (not (= m 1)) (pc-scale! m))
  (let ((m1 (pc-metro3))
        (ls (filter (lambda (l) (> (string-length l) 0))
                    (map (lambda (l) (if (and (> (string-length l) 0) (equal? (substring l (- (string-length l) 1)) "\\r"))
                                         (substring l 0 (- (string-length l) 1)) l))
                         (string-split (read-text-file path) (format "~%"))))))
    (let loop ((i 0))
      (if (< i reps) (begin (for-each pc-one ls) (loop (+ i 1)))))
    (display (string-append "M\\t" (to-string (min m1 (pc-metro3))))) (newline)))
`;

fs.mkdirSync(path.join(repoRoot, '.probe'), { recursive: true });
const tmp = fs.mkdtempSync(path.join(repoRoot, '.probe', 'canary-'));
const drvFile = path.join(tmp, 'driver.lisp').split(path.sep).join('/');
const taskFile = path.join(tmp, 'tasks.tsv').split(path.sep).join('/');
fs.writeFileSync(drvFile, driver);
fs.writeFileSync(taskFile, tasks.map((t) => [t.name, t.input.replace(/[\t\r\n]+/g, ' ')].join(TAB)).join(NL) + NL);

const t0 = Date.now();
// на Linux (CI) исполняемого файла может не быть — тогда dotnet Lisp.dll из того же каталога
const [cmd, pre] = fs.existsSync(exe) ? [exe, []] : ['dotnet', [path.join(path.dirname(exe), 'Lisp.dll')]];
const r = spawnSync(cmd, [...pre, drvFile, '-e', `(pc-run "${taskFile}" ${reps} ${mult})`], { encoding: 'utf8', timeout: timeoutMin * 60000, maxBuffer: 64 << 20, windowsHide: true, cwd: repoRoot });
fs.rmSync(tmp, { recursive: true, force: true });
const secs = Math.round((Date.now() - t0) / 1000);

const cur = new Map(); let metro = null, warm = null;
for (const l of lines(r.stdout ?? '')) {
  const c = l.split(TAB);
  if (c[0] === 'T' && c.length >= 4) {
    const ms = Number(c[3]), p = cur.get(c[1]);
    // STEPS.COUNT.1: шаги — детерминированы, берутся из ПЕРВОГО прогона задачи (при --reps > 1 кэши уже тёплые, шаги меньше)
    const st = c.length >= 10 ? { cpu: Number(c[4]), eval: Number(c[5]), builtins: Number(c[6]), match: Number(c[7]), steps: Number(c[8]), tries: Number(c[9]) } : {};
    if (!p) cur.set(c[1], { status: c[2], ms, ...st });
    else if ((c[2] === 'answer' && (p.status !== 'answer' || ms < p.ms)) || (p.status !== 'answer' && c[2] !== 'answer' && ms < p.ms))
      cur.set(c[1], { ...st, ...{ status: c[2], ms, eval: p.eval, builtins: p.builtins, match: p.match, steps: p.steps, tries: p.tries } });
  } else if (c[0] === 'M') metro = Number(c[1]);
  else if (c[0] === 'W') warm = Number(c[1]);
}

const out = [];
const say = (s) => { out.push(s); console.log(s); };
if (!metro || cur.size === 0) {
  say(`perf-canary: прогон не дал результатов (код ${r.status}, ${r.error ? r.error.message : 'нет вывода'}) — предупреждение, сборка не падает`);
  if (process.env.GITHUB_ACTIONS) console.log('::warning::perf-canary: прогон не дал результатов');
  process.exit(0);
}

if (save) {
  const o = { note: 'база канарейки скорости: tools/tests/perf-canary.mjs --save; сравнение — по отношению к метроному (fib 25) того же прогона',
    taken: new Date().toISOString().slice(0, 10), host: process.platform + ' ' + (process.env.COMPUTERNAME ?? process.env.HOSTNAME ?? ''),
    sha: spawnSync('git', ['-C', repoRoot, 'rev-parse', '--short', 'HEAD'], { encoding: 'utf8' }).stdout.trim(), reps, metronome_ms: metro,
    tasks: Object.fromEntries(tasks.map((t) => [t.name, cur.get(t.name) ?? { status: 'missing', ms: 0 }])) };
  fs.writeFileSync(basePath, JSON.stringify(o, null, 1) + NL);
  say(`база записана: ${basePath} (метроном ${metro} мс, задач ${cur.size}, reps ${reps})`);
}

let base = null;
try { base = JSON.parse(fs.readFileSync(basePath, 'utf8')); } catch { /* нет базы — таблица без отношений */ }

const warns = [], infos = [];
const rows = tasks.map((t) => {
  const c = cur.get(t.name) ?? { status: 'missing', ms: 0 };
  const b = base?.tasks?.[t.name];
  let ratio = null, note = '', sratio = null;
  // шаги (STEPS.COUNT.1): точное сравнение, без метронома; предупреждение — рост > --warn-steps (×1,5) у задач, бравшихся и тогда, и теперь
  if (b?.steps > 0 && c.steps > 0) sratio = c.steps / b.steps;
  if (sratio && sratio > warnSteps && c.status === 'answer' && b.status === 'answer') {
    note = 'ШАГОВ БОЛЬШЕ'; warns.push(`${t.name}: шагов ${b.steps} → ${c.steps}, ×${sratio.toFixed(2)} > ${warnSteps}`);
  }
  if (b && c.status === 'answer' && b.status === 'answer' && base.metronome_ms) {
    ratio = (c.ms / metro) / (b.ms / base.metronome_ms);
    if (ratio > warnRatio && Math.max(c.ms, b.ms) >= MIN_MS) { note = 'МЕДЛЕННЕЕ'; warns.push(`${t.name}: ${b.ms} → ${c.ms} мс, отношение к метроному ×${ratio.toFixed(2)} > ${warnRatio}`); }
  } else if (b && b.status === 'answer' && c.status !== 'answer') {
    note = 'ПЕРЕСТАЛА БРАТЬСЯ'; warns.push(`${t.name}: в базе бралась (${b.ms} мс), теперь ${c.status} (${c.ms} мс)`);
  } else if (b && b.status !== 'answer' && c.status === 'answer') {
    note = 'теперь берётся'; infos.push(`${t.name}: в базе ${b.status}, теперь берётся за ${c.ms} мс`);
  }
  return { t, c, b, ratio, sratio, note };
});

say(`perf-canary: ${tasks.length} задач, ${reps} прогон(ов), ${secs} с, метроном ${metro} мс (база: ${base ? base.metronome_ms + ' мс, ' + base.taken + ' ' + base.sha : 'нет'}), прогрев ${warm} мс${mult !== 1 ? `, лимиты ×${mult}` : ''}`);
if (md) {
  say('');
  say('| задача | группа | статус | мс | cpu мс | база мс | отношение | шаги | база шаги | отн. шагов | попытки Rubi | пилот r171 мс | пометка |');
  say('|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|');
  for (const x of rows) say(`| ${x.t.name} | ${x.t.group} | ${x.c.status} | ${x.c.ms} | ${x.c.cpu ?? ''} | ${x.b ? x.b.ms : ''} | ${x.ratio ? '×' + x.ratio.toFixed(2) : ''} | ${x.c.steps ?? ''} | ${x.b?.steps ?? ''} | ${x.sratio ? '×' + x.sratio.toFixed(2) : ''} | ${x.c.tries ?? ''} | ${x.t.pilot ?? ''} | ${x.note} |`);
} else {
  say(['задача'.padEnd(52), 'статус'.padEnd(8), 'мс'.padStart(7), 'cpu мс'.padStart(7), 'база мс'.padStart(8), 'отношение'.padStart(10), 'шаги'.padStart(11), 'база шаги'.padStart(11), 'отн.шагов'.padStart(10), 'пилот мс'.padStart(9), 'пометка'].join(' '));
  for (const x of rows) say([x.t.name.slice(0, 52).padEnd(52), x.c.status.padEnd(8), String(x.c.ms).padStart(7), String(x.c.cpu ?? '').padStart(7), String(x.b ? x.b.ms : '').padStart(8), (x.ratio ? '×' + x.ratio.toFixed(2) : '').padStart(10), String(x.c.steps ?? '').padStart(11), String(x.b?.steps ?? '').padStart(11), (x.sratio ? '×' + x.sratio.toFixed(2) : '').padStart(10), String(x.t.pilot ?? '').padStart(9), x.note].join(' '));
}
say('');
for (const w of warns) { say(`ПРЕДУПРЕЖДЕНИЕ: ${w}`); if (process.env.GITHUB_ACTIONS) console.log(`::warning::perf-canary: ${w}`); }
for (const i of infos) say(`информация: ${i}`);
say(warns.length ? `итог: предупреждений ${warns.length} (сборка не падает)` : 'итог: предупреждений нет');
process.exit(0);
