// LEAN.NORM — библиотека закрывателя одной теоремы (карточка docs/tasks/lean-2026-11-29-norm.md).
// Вход — текст сертификата из генератора (шапка + theorem), выход — закрытый текст или статус.
// Используется norm.mjs (стенд 8+8) и pilot.mjs (второй проход в пилоте).
//
// Проходы (второй запускается только если обычный сертификат не закрылся):
//   P  — те же тактики, но field_simp с discharger'ом «trace_state; fail»: печатает
//        ТОЧНЫЕ побочные цели вида `⊢ d ≠ 0` (печатная форма важна: assumption сопоставляет
//        синтаксически);
//   A1 — have nz_i : d_i ≠ 0 (мост из гипотез) + field_simp (discharger := assumption) + ring_nf;
//   C  — частное числителя цели по связям sq^b = база считается в Lisp (poly-quotient);
//   A  — A1 + linear_combination (norm := ring_nf) (c) * hq1L.
//
// Почему нельзя свой discharger с intro: Mathlib/Tactic/FieldSimp.lean, parseDischarger
// прогоняет тактику через synthesizeUsing'; тактика с intro не даёт терм доказательства,
// побочная цель остаётся, и field_simp молча оставляет дробь в главной цели.
import { readFileSync, writeFileSync, readdirSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { join } from 'node:path';

// Узкие импорты вместо `import Mathlib` — как у стенда (быстрее проверка пакета)
export const NARROW = [
  'import Mathlib.Analysis.Complex.Trigonometric',
  'import Mathlib.Analysis.SpecialFunctions.ExpDeriv',
  'import Mathlib.Analysis.SpecialFunctions.Log.Deriv',
  'import Mathlib.Analysis.SpecialFunctions.Pow.Real',
  'import Mathlib.Analysis.SpecialFunctions.Pow.Deriv',
  'import Mathlib.Analysis.SpecialFunctions.Sqrt',
  'import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv',
  'import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv',
  'import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv',
  'import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp',
  'import Mathlib.Tactic',
].join('\n');

// шапка генератора начинается ровно с `import Mathlib` (одна строка); узкую шапку не трогаем,
// иначе NARROW подставится второй раз и в файле появятся дубли импортов
export function narrowSrc(s) {
  const wide = 'import Mathlib\n';
  let t = s.startsWith(wide) ? NARROW + s.slice(wide.length) : s;
  const at = t.indexOf('theorem qedra_int_');
  if (at > 0 && !t.slice(0, at).includes('maxHeartbeats')) {
    t = `${t.slice(0, at)}set_option maxHeartbeats 200000 in\n${t.slice(at)}`;
  }
  return t;
}

const flat = (s) => s.replace(/\\s*\n\s*/g, ' ').trim();
const uni = (s) => s.replace(/([A-Za-z0-9_]+|\))⁻¹/g, '$1^(-1)');
function invToDiv(s) {
  let i;
  while ((i = s.indexOf('^(-1)')) >= 0) {
    let j = i - 1;
    let grouped = false;
    if (s[j] === ')') {
      grouped = true;
      let d = 0;
      while (j >= 0) {
        if (s[j] === ')') d += 1;
        else if (s[j] === '(') { d -= 1; if (d === 0) break; }
        j -= 1;
      }
    } else { while (j >= 0 && /[A-Za-z0-9_]/.test(s[j])) j -= 1; }
    const start = grouped ? j : j + 1;
    s = `${s.slice(0, start)}(1/(${s.slice(start, i)}))${s.slice(i + 5)}`;
  }
  return s;
}
const KS = ['(1 / 2 : ℝ)', '(1 / 4 : ℝ)', '(1 / 8 : ℝ)', '(1 : ℝ)', '(2 : ℝ)', '(4 : ℝ)', '(8 : ℝ)'];

// Численная сверка печатных форм: побочная цель nz и пара условий atanh 1∓A/D
// записаны разными деревьями (sq_i против радикалов), поэтому пару ищем по значениям
// в трёх точках x. Разбор — только числа, x, sqN, + - * / ^.
function evalPrinted(text, env) {
  const s = text.replace(/\(\s*([^()]*?)\s*:\s*ℝ\s*\)/g, '$1');
  let i = 0;
  const skip = () => { while (i < s.length && /\s/.test(s[i])) i += 1; };
  const atom = () => {
    skip();
    if (s[i] === '(') { i += 1; const v = expr(); skip(); if (s[i] === ')') i += 1; return v; }
    const m = /^[A-Za-z][A-Za-z0-9_]*/.exec(s.slice(i));
    if (m) {
      i += m[0].length;
      if (!(m[0] in env)) throw new Error(`имя ${m[0]}`);
      return env[m[0]];
    }
    const n = /^\d+(?:\.\d+)?/.exec(s.slice(i));
    if (!n) throw new Error(`число в «${s.slice(i, i + 20)}»`);
    i += n[0].length;
    return parseFloat(n[0]);
  };
  const power = () => { const b = atom(); skip(); if (s[i] === '^') { i += 1; return Math.pow(b, unary()); } return b; };
  const unary = () => { skip(); if (s[i] === '-') { i += 1; return -unary(); } return power(); };
  const term = () => {
    let v = unary();
    for (;;) {
      skip();
      if (s[i] === '*') { i += 1; v *= unary(); } else if (s[i] === '/') { i += 1; v /= unary(); } else return v;
    }
  };
  function expr() {
    let v = term();
    for (;;) {
      skip();
      if (s[i] === '+') { i += 1; v += term(); } else if (s[i] === '-') { i += 1; v -= term(); } else return v;
    }
  }
  return expr();
}

// типы гипотез теоремы (по сгенерированному тексту: там полные пометки (1 : ℝ))
function binderTypes(src) {
  const out = new Map();
  for (const m of src.matchAll(/\(h(\d+) : /g)) {
    let d = 1;
    let k = m.index + m[0].length;
    for (; k < src.length; k += 1) {
      if (src[k] === '(') d += 1;
      else if (src[k] === ')') { d -= 1; if (d === 0) break; }
    }
    out.set(`h${m[1]}`, src.slice(m.index + m[0].length, k));
  }
  return out;
}

// «((1 : ℝ) - (A) / (D)) ≠ 0» → { sign, A, D }
function parseAtanhPair(t) {
  const tail = ') ≠ 0';
  if (!t.startsWith('((') || !t.endsWith(tail)) return null;
  const body = t.slice(1, t.length - tail.length);
  let rest;
  if (body.startsWith('(1 : ℝ) - ')) rest = body.slice('(1 : ℝ) - '.length);
  else if (body.startsWith('(1 : ℝ) + ')) rest = body.slice('(1 : ℝ) + '.length);
  else return null;
  const close = (v, at) => {
    let d = 0;
    for (let k = at; k < v.length; k += 1) {
      if (v[k] === '(') d += 1;
      else if (v[k] === ')') { d -= 1; if (d === 0) return k; }
    }
    return -1;
  };
  // правая часть «-» печатается в скобках: 1 - ((A) / (D)) — снимаем внешние скобки
  const strip = (v) => {
    let w = v;
    while (w.startsWith('(')) {
      const c = close(w, 0);
      if (c !== w.length - 1) break;
      w = w.slice(1, c);
    }
    return w;
  };
  rest = strip(rest);
  if (!rest.startsWith('(')) return null;
  const c1 = close(rest, 0);
  if (c1 < 0) return null;
  const A = rest.slice(1, c1);
  rest = rest.slice(c1 + 1);
  if (!rest.startsWith(' / ')) return null;
  rest = rest.slice(' / '.length);
  const D = strip(rest);
  if (!D) return null;
  return { sign: body.startsWith('(1 : ℝ) - ') ? '-' : '+', A, D };
}

// Закрывает одну теорему. src — текст сертификата (шапка + theorem, уже с narrowSrc).
// Результат: { status, closedSrc?, bases, nz, comb }.
export function closeTheorem({ id, src, genDir, lisp, lean, debug = false }) {
  const first = src.indexOf('  first\n');
  const byAt = src.indexOf('.congr_deriv (by\n', first);
  const endAt = src.indexOf('\n  )\n', byAt);
  if (first < 0 || byAt < 0 || endAt < 0) {
    return { status: 'not-chain-eligible', bases: 0, nz: 0 };
  }
  const firstLine = src.slice(first + 8, src.indexOf('\n', first + 8));
  const rootName = firstLine.replace(/.*exact /, '').replace(/\.congr_deriv.*/, '').trim();
  let closer = src.slice(byAt + '.congr_deriv (by\n'.length, endAt);
  const ringAt = closer.indexOf('  ring_nf');
  if (ringAt < 0) return { status: 'no-ring-nf', bases: 0, nz: 0 };
  closer = closer.slice(0, ringAt + '  ring_nf'.length);

  const rels = [...closer.matchAll(/have (hq(\d+)L) : sq(\d+) \^ (\d+) = (.+?) :=/g)].map((m) => ({
    name: m[1], i: +m[2], L: +m[4],
    base: m[5].replace(/\(\s*(-?\d+(?:\s*\/\s*\d+)?)\s*:\s*ℝ\s*\)/g, '$1').replace(/\s+/g, ' ').trim(),
  }));
  if (rels.length === 0) return { status: 'no-rel-hyp', bases: 0, nz: 0 };
  const atoms = rels.map((r) => r.i).sort((a, b) => a - b);
  // порядок деления: внешний атом первым — тот, в базе которого стоят другие атомы
  const depOf = (r) => rels.filter((o) => o.i !== r.i && new RegExp(`\\bsq${o.i}\\b`).test(r.base)).map((o) => o.i);
  const order = [];
  {
    const rest = [...rels];
    while (rest.length) {
      let k = rest.findIndex((r) => !rest.some((o) => o !== r && depOf(o).includes(r.i)));
      if (k < 0) k = rest.length - 1;
      order.push(rest.splice(k, 1)[0]);
    }
  }

  const head = src.slice(0, first);
  const q = `${head}  apply ${rootName}.congr_deriv\n${closer}\n`;
  const relNames = [...new Set([...closer.matchAll(/\bhn(\d+)\b/g)].map((m) => m[0]))];
  const hyps = [...new Set([...src.matchAll(/\bh(\d+) :/g)].map((m) => `h${m[1]}`))];
  const pre = [
    q.trimEnd(),
    ...atoms.map((i) => `  have hq${i}ne : sq${i} ≠ 0 := ne_of_gt hq${i}pos`),
    `  try (simp only [${atoms.map((i) => `← hsq${i}`).join(', ')}] at hn4)`,
    '  try (have hxne : x ≠ 0 := by intro hx; rw [hx] at h6; norm_num at h6)',
    '  try rw [Real.rpow_neg_one]',
  ].join('\n');

  const write = (name, text) => { const f = join(genDir, `${name}.lean`); writeFileSync(f, `${text}\n`, 'utf8'); return f; };

  // P: точные побочные цели field_simp
  const pf = write(`${id}-p`, `${pre}\n  field_simp (discharger := (trace_state; fail "disch"))\n`);
  const pr = lean(pf);
  // провал запуска Lean нельзя превращать в «нет побочных целей» — иначе проход молча теряется
  if (pr.error) {
    return { status: `no-lean: ${pr.error.message}`, bases: order.length, nz: 0 };
  }
  const ptext = (pr.stdout || '') + (pr.stderr || '');
  if (debug) console.error(`${id}: P код ${pr.status}, выход ${ptext.length} симв.: ${ptext.slice(0, 300)}`);
  const uniqGoals = [...new Set([...ptext.matchAll(/^\s*⊢ (.+?≠ 0)\s*$/gm)].map((m) => m[1].trim()))];
  if (uniqGoals.length === 0) return { status: 'no-side-goals', bases: order.length, nz: 0 };

  // hxne создаётся только при наличии h6 (см. pre), иначе имя неизвестно и first падает
  const cand = [...new Set([...relNames, ...hyps, ...atoms.map((i) => `hq${i}ne`),
    ...(hyps.includes('h6') ? ['hxne'] : [])])];
  const binder = binderTypes(src);
  // пары условий «1 - A/D ≠ 0» и «1 + A/D ≠ 0»: из них D² - A² = (D-A)(D+A) ≠ 0
  const pairMap = new Map();
  for (const [name, type] of binder) {
    const pp = parseAtanhPair(type);
    if (!pp) continue;
    const k = `${pp.A}|${pp.D}`;
    const e = pairMap.get(k) || { A: pp.A, D: pp.D, minus: null, plus: null };
    if (pp.sign === '-') e.minus = name; else e.plus = name;
    pairMap.set(k, e);
  }
  const pairs = [...pairMap.values()].filter((e) => e.minus && e.plus);
  // формы радикалов: «hq<i>rad : база ^ (1/L) = sq<i>» (radR — база в обратном порядке)
  const radDefs = [...src.matchAll(/have (hq(\d+)rad(R?)) : (.+?) = sq\d+ :=/g)]
    .map((m) => {
      const lhs = m[4];
      const cut = lhs.lastIndexOf(' ^ ');
      return { name: m[1], i: +m[2], lhs, base: cut > 0 ? lhs.slice(0, cut) : lhs };
    });
  const valueEnv = (xv) => {
    const env = { x: xv };
    for (const r of [...order].reverse()) env[`sq${r.i}`] = Math.pow(evalPrinted(r.base, env), 1 / r.L);
    return env;
  };
  const XS = [1.7, 2.3, 3.1];
  const values = (text) => XS.map((xv) => { try { return evalPrinted(text, valueEnv(xv)); } catch { return NaN; } });
  const sameFn = (a, b) => a.every((v, k) => Number.isFinite(v) && Number.isFinite(b[k])
    && Math.abs(v - b[k]) <= 1e-9 * Math.max(1, Math.abs(b[k])));
  // Вариант simpa [h] безопасен для любых целей (h — равенство нулю, им же переписываем);
  // simpa only [← hsq…] падает «no progress» на целях без атомов и рушит first.
  const simpHBranches = cand.map((n) => `(intro h; exact ${n} (by simpa [h] using h))`);
  const radBranches = (d) => cand.flatMap((n) => radDefs
    .filter((r) => new RegExp(`\\bsq${r.i}\\b`).test(d))
    .map((r) => `(rw [← ${r.name}]; exact ${n})`));
  // ветвь пары: hz в печатных атомах A/D, затем цель переписывается на те же атомы
  const pairBranch = (p, d) => {
    const rws = order
      .filter((r) => new RegExp(`\\bsq${r.i}\\b`).test(d))
      .map((r) => radDefs.find((h) => h.i === r.i && (p.A.includes(h.base) || p.D.includes(h.base))))
      .filter(Boolean)
      .map((h) => `rw [← ${h.name}]`);
    return `(have hz : (${p.D}) ^ 2 - (${p.A}) ^ 2 ≠ 0 := `
      + `qedra_nz_pair (by first | positivity | (apply mul_ne_zero (by norm_num); assumption)) ${p.minus} ${p.plus}`
      + `; ${rws.join('; ')}${rws.length ? '; ' : ''}convert hz using 1; ring)`;
  };
  const pairBranches = (d) => pairs.filter((p) => sameFn(values(d), values(`(${p.D}) ^ 2 - (${p.A}) ^ 2`)))
    .map((p) => pairBranch(p, d));
  if (debug) {
    console.error(`${id}: пар ${pairs.length}, целей ${uniqGoals.length}, цель1 ${uniqGoals[0]}`);
    for (const p of pairs) console.error('  пара', p.minus, p.plus, 'A=', p.A, 'D=', p.D);
    console.error('  vals цель1', values(uniqGoals[0]));
    for (const p of pairs) console.error('  vals', values(`(${p.D}) ^ 2 - (${p.A}) ^ 2`));
  }
  const haves = uniqGoals.map((d, i) => {
    const branches = ['assumption', ...atoms.map((j) => `exact hq${j}ne`), 'exact hxne',
      ...pairBranches(d),
      ...radBranches(d),
      ...simpHBranches,
      ...cand.flatMap((n) => KS.map((k) => `(intro h; exact ${n} (by linear_combination ${k} * h))`)),
      '(apply ne_of_gt; positivity)', 'positivity', 'norm_num'];
    return [`  have nz${i + 1} : ${d} := by`, '    first',
      ...branches.map((b) => `      | (${b})`)].join('\n');
  }).join('\n');
  // происхождение побочных целей: пара условий atanh (h4/h5), радикальный мост
  // (hqNne / переписывание цели) или прочее — для поля index.jsonl пилота
  const nzSources = uniqGoals.map((d) => {
    if (pairBranches(d).length) return 'pair';
    if (radBranches(d).length) return 'radical';
    return 'other';
  });

  const a1text = `${pre}\n${haves}\n  field_simp (discharger := assumption)\n  ring_nf\n`;
  const af1 = write(`${id}-a1`, a1text);
  const a1r = lean(af1);
  if (a1r.error) return { status: `no-lean: ${a1r.error.message}`, bases: order.length, nz: uniqGoals.length };
  const a1out = (a1r.stdout || '') + (a1r.stderr || '');
  if (a1r.status === 0) {
    return { status: 'passed-a1', closedSrc: a1text, bases: order.length, nz: uniqGoals.length, nzSources };
  }
  const at = a1out.lastIndexOf('⊢');
  if (at < 0) return { status: 'a1-no-goal', bases: order.length, nz: uniqGoals.length, nzSources };
  const rawGoal = a1out.slice(at + 1).split(/\n\n/)[0].split(/\r?\n/);
  const cutAt = rawGoal.findIndex((l) => /\.lean:\d+:\d+:/.test(l));
  const goalText = (cutAt >= 0 ? rawGoal.slice(0, cutAt) : rawGoal).join('\n').trimEnd();
  const eq = goalText.lastIndexOf(' =');
  if (eq < 0) return { status: 'a1-no-eq', bases: order.length, nz: uniqGoals.length, nzSources };
  const lhs = invToDiv(uni(flat(goalText.slice(0, eq))));
  const rhs = invToDiv(uni(flat(goalText.slice(eq + 2))));

  // C: последовательное частное по связям (внешний атом первым)
  const lf = join(genDir, `${id}-c.lisp`);
  const ls = [
    `(define lhs (math-read ${JSON.stringify(lhs)}))`,
    `(define rhs (math-read ${JSON.stringify(rhs)}))`,
    '(define dd (together (list (quote -) lhs rhs)))',
    '(define (negpow? e) (and (pair? e) (equal? (car e) (quote ^)) (= (length e) 3) (number? (caddr e)) (< (caddr e) 0)))',
    '(define (split e) (cond ((not (pair? e)) (cons e 1)) ((equal? (car e) (quote *)) (split-list (cdr e) 1 1)) ((negpow? e) (cons 1 (list (quote ^) (cadr e) (- (caddr e))))) (else (cons e 1))))',
    '(define (split-list xs num den) (if (null? xs) (cons num den) (let ((p (split (car xs)))) (split-list (cdr xs) (list (quote *) num (car p)) (list (quote *) den (cdr p))))))',
    '(define sd (split dd))',
    '(define num (car sd))',
    '(define den (cdr sd))',
    '(define cur0 num)',
  ];
  order.forEach((r, k) => {
    ls.push(`(define rel${r.i} (list (quote -) (list (quote ^) (quote sq${r.i}) ${r.L}) (math-read ${JSON.stringify(r.base)})))`);
    ls.push(`(define q${r.i} (try (poly-quotient cur${k} rel${r.i} (quote sq${r.i})) #f))`);
    ls.push(`(define r${r.i} (try (poly-remainder cur${k} rel${r.i} (quote sq${r.i})) #f))`);
    ls.push(`(display "R${r.i}|") (display (if (equal? r${r.i} 0) "zero" "nonzero")) (newline)`);
    ls.push(`(define cur${k + 1} r${r.i})`);
  });
  order.forEach((r) => {
    ls.push(`(display "C${r.i}|") (display (if q${r.i} (math-print (together (list (quote /) q${r.i} den))) "none")) (newline)`);
  });
  writeFileSync(lf, ls.join('\n'), 'utf8');
  const lr = spawnSync(lisp, [lf], { encoding: 'utf8', timeout: 240000, maxBuffer: 1 << 28 });
  const lout = (lr.stdout || '') + (lr.stderr || '');
  const rlines = lout.split(/\r?\n/).filter((x) => /^R\d+\|/.test(x));
  // требуем ноль только у ПОСЛЕДНЕГО остатка: неполный остаток по внешней связи делится дальше
  // по внутренней, и num = q_outer*rel_outer + ... + 0 даёт верную линейную комбинацию
  const lastR = rlines[rlines.length - 1];
  if (rlines.length !== order.length || !lastR || !lastR.endsWith('|zero')) {
    return { status: 'no-quotient', bases: order.length, nz: uniqGoals.length, nzSources, r: rlines.join(' ') };
  }
  const coeff = {};
  for (const r of order) {
    const line = lout.split(/\r?\n/).find((x) => x.startsWith(`C${r.i}|`));
    if (!line || line === `C${r.i}|none`) return { status: 'no-quotient', bases: order.length, nz: uniqGoals.length, nzSources };
    coeff[r.i] = line.slice(`C${r.i}|`.length).trim().replace(/(\d)([a-zA-Z(])/g, '$1*$2');
  }
  if (Object.keys(coeff).length !== order.length) return { status: 'no-quotient', bases: order.length, nz: uniqGoals.length, nzSources };

  // A: окончательный сертификат
  const comb = order.map((r) => `(${coeff[r.i]}) * ${r.name}`).join(' + ');
  const closedSrc = `${a1text}  linear_combination (norm := ring_nf) ${comb}\n`;
  const af = write(`${id}-a`, closedSrc);
  const ar = lean(af);
  if (ar.error) return { status: `no-lean: ${ar.error.message}`, bases: order.length, nz: uniqGoals.length };
  const aout = (ar.stdout || '') + (ar.stderr || '');
  const errs = (aout.match(/: error/g) || []).length;
  const status = errs === 0 && ar.status === 0 ? 'passed' : 'failed';
  return { status, closedSrc: status === 'passed' ? closedSrc : null, bases: order.length, nz: uniqGoals.length, nzSources, comb, errs };
}

// окружение Lean: прямой lean.exe с LEAN_PATH (lake env офлайн висит).
// На раннере Linux lean ставится elan'ом, поэтому имя и разделители — по платформе.
export function makeLean({ root, leanBin }) {
  const leanRoot = join(root, 'qedra-lean');
  const win = process.platform === 'win32';
  const bin = leanBin || process.env.LEAN_BIN || (win ? 'E:\\GD\\lean-4.36.0-windows\\bin' : '');
  const parts = [leanRoot, join(leanRoot, '.lake', 'build', 'lib', 'lean')];
  const pk = join(leanRoot, '.lake', 'packages');
  try {
    for (const d of readdirSync(pk, { withFileTypes: true })) {
      if (d.isDirectory()) parts.push(join(pk, d.name, '.lake', 'build', 'lib', 'lean'));
    }
  } catch { /* каталога пакетов может не быть — LEAN_PATH соберётся из основных */ }
  const sep = win ? ';' : ':';
  const exe = win ? 'lean.exe' : (bin ? join(bin, 'lean') : 'lean');
  const env = { ...process.env, PATH: bin ? `${bin}${sep}${process.env.PATH || ''}` : process.env.PATH, LEAN_PATH: parts.join(sep) };
  return (f) => spawnSync(exe, [f], { encoding: 'utf8', timeout: 300000, maxBuffer: 1 << 28, env });
}
