# Каскад `integrate`: путь от входа до ответа

Схема составлена по коду `master` на коммите `330b4e28` (2026-12-23); номера строк — на этот коммит. **При правке каскада
(`lib/integrate/api.lisp`, `core.lisp`, порядок загрузки в `lib/prelude.lisp`) обновить эту схему и тест
`tests/Lisp.Tests/lisp/doc-cascade.lisp`** (тест проверяет, что все функции из схемы определены; номера строк он не проверяет —
их сверять вручную или `Lisp.exe --query def <имя>`). Факты проверять так: `Lisp.exe --query outline lib/integrate/api.lisp`,
`--query def int-go`, `--query callees integrate` (`docs/lisp-dialect.md` §14a).

Порядок и бюджеты менялись шагами TIMEOUT.CASCADE, RUBI.FIRST, STEPS.LIMIT.2/3/4, INT.ORDER (отчёты шагов —
`research/integration-suites/`; здесь — только то, что в коде сейчас).

Имена без префикса лежат в модуле `integrate` (`lib/integrate/*.lisp`); у приватных снаружи префикс `integrate::`.
Исключения: `risch::…` (`lib/risch/`), `rubi-…` (`lib/rubi/engine.lisp`), `definite-…` (`lib/definite.lisp`).

## 1. Вход и три ветви

`(integrate e x)` — `lib/integrate/api.lisp:1446`. Разбор аргументов `int-parse-args` (`api.lisp:809`); дальше по числу пределов:

| Вызов | Ветвь | Строка |
|---|---|---|
| `(integrate f x)` | неопределённый: каскад §2–§6 в рамке `int-task-budget` | `api.lisp:1450` |
| `(integrate f x a b)` | определённый: `int-definite` (§8) | `api.lisp:1490` |
| `(integrate f x a b 'classic)` | внутренний: `int-definite-classic` (его ставит модуль `definite`, `lib/definite.lisp:1200`) | `api.lisp:1492` |
| `f` — объект (`object?`) | метод `integrate` объекта (`try-method`) | `api.lisp:1449` |

Возвращает: ответ (выражение), **частичный ответ** (выражение с невычисленным `(integrate g x)`), либо невычисленную форму
`(integrate f x)` — с условием `risch-nonelementary` (доказанный отказ) или `timeout`/без условия («не нашли»).

## 2. Бюджеты (единицы — «номинальные секунды Release»)

Бюджеты считаются в **работе** (`work-count`: шаги интерпретатора + алгебра F#), не по часам: `int-work-per-second` = 24 млн/с
(`core.lisp:517`); часы — только потолок от зависаний (`int-clock-ceiling-factor` = 1,5, `core.lisp:518`). Примитив —
`int-call-with-budget` / `int-call-with-budget-f` (`core.lisp:538`, `541`): вложенный бюджет, не кончающийся раньше объемлющего,
своей границы не ставит. Результат — `(ok v)` или `(timeout)`.

| Бюджет | Значение | Где |
|---|---|---|
| вся задача `int-time-limit` | 20 | `core.lisp:557`; граница задачи — `int-task-budget` (`api.lisp:1024`), по работе и по стене |
| каждая ступень каскада | не больше остатка задачи (`int-in-task`, `api.lisp:1080`, `int-task-left-seconds`, `core.lisp:520`) | |
| стратегия `int-go` (d = 0) | `int-strategy-limit` = 6 | `core.lisp:600`, `int-strategy` `core.lisp:604` |
| переборные приёмы (d = 0) | `int-combinatorial-limit` = 3 | `core.lisp:620` |
| предпроверка Риша | `int-precheck-limit` = 2,5 | `api.lisp:167` |
| короткая попытка каскада до Rubi | `int-rubi-first-work` = 1 (потолок по часам ×`int-rubi-first-wall-factor` = 2) | `api.lisp:1410`, `1417` |
| короткий проход Rubi | `int-rubi-first-limit` = 1; на входе с ≥ `int-rubi-first-params` = 4 свободными параметрами (поле ℚ(параметры), `int-free-param-count`) — `int-rubi-first-limit-params` = 2 (CASCADE.PRE, `int-rubi-first-limit-for`) | `api.lisp:1409` |
| короткий проход Риша и башен (INT.ORDER) | `int-order-risch-work` = 3 (на числовом входе без параметров — вдвое больше, `int-order-risch-numeric-factor` = 2, `int-order-risch-budget`; CASCADE.PRE), `int-order-nested-work` = 6 работы, часы ×`int-order-wall-factor` = 2 | `api.lisp`, `int-order-pass` |
| проход Блейка (SPEED.CASCADE, `int-order-blake`) | `int-order-blake-work` = 8 работы, часы `int-order-blake-wall` = 6 с | `api.lisp` |
| запасной Rubi (`int-rubi-fallback`) | `int-rubi-time-limit` = 6, после доказанной неэлементарности `int-rubi-ne-time-limit` = 6 | `api.lisp:824`, `825` |
| потолки ступеней в работе (SPEED.CASCADE) | запасной Rubi `int-rubi-capped` = 4/3 лимита (8) и часы ×`int-rubi-cap-wall-factor` = 1,25; весь `heur` `int-heur-capped` = 5/4 лимита ветки (10) и ×`int-heur-cap-wall-factor` = 1,25 | `api.lisp` |
| Rubi в шагах | `int-rubi-step-limit` = 100 млн шагов при 6 с, часы-потолок `int-rubi-time-ceiling` = 30 | `api.lisp:887`, `888` |
| уточнение Rubi (сомнительный ответ) | `int-rubi-doubt-time-limit` = 1 (SPEED.CASCADE; было 3); пока правила Rubi не загружены (холодный процесс) — 3 (`int-refine-secs`) | `api.lisp:1180` |
| доводка ответа стратегии | `int-final-time-limit` = 8 | `api.lisp:1069` |
| быстрые распознаватели до Rubi | `int-quick-work` = 6 работы и `int-quick-wall` = 2,5 с по часам, каждый | `api.lisp:1054`, `1055` |
| анзац | `int-ansatz-time-limit` = 3 (последняя ступень — `int-capped` на 2×) | `ansatz.lisp:27`, `api.lisp:1485` |
| Блейк / вложенный радикал / приём по структуре / подстановка | 8 / 8 / 8 / 3 | `blake.lisp:23`, `nested.lisp:14`, `heur.lisp:18`, `subst.lisp:16` |

Исчерпан бюджет верхнего вызова (`int-budgeted`, `core.lisp:560`) — невычисленная форма и условие `(timeout integrate 20)`.
Исчерпан бюджет ступени — ступень возвращает `#f`, каскад идёт дальше. Ошибки внутри ступени гасит `int-guard`
(`core.lisp:498`; ошибка = `#f`).

## 3. Верхний уровень неопределённого интеграла

`api.lisp:1450-1489`: `int-sf-real-final` (§7) от первого непустого из следующих (`or`); каждая ступень — внутри
`int-in-task` (остаток бюджета задачи). Слева направо:

1. **Параметры** — `int-param-integrate` (`lib/integrate/param.lisp:288`): подынтегральное с 1–3 параметрами, разбор случаев по
   знаку/нулю параметра, ответ `piecewise` с сертификатом ветвей; не наше семейство — `#f`. Ответ уточняется `int-optional` +
   `int-refine-by-rubi` (§5, 1 с).
2. **`int-antiderivative-or-rubi`** (`api.lisp:1434`) → `(cascade F)` или `(rubi R)` (§4). Внутри определённого интеграла
   (`int-no-refusal-steps`) прохода Rubi нет — всегда `(cascade …)`.
3. Для `(cascade F)`, `F` ≠ `#f` — **уточнения ответа** по цепочке (каждое при исчерпании бюджета возвращает прежний ответ):
   `int-refine-by-rubi` (`api.lisp:1193`, необязательная, `int-optional` `api.lisp:1036`) → `int-ansatz-complete-cheap`
   (`api.lisp:1136`, остатки частичного ответа анзацем) → `int-rubi-complete` (`api.lisp:924`, полный ответ Rubi вместо частичного) →
   `int-resid-complete` (`api.lisp:1141`). SPEED.CASCADE: если ответ после `int-rubi-complete` всё ещё частичный, перед
   `int-resid-complete` идут быстрые распознаватели по целой `f` (`int-quick-fallbacks`, как в ветви «каскад отказал» ниже: подстановка, анзац, Блейк, вложенный
   радикал, ≤ 2,5 с каждый); ответ любого из них возвращается сразу (`Q`), `int-resid-complete` тогда не запускается.
4. Выбор результата (`api.lisp:1463-1488`), первый непустой:
   - ответ короткого прохода Rubi `(rubi R)`;
   - `G`, если он **не частичный** (`int-partial-open?`, `api.lisp:1398`);
   - `G` частичный: по целой `f` — `int-blake-fallback`, `int-subst-fallback`, `int-nested-fallback`, `int-heur-fallback`;
     все отказали — вернуть частичный `G`;
   - **каскад отказал** (`F` = `#f`): `int-quick-fallbacks` (подстановка, анзац, Блейк, вложенный радикал и — MIT.FAST — последняя
     `int-prod-fallback` (`prodguess.lisp`: сумма f = t₁ + t₂ + …, слагаемое tᵢ = A·B, V = ∫A коротким каскадом, F = V·B принимается,
     если `int-check` признал F первообразной всей суммы; `sin(sin x)·cos(cos x)` для `(…)′`) — каждая ≤ 2,5 с,
     не после доказанной неэлементарности; `api.lisp:1059`), `int-rubi-fallback` от `(int-pre-trig f)` (`api.lisp:909`,
     `core.lisp:756`), `int-hz-fallback` (`hurwitz.lisp:79`), `int-pg-fallback` (`hurwitz.lisp:226`), `int-blake-fallback`
     (`api.lisp:968`), `int-subst-fallback` (`api.lisp:980`), `int-nested-fallback` (`api.lisp:992`), `int-heur-fallback`
     (`api.lisp:1003`), `int-invsub-fallback` (`invsub.lisp:278`), `int-trigalg-fallback` (`trigalg.lisp:583`),
     `int-mixed-fallback` (`trigalg.lisp:623`), `int-powsubst-fallback` (`powsubst.lisp`; после отказа — USUB.VERDICT, `int-usub-verdict`:
     перенос вердикта через замену x = ψ(u) с элементарной обратной — дробно-линейные φ, x^r, exp/log от линейного, c + φ, c·φ,
     √φ; g = f(ψ)·ψ′ проверена символьно и численно, константы ℚ, внутренний `integrate` по u доказал неэлементарность g — пишется
     условие `risch-nonelementary` для f; ответа ступень не даёт), `int-ansatz-fallback` под
     `int-capped` на 2×`int-ansatz-time-limit` (`api.lisp:948`, `1045`), `int-partial-fallback` (`partial.lisp:176`);
   - иначе — отказ: `int-note-refusal-steps` (`api.lisp:312`, шаг в журнале) и `int-unevaluated-final` (`api.lisp:294`).

Каждая из ступеней `*-fallback` принимает ответ, только если он не `unknown`, не содержит `integrate` и проходит собственную
проверку дифференцированием (§7). Блейк/подстановка/вложенный радикал/приём по структуре/анзац — **не после доказанной
неэлементарности** (`int-ne-proved?`, `api.lisp:855`); исключения (ответ в спецфункциях, `int-rubi-after-proof`,
`api.lisp:1164`) — у Rubi и анзаца: после доказательства они принимают только ответ через спецфункции и снимают условие
`risch-nonelementary` (`int-drop-ne-conditions`, `api.lisp:864`); элементарный ответ Rubi при доказанной неэлементарности
пишет условие-дефект `risch-rubi-conflict`.

**Условие дискриминанта (DISC.COND).** Доказательство 1-го/3-го рода (Трагер: `algebraic.lisp` — `alg-int-two`, `alg-int-refuse`;
эллиптика `elliptic.lisp` — `int-elliptic`) верно для бесквадратного радиканда. При параметрах в радиканде (`x³ + a·x + b`,
`(x−a)(x−b)(x−c)`, `x⁴ + a·x² + b`) он бесквадратен лишь генерически, поэтому вместе с `risch-nonelementary` пишется условие
`(risch-generic D)` — `D` произведение непостоянных множителей дискриминанта `res(P, P′, x)` (для двух радикалов ещё `res(a, b, x)`),
общая функция `alg-note-disc!`/`alg-note-disc2!`. Числовые коэффициенты — условия нет. `int-drop-ne-conditions` снимает только
`risch-nonelementary`, поэтому ответ Rubi/анзаца после доказательства (`int-rubi-after-proof`) идёт с тем же `risch-generic`.
При `D = 0` ответ не заявляется: вырожденная ветвь отдельно не вычисляется (кубика с кратным корнем элементарна — каскад берёт её как
числовую, `x³ − 3x + 2`).

## 4. Короткая попытка каскада и короткий проход Rubi (RUBI.FIRST)

`int-antiderivative-or-rubi*` (`api.lisp:1438`):
1. `int-antiderivative` под бюджетом `int-rubi-first-work` (1 работы, потолок часов ×2). Уложился — `(cascade результат)`:
   ответ, отказ или доказанная неэлементарность — как есть.
2. Не уложился — `int-rubi-first` (`api.lisp:1418`): `rubi-integrate` с лимитом 1 (на входе с ≥ 4 свободными параметрами — 2: Риш и стратегии каскада на 6–9 символах идут в F#-алгебре без учёта работы, а Rubi берёт класс 3.2.1 за 22–24 млн шагов) по `int-norm f`; ответ принимается, если не
   `unknown`, без `integrate` и проходит `int-check-F-final-ok?` (`check.lisp:1163`). Есть — `(rubi R)`, остальной каскад не идёт.
3. Нет — **INT.ORDER** `int-order-pass` (`api.lisp`, рядом с `int-antiderivative-or-rubi*`): `int-order-risch` — `risch-only` под
   `int-order-risch-work` = 3 работы, на входе без свободных параметров (числовое поле констант) — 6 (`int-order-risch-budget`: профиль r254 — 51 из 111 TIMEOUT hebisch Риш берёт за 3–14 с, а в 3 с он обрывался и считался заново в предпроверке и стратегии; 5615: 27 → 9,5 с) (не на входах с тригонометрией/гиперболикой от x — `int-order-trig?`, пилот r252), затем `int-order-nested` — `int-nested-fallback` под `int-order-nested-work` = 6 работы, только
   если `nb-tower-shape?`; потолок часов ×`int-order-wall-factor` = 2; затем (SPEED.CASCADE) `int-order-blake` — `int-blake-fallback` под
   `int-order-blake-work` = 8 работы и 6 с по часам, только если `bk-applicable?` (разбор формы без поиска). Принимается только проверенный ответ (`int-order-accept`);
   «неэлементарно» и частичные проход не засчитывает. Есть — `(rubi R)`, как у прохода Rubi.
4. Нет — `int-antiderivative` заново с полным бюджетом: `(cascade …)`.

## 5. Основной каскад `int-antiderivative` (`api.lisp:247`)

Рамка шагов `integration` (S.3) вокруг `int-guard`. Порядок:

1. `int-norm` (`core.lisp`: `simplify` + `int-pre-trig`: `acos u → π/2 − asin u`, `exp(n·acoth/atanh)`). MIT.FAST добавил: в
   `int-norm1` — `int-pow-log-merge` (степени с `log` в показателе и экспоненты произведения сводятся к одной `exp(Σ v·log u)`, если
   показатель стал короче и логарифмов от нечисла в нём не осталось: `x^(1/log x) = e`, `(x−1)^log(x+1)/(x+1)^log(x−1) = 1`); в
   `int-pre-trig` (его же получает запасной Rubi) — `int-trig-sumexp` (sin/cos от суммы ≥ 2 нечисловых слагаемых раскрываются по формулам
   сложения, если выражение после `simplify` короче: `sin(x+sin x) − sin(x−sin x) = 2 cos x sin(sin x)`) и `int-pre-algebraic`
   (sin/cos от `asin/acos/atan/acsc/asec` → алгебраика, `binomial(n, k)` с целым 0 ≤ k ≤ 40 → многочлен).
2. **Предпроверка**: `int-polylog-first` (`polylog.lisp:377`, формы с Li_s/W до Риша), иначе `int-precheck` (`api.lisp:168`) →
   `risch::rs-precheck-ne` (`risch/driver.lisp:899`; без частичных решений RDE; ≤ 2,5 с). Исходы: `#t` — **доказана
   неэлементарность**, каскад не идёт; частичный ответ — возвращается сразу; `#f` — идём дальше (полный ответ Риша может быть
   сохранён для `int-risch`, `rs-precheck-cache`). SPEED.CASCADE: завершённая без вердикта предпроверка запоминается на задачу
   (`int-precheck-memo`, `api.lisp`; только в рамке `int-task-budget`, без журнала шагов): повторные `int-antiderivative` задачи
   (окно §4, полный проход) её не пересчитывают; прерванная по бюджету не запоминается.
3. `int-go n x 0` (§6). Отказ — `int-go-rewritten` (`core.lisp:809`: домножение на сопряжённое), иначе `int-note-refusal`
   (`api.lisp:242`), «нет подходящего приёма».
4. Ответ стратегии: `int-final-capped` (`api.lisp:1070`, ≤ 8 с) = `int-tidy` + `int-final` (`api.lisp:209`: упрощение, `trigsimp`,
   полуугловые формы, защита от константы, ветвь логарифма, численная проверка самого `F`; §7). `#f` — «кандидат отвергнут»:
   пробуется `int-rubi-fallback` (`api.lisp:909`), затем `int-unevaluated-final`.
5. Доказанная неэлементарность всей формы (`int-none-proved`) — `int-unevaluated-final` (`api.lisp:294`): невычисленный
   интеграл и условие `risch-nonelementary` (таблица `risch::rs-ne-known?` или `int-ansatz-ne`, `ansatz-cert.lisp:224`).

**Уточнения Rubi.** `int-refine-by-rubi` (`api.lisp:1193`): ответ каскада сомнителен (`int-doubtful-why`, `api.lisp:1184`: root-sum,
громоздкий, проверен только численно) — Rubi 1 с; заменяет, только если строго короче и без `%i`/root-sum/потери вещественности.
`int-rubi-complete` (`api.lisp:924`): вместо частичного ответа — полный от Rubi (спецфункции). Запасной `int-rubi-fallback`
(`api.lisp:909`): `int-rubi-call` → `rubi-integrate-within-steps` (`rubi/engine.lisp:2732`) с бюджетом в шагах.

**Шаги Rubi в журнале (RUBI.STEPS).** Движок пишет рамку `rubi-step` («Rubi 3.1.5 #28») на каждое правило (`rubi-rule-step`,
`engine.lisp`), вложенные правила — детьми; «до» — `(int/dx f)`, «после» — результат правила с уже найденными вложенными интегралами.
При включённом журнале `int-rubi-call` собирает рамки отдельно (`capture-step-log`) и переносит в журнал только при ответе
(`int-rs-replay-one`, `api.lisp`): без правил-отказов (`rubi-no-rule`/`unknown`/…), без правил, чей ответ отвергла проверка
(`rubi::*rubi-rejected*`), без внутренних проверок движка (`differentiation`), в записи наружу (`E` → `exp`, эллиптические — наша
запись, переменная вызова). Цепочка длиннее `int-rubi-steps-cap` = 40 правил — остаток одной записью `rubi-omitted` («#N раздела S ×k»).
Журнал выключен — прямой вызов `int-rubi-call-raw`. Только в `full`/`trace`: brief ≤ 15 строк (инвариант `integrate-steps.lisp`).
Подпись шага после доказательства неэлементарности — по тому, кто доказал: Трагер / Чебышёв / Лиувилль (эллиптика) / Риш
(`int-ne-prover-name`, по причине условия `risch-nonelementary`).

## 6. Стратегии `int-go` (`core.lisp:705`)

Порядок проб внутри `int-go e x d` (d — глубина рекурсии); первая давшая ответ побеждает:
константа и `x` (шаги `int-table`), `int-go-exp-consts` (`rational.lisp:838`), таблица `int-table-try` (`core.lisp:281`), AC-таблица, при d = 0 и
двух радикалах/алгебраической сумме — `alg-int-strategy`, `int-two-rad-odd` (`parts.lisp:379`), при d > 0 `int-rubi-nested`
(`parts.lisp:365`, два радикала), при d = 0 `int-together-pre` (`core.lisp:693`, сумма рациональных дробей, у которой форма с общим
знаменателем проще, — одной дробью), `int-mixed` (`mixed.lisp:516`, радикал над exp/log), при d > 0 `int-go-conj`
(`core.lisp:818`), затем `int-try-strategies` (`core.lisp:591`) по списку `int-strategies`, если верхняя форма не признана
неэлементарной. Каждая стратегия при d = 0 — под `int-strategy` (≤ 6 с).

Список `int-strategies` = порядок вызовов `int-add-strategy` = порядок загрузки файлов в `lib/prelude.lisp:298-364` (+ `risch` в `:413-419`):

| № | Стратегия | Файл:строка |
|---|---|---|
| 1 | `int-polylog` | `polylog.lisp:360` |
| 2-5 | `int-linear`, `int-rational`, `int-rational-lrt`, `int-usub` | `core.lisp:393`, `rational.lisp:146`, `:796`, `core.lisp:490` |
| 6 | `int-trig-multi` (MIT.FAST, только d = 0: кратные углы — лорановы многочлены от w = exp(i·x/L), точные гауссовы рациональные; частное сокращается НОДом Евклида, показатели делятся на НОД; знаменатель-одночлен — первообразная почленно, иначе N/D в вещественной записи интегрируется на d = 1; берётся при ≥ 2 разных кратностях, сокращении или делении показателей) | `trigmulti.lisp` |
| 7 | `int-poly-usub` (MIT.FAST, d < 2: дробь N/D с многочленами, g = ∫N степени ≥ 2, D = G(g) — разложение по степеням g делением с остатком; ∫ du/G(u), u = g; при степени D ≥ `pu-early-degree` = 30 вызывается ещё и раньше списка — из `int-go`, после `int-together-pre`) | `polyusub.lisp` |
| 8-13 | `int-trig`, `int-sqrt-quad`, `int-prodsum`, `int-prodsum-sq`, `int-tan-pow`, `int-trig-lin` | `trig.lisp:104`, `:169`, `:191`, `:214`, `:308`, `:360` |
| 14 | `int-chebyshev` | `chebyshev.lisp:299` |
| 15 | `int-elliptic` | `elliptic.lisp:358` |
| 16 | `int-genus0` | `genus0.lisp:219` |
| 17-19 | `alg-int-strategy`, `int-trigexp-atan`, `int-atan-exp` | `algebraic.lisp:1091`, `:1281`, `:1313` |
| 20-21 | `int-genus0-conic`, `int-mixed-strategy` | `genus0.lisp:224`, `mixed.lisp:531` |
| 22-25 | `int-powsub`, `int-sqrtsub`, `int-parts`, `int-expand` | `parts.lisp:233`, `:298`, `:142`, `:328` |
| 26 | `int-risch` (только d = 0, есть ядро exp/log/степень с x в показателе) | `risch/driver.lisp:838` |

Порядок регистрации определён порядком `(load …)` в `prelude.lisp`; проверен на сборке Release выводом `integrate::int-strategies` (26 элементов, как в таблице; номера строк — до MIT.FAST).

## 7. Проверка ответа

Ответ не выдаётся без проверки; два уровня:

- **`int-check`** (`check.lisp:1498`) = `int-check-how` (`check.lisp:1218`): `simplify` → `together` (точно) → численно в точках; `#t`, если
  d/dx F = f. Применяется внутри стратегий и ступеней (каждый `*-fallback` и Rubi проверяют свой ответ).
- **Финальная приёмка** `int-final` (`api.lisp:209`): `int-log-branch-state` (`api.lisp:190`, ветвь логарифма: верен только при x > 0 — условие
  `(> x 0)`; неверен и там — отказ) и `int-check-F-final-ok?` (`check.lisp:1163`, численная производная самого ответа: ветвь √(u²), знак).
  Ответ Rubi проходит те же проверки внутри `rubi-integrate*` (`rubi/engine.lisp:2880-2894`).
- **Область определения ответа анзаца** (ANSATZ.DOMAIN): `int-domain-status` (`check.lisp`, перед `int-singular?`) — корни радикандов,
  оснований дробных/отрицательных степеней, аргументов log и знаменателей (многочлены — `nroots` при пробных параметрах) по f и F, точки
  по обе стороны каждого корня плюс редкая сетка; там, где f вещественна и конечна (внутри области), F обязана быть конечной и иметь
  F′ = f по вещественной части. Ответ, верный лишь на части области (`1/3·log(3x − 2 + √Q)` для `1/√Q`: при x < 2/3 аргумент log равен 0),
  отвергается — в `an-accept?` (`ansatz.lisp`, поиск идёт дальше) и в `int-ansatz-fallback` (любой путь анзаца).
  DOMAIN.ALL: та же проверка стоит и в `int-final` (все ступени каскада, `int-domain-ok?`: undef/bad — отказ, поиск идёт дальше); ответ Rubi
  (`int-rubi-first`, поиск движка) ею не судится. Не судятся точки: корень любого критического выражения (в т. ч. `log x = 0`), ближе 1/100 к
  найденному корню, основание корня нечётной степени отрицательно (ветвь), показатель > 300 по модулю; `bad` подтверждается точно
  (`int-dom-exact-verdict`: подстановка рациональной точки и параметров в `int-diff`, 3 с), `undef` у `log(… √ …)` — точным `(log 0)`.
- **Вещественная форма** `int-sf-real-final` (`api.lisp:1365`, последняя обёртка): ответ со спецфункциями (`Γ(0,z)`, `Ei(ln u)`) переписывается
  в `Ei/li/Si/Ci/erf` без мнимой константы; принимается только после `int-check` и численной проверки.

## 8. Определённые интегралы (`int-definite`, `api.lisp:789`)

Порядок: `tp-try` (`trigpow.lisp`, Валлис) и `kg-try` (`king.lisp`, симметрия) → `ifl-definite` (`floor.lisp`, floor/ceiling) →
`pw-definite` (`pwabs.lisp`, abs) → `int-definite-nofloor` (`api.lisp:799`): `int-definite-param-stage` (`api.lisp:735`, приём Фейнмана,
`lib/definite-param.lisp`) от `int-dimensional-step` (`dimensional.lisp:22`) от `int-definite-raw` (`api.lisp:748`).
`int-definite-raw1` (`api.lisp:759`): **бесконечные пределы** — при доказанной сходимости (`definite-convergence`) сначала
классика, иначе `int-definite-new` (модуль `definite`, `definite-integral`, `lib/definite.lisp:1325`) первым; **конечные** — особые
точки `int-scan` → классика `int-definite-classic` (`api.lisp:665`) → `int-definite-new` → `int-definite-special` (`api.lisp:702`, `risch-special` +
пределы). Затем `int-definite-residues` (`api.lisp:725`, `definite-by-residues`; ответ только после сверки с квадратурой) и сверка значения
с квадратурой `int-definite-value-ok?`. Классика (`int-definite-core`, `api.lisp:629`) зовёт **`int-antiderivative`** (только §5, без короткого
прохода Rubi и без `*-fallback` верхнего уровня), затем подстановка пределов (`int-direct-step`) или пределы первообразной (`int-limits-step`).
Расходимость — невычисленная форма и условие `(divergent …)`; разрыв первообразной внутри отрезка — разбиение `int-jump-sum`. Модуль `definite` местами
зовёт неопределённый `integrate` целиком (`lib/definite.lisp:1231`).

## 9. Что возвращает каждый исход (для статуса MCP/JSON)

| Исход | Значение | Условия | Статус `AgentApi.fs` |
|---|---|---|---|
| ответ без `integrate` | первообразная | иногда `(> x 0)` (ветвь), `declare`-условия | `answer` |
| частичный ответ `F + (integrate g x)` | остаток доказанно неэлементарен (если так) | `risch-nonelementary` на остатке | `answer` + предупреждение (по `docs/guide/topics/integration.md`; классификация `nonelementary` — `src/Lisp.Core/AgentApi.fs:184-222`) |
| невычисленная форма + `risch-nonelementary` | доказано: элементарной нет (Лиувилль) | `risch-nonelementary` | `nonelementary` (`AgentApi.fs:221`; сертификат `skipped`: независимой проверки нет, `AgentApi.fs:1335`) |
| невычисленная форма без условия | «не нашли» | — | `unknown` |
| невычисленная форма + `timeout` | бюджет 20 с | `(timeout integrate 20)` | статус для этого условия не проверялся (в `AgentApi.fs` `timeout` — прерывание всего запроса по `timeout_s`) |
| ответ в спецфункциях после доказательства | условие `risch-nonelementary` снято | — | `answer` |

## Где что лежит (карта файлов)

`core.lisp` — каскад, бюджеты, `int-go`; `api.lisp` — `integrate`, определённые, ступени `*-fallback`, финальная приёмка; `check.lisp` —
`int-check`; `rational/trig/chebyshev/elliptic/genus0/algebraic/mixed/parts/polylog.lisp` — стратегии; `param.lisp` — параметры;
`ansatz*.lisp`, `blake.lisp`, `subst.lisp`, `nested.lisp`, `heur.lisp`, `hurwitz.lisp`, `invsub.lisp`, `powsubst.lisp`, `trigalg.lisp`, `partial.lisp` —
запасные ступени; `lib/risch/` — алгоритм Риша (`driver.lisp`: `int-risch`, предпроверка, таблица неэлементарных); `lib/rubi/` —
движок и правила Rubi (`engine.lisp`: `rubi-integrate`); `lib/definite*.lisp` — определённые интегралы. Профиль ступеней по задачам — `tools/integrate/`.
