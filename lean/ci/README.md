# lean/ci — workflow `lean` для `evgwpw/qedra-bench` (карточка L4)

Готовый комплект для отдельного репозитория `qedra-bench`. В `lisp` он лежит для версионирования:
пуш в `qedra-bench` делается вручную (в основной репозиторий ничего из этого не публикуется, кроме копий).

## Состав

```
.github/workflows/lean.yml      workflow (workflow_dispatch: qedra_ref, source, pilot_pack, run_label, shards, timeout_s)
tools/lean/gen-batch.mjs        упаковка N теорем в один .lean (копия research/lean/gen-batch.mjs,
                                отличается тем, что id берутся из lean/catalog)
tools/lean/check-batch.mjs      проверка пакета: статус по каждой теореме + аксиомы (timeout по тактам)
tools/lean/summarize.mjs        сводка: results/<label>/lean-results.jsonl + SUMMARY.md (+ таблицы пилота)
tools/lean/unpack.mjs           распаковка корпуса LEAN.PILOT (один gz → lean/pilot/*.lean + индекс)
tools/lean/pilot.mjs            генератор корпуса пилота из results.jsonl.gz (для полноты, в CI не нужен)
tools/lean/setup/*              lean-toolchain, lakefile.lean, lake-manifest.json (пины версий)
```

## Установка

Скопировать содержимое `lean/ci/` в корень `qedra-bench` (сохранив пути), закоммитить, запустить
Actions → `lean` → Run workflow:

- `qedra_ref=rubi-pilot` (в снимке должен быть `lean/catalog/*.lean`; на 2026-11-12 он совпадает с
  каталогом ветки `ds/LEAN-L4`);
- `source=catalog`, `shards=4`, `timeout_s=900`.

Ожидаемый итог: `results/lean-<дата>-<sha>/SUMMARY.md` с `passed 50` и таблицей по осколкам.

## LEAN.PILOT

`source=pilot` берёт готовый корпус из `pilot_pack` (путь в `qedra-bench`, по умолчанию
`lean/pilot/sample-500x2.gz`; сборка — `node research/lean/pilot.mjs --data … --pack …` в репозитории
`lisp`). Корпус — пакеты по 20 теорем: шапка один раз, `set_option maxHeartbeats` на теорему
(200 000; тела > 40 КБ — 50 000), `#print axioms` на каждую. Число пакетов = теорем/20; осколок
получает свою долю пакетов и проверяет их одним вызовом `check-batch.mjs`.

`run_label` задаёт суффикс каталога результатов (`results/lean-<дата>-<label>`), иначе повторные
прогоны того же снимка затирают `SUMMARY.md`.

## Что внутри важно помнить

- **Пакетирование**: шапка (`import`, `open Real`, вспомогательные леммы `qedra_rpow_half_*`) пишется один раз
  на пакет; шапки всех файлов каталога сверяются между собой — не совпали, упаковка запрещена.
- **Узкие импорты** (`--narrow`): таблица «голова ответа → модуль mathlib» вместо `import Mathlib`;
  локальный замер — 10,5–14,5 с на пакет против 15,7–19,8 с (−30 %), 50/50 passed.
- **Аксиомы**: `#print axioms` на каждую теорему; `passed` только при подмножестве
  `{propext, Classical.choice, Quot.sound}`, иначе `failed-axioms` со списком.
- **Кэш**: `qedra-lean/.lake` кэшируется по хешу `tools/lean/setup/lake-manifest.json` (олеаны mathlib
  ≈ 5 ГБ; лимит кэша репозитория 10 ГБ). Первый прогон — с `lake update mathlib` и `lake exe cache get`.
- **Подделки для приёмки П2**: (а) испортить первообразную в копии каталога — ждём `failed`;
  (б) заменить доказательство на `sorry` — `failed-axioms` (`sorryAx`); (в) вспомогательная лемма
  через `axiom` — `failed-axioms` с именем аксиомы.
