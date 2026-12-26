; DOC.SELF: соответствие схемы docs/integrate-cascade.md коду. Каждое имя, названное в схеме, должно быть определено;
; при правке каскада обновить схему (docs/integrate-cascade.md) и этот список. Номера строк тест не проверяет.
; Приватные имена модулей доступны как модуль::имя — проверяем плоское имя и префиксы integrate::, risch::, rubi::, definite::.

(define doc-cascade-stages
  '(integrate int-parse-args int-task-budget int-in-task int-in-task-or int-optional
    int-param-integrate int-antiderivative-or-rubi int-antiderivative-or-rubi* int-rubi-first
    int-order-pass int-order-risch int-order-nested int-order-accept risch-only nb-tower-shape?
    int-refine-by-rubi int-doubtful-why int-ansatz-complete-cheap int-rubi-complete int-resid-complete int-partial-open?
    int-quick-fallbacks int-rubi-fallback int-hz-fallback int-pg-fallback int-blake-fallback int-subst-fallback
    int-nested-fallback int-heur-fallback int-invsub-fallback int-trigalg-fallback int-mixed-fallback
    int-powsubst-fallback int-ansatz-fallback int-capped int-partial-fallback int-note-refusal-steps
    int-unevaluated-final int-ne-proved? int-rubi-after-proof int-drop-ne-conditions
    int-antiderivative int-norm int-pre-trig int-polylog-first int-precheck rs-precheck-ne
    int-go int-go-rewritten int-note-refusal int-final-capped int-tidy int-final int-log-branch-state
    int-check int-check-how int-check-F-final-ok? int-sf-real-final int-ansatz-ne
    int-call-with-budget int-call-with-budget-f int-budgeted int-guard int-strategy int-try-strategies
    int-table-try int-go-exp-consts int-two-rad-odd int-rubi-nested int-together-pre int-mixed int-go-conj
    int-pow-log-merge int-pre-algebraic int-trig-sumexp int-poly-usub-early int-prod-fallback int-prod-guess
    rubi-integrate rubi-integrate* rubi-integrate-within-steps
    int-definite int-definite-nofloor int-definite-raw int-definite-raw1 int-definite-classic int-definite-core
    int-definite-new int-definite-special int-definite-residues int-definite-param-stage int-scan
    int-dimensional-step int-direct-step int-limits-step int-jump-sum
    tp-try kg-try ifl-definite pw-definite definite-integral definite-by-residues))

; стратегии int-strategies — в порядке схемы (раздел 6)
(define doc-cascade-strategies
  '(int-polylog int-linear int-rational int-rational-lrt int-usub
    int-trig-multi int-poly-usub
    int-trig int-sqrt-quad int-prodsum int-prodsum-sq int-tan-pow int-trig-lin
    int-chebyshev int-elliptic int-genus0
    alg-int-strategy int-trigexp-atan int-atan-exp
    int-genus0-conic int-mixed-strategy
    int-powsub int-sqrtsub int-parts int-expand
    int-risch))

(define (doc-cascade-defined? name)
  (let ((s (symbol->string name)))
    (any? (lambda (p) (bound? (string->symbol (string-append p s))))
          '("" "integrate::" "risch::" "rubi::" "definite::"))))

(define (doc-cascade-missing names)
  (filter (lambda (n) (not (doc-cascade-defined? n))) names))

(deftest "doc-cascade/1: все ступени и функции схемы каскада определены"
  (assert-equal (doc-cascade-missing doc-cascade-stages) '()))

(deftest "doc-cascade/2: все стратегии схемы определены"
  (assert-equal (doc-cascade-missing doc-cascade-strategies) '()))

(deftest "doc-cascade/3: список стратегий схемы совпадает с int-strategies по числу и порядку имён"
  ; печать функции — «#<функция [модуль::]имя>»: сверяем имя с хвостом «имя>»
  (let ((actual (map to-string integrate::int-strategies)))
    (assert-equal (length actual) (length doc-cascade-strategies))
    (assert-true
     (every? (lambda (p)
               (string-contains? (car p) (string-append (symbol->string (cdr p)) ">")))
             (map2 cons actual doc-cascade-strategies)))))

(deftest "doc-cascade/4: проверка ловит отсутствующее имя"
  (assert-equal (doc-cascade-missing '(int-go int-no-such-stage-xyz)) '(int-no-such-stage-xyz)))
