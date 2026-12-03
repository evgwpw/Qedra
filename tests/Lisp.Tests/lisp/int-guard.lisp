; INT.GUARD.1: предохранители integrate — зависание на огромной константе exp(exp(c)) и ответ hebisch/9688
; (разбиение log(P/(2·ln 2 − x)) на log P − log(x − 2·ln 2) + log(−1) заменено целым логарифмом).

(define ig-9688
  "(((-16*x*log(2)+8*x^2)*exp(x)+4*(8*x^3-8*x^2)*log(2)^2+2*(-16*x^4+16*x^3)*log(2)+8*x^5-8*x^4)*log((exp(x)+2*(-x^2+x)*log(2)+x^3-x^2)/(2*log(2)-x))+(2*(20*x^2+8*x)*log(2)-20*x^3-12*x^2)*exp(x)+4*(-24*x^4+24*x^3+4*x^2)*log(2)^2+2*(48*x^5-48*x^4-8*x^3)*log(2)-24*x^6+24*x^5+4*x^4)/((10*log(2)-5*x)*exp(x)+4*(-5*x^2+5*x)*log(2)^2+2*(10*x^3-10*x^2)*log(2)-5*x^4+5*x^3)")

(define (ig-diff-at F f p)               ; значения F′ и f в точке p (комплексные допускаются)
  (list (eval-num (replace-expr (diff 'x F) 'x p)) (eval-num (replace-expr f 'x p))))

(define (ig-re v)                         ; вещественная часть значения eval-num: число или (+ re (* im %i)) или (* im %i)
  (cond ((number? v) v)
        ((and (pair? v) (equal? (car v) '+) (number? (nth v 1))) (nth v 1))
        (else 0)))

(define (ig-resid F f p)                  ; |F′ − f|
  (let ((v (ig-diff-at F f p)))
    (num-abs (eval-num (list '+ (car v) (list '* -1 (cadr v)))))))

(define (ig-resid-re F f p)               ; |Re(F′ − f)|: на x > 2·ln 2 мнимая часть eval-num зависит от знака нуля (−0.0)
  (let ((v (ig-diff-at F f p)))
    (num-abs (- (ig-re (car v)) (ig-re (cadr v))))))

(define (ig-has-log-m1? e)
  (cond ((not (pair? e)) #f)
        ((equal? e '(log -1)) #t)
        (else (any? ig-has-log-m1? e))))

(define (ig-not-integral? F) (not (and (pair? F) (equal? (car F) 'integrate))))

(deftest "int-guard/1: hebisch/9688 — ответ без log(−1), производная верна в точках 0,5 и 3 по обе стороны от x = 2·ln 2"
  (let* ((f (math-eval ig-9688))
         ; TEST.DET: «должен решить» — большой бюджет, исход не зависит от скорости машины
         (F (with-int-limit 120 (lambda () (math-eval (string-append "integrate(" ig-9688 ", x)"))))))
    (assert-true (ig-not-integral? F))
    (assert-true (not (ig-has-log-m1? F)))
    (assert-true (< (ig-resid F f 1/2) 1e-6))
    (assert-true (< (ig-resid-re F f 3) 1e-6))
    ; точное доказательство (together) для той же функции, записанной как во входе
    (assert-true (int-check (math-read "4/5*x^2+8/5*x^3-4/5*x^2*log((exp(x)+2*(-x^2+x)*log(2)+x^3-x^2)/(2*log(2)-x))") f 'x))))

; Прежний ответ 4/5x² + 8/5x³ − 4/5x²·log(−1) + 4/5x²·log(x − 2·ln 2) − 4/5x²·log(P) на главных ветвях совпадает
; с log(P/(2·ln 2 − x)) при P > 0 или x < 2·ln 2 (то есть там, где вход определён), а при x > 2·ln 2 расходился
; лишь по знаку мнимой части eval-num (деление давало −0.0). Ловушка — ответ с НЕВЕРНЫМ знаком log(−1).
(deftest "int-guard/2: ловушка проверки — ответ с log(−1) и неверным знаком отвергается (точка 0,5 и int-check)"
  (let* ((f (math-eval ig-9688))
         (good (math-eval "4/5*x^2+8/5*x^3-4/5*x^2*log(-1)+4/5*x^2*log(x-2*log(2))-4/5*x^2*log(x^3-x^2+2*x*log(2)-2*x^2*log(2)+exp(x))"))
         (bad (math-eval "4/5*x^2+8/5*x^3+4/5*x^2*log(-1)+4/5*x^2*log(x-2*log(2))-4/5*x^2*log(x^3-x^2+2*x*log(2)-2*x^2*log(2)+exp(x))")))
    (assert-true (< (ig-resid good f 1/2) 1e-6))
    (assert-true (> (ig-resid bad f 1/2) 1))
    (assert-true (not (int-check bad f 'x)))))

(deftest "int-guard/4: hebisch/8833 (e^(e^10), e^(e^75)) — integrate возвращается, ответ проверяется"
  (let* ((s "((-2*x*exp(exp(10)+4)-1)*log(x)+1)/x/exp(exp(10)+4)/log(x)")
         (F (math-eval (string-append "integrate(" s ", x)"))))
    (if (ig-not-integral? F) (assert-true (int-check F (math-eval s) 'x)) #t)))

(deftest "int-guard/5: exp(exp(75)) — integrate возвращается (константа e^(e^75) не помещается — не считается точно)"
  (let* ((s "((-2*x*exp(exp(75)+4)-1)*log(x)+1)/x/exp(exp(75)+4)/log(x)")
         (F (math-eval (string-append "integrate(" s ", x)"))))
    (if (ig-not-integral? F) (assert-true (not (ig-has-log-m1? F))) #t)))

(deftest "int-guard/7: hebisch/558 (e^(2·e^10)) — integrate возвращается за бюджет, а не висит"
  (let* ((s "(-18*x-54)*exp(exp(10))^2/x^7/exp(x+exp(2))^2")
         (F (math-eval (string-append "integrate(" s ", x)"))))
    (if (ig-not-integral? F) (assert-true (int-check F (math-eval s) 'x)) #t)))

(deftest "int-guard/8: int-check — верный ответ с огромной константой e^(2·e^10) принимается, подделки — нет"
  ; INT.CHECK.CONST: в точках проверки константа переполняется; запасной путь — константы-атомы без x как параметры
  (let ((f (math-eval "(-18*x-54)*exp(exp(10))^2/x^7/exp(x+exp(2))^2")))
    (assert-true (int-check '(* 9 (^ x -6) (exp (+ (* -2 x) (* -2 (exp 2)) (* 2 (exp 10))))) f 'x))
    (assert-true (not (int-check '(* 8 (^ x -6) (exp (+ (* -2 x) (* -2 (exp 2)) (* 2 (exp 10))))) f 'x)))
    (assert-true (not (int-check '(* 9 (^ x -6) (exp (+ (* -2 x) (* -2 (exp 2)) (* 2 (exp 10)) 1))) f 'x)))))

(deftest "int-guard/6: iv-exp — большой показатель отвергается ошибкой, средний считается с округлением"
  (assert-true (try (begin (iv-exp (iv 1000000 1000000)) #f) (lambda (e) #t)))
  (let ((X (iv-exp (iv 2000 2000))))
    (assert-true (> (iv-lo X) 0))
    (assert-true (>= (iv-hi X) (iv-lo X)))))
