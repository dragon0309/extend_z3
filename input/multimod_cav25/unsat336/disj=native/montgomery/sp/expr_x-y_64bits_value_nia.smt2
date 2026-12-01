; smt2-translate --mode disj=native (eq=both,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/sp/expr_x-y_64bits_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 14/14/14/14 mod 9/9/9/9 disj 0/0/0/0 neg 1/1/1/1 other 22/0/22/0; selectors 4
(set-info :smt-lib-version 2.6)
(set-logic ALL)
(set-info :status unsat)
(declare-datatype Poly
  (par (T)
    ((PConst (const_c T))
     (PVar   (var_name String))
     (PNeg   (neg_p (Poly T)))
     (PAdd   (add_l (Poly T)) (add_r (Poly T)))
     (PSub   (sub_l (Poly T)) (sub_r (Poly T)))
     (PMul   (mul_l (Poly T)) (mul_r (Poly T)))
     (PPow   (pow_base (Poly T)) (pow_k Int)))))
(declare-fun eqP ((Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP1 ((Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP2 ((Poly Int) (Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP3 ((Poly Int) (Poly Int) (Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP4 ((Poly Int) (Poly Int) (Poly Int) (Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun nia_r_0 () Int)
(declare-fun sub () Int)
(declare-fun from_m_redc_m () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun nia_r_3 () Int)
(declare-fun x () Int)
(declare-fun x_into_m_redc_m () Int)
(declare-fun nia_q_3 () Int)
(declare-fun nia_r_4 () Int)
(declare-fun nia_r_5 () Int)
(declare-fun nia_r_6 () Int)
(declare-fun y () Int)
(declare-fun y_into_m_redc_m () Int)
(declare-fun nia_q_6 () Int)
(declare-fun nia_r_7 () Int)
(declare-fun nia_r_8 () Int)
(declare-fun y_into_m_redc_tp () Int)
(declare-fun y_into_m_redc_out () Int)
(declare-fun x_into_m_redc_tp () Int)
(declare-fun x_into_m_redc_out () Int)
(declare-fun from_m_redc_tp () Int)
(declare-fun from_m_redc_out () Int)
(declare-fun out () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 18446744073709551616)) ; native 1
(assert (let ((a!1 (mod (- (+ sub (* from_m_redc_m 16665365161116198281)) nia_r_0) 18446744073709551616))) (= a!1 0))) ; native 2
(assert (= (- (+ sub (* from_m_redc_m 16665365161116198281)) nia_r_0) (* nia_q_0 18446744073709551616))) ; native 3
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 18446744073709551616)) ; native 5
(assert (= (mod (- sub nia_r_1) 18446744073709551616) 0)) ; native 6
(assert (>= nia_r_2 0)) ; native 7
(assert (< nia_r_2 18446744073709551616)) ; native 8
(assert (= (mod (- (* nia_r_1 5061578420178542407) nia_r_2) 18446744073709551616) 0)) ; native 9
(assert (>= nia_r_3 0)) ; native 10
(assert (< nia_r_3 18446744073709551616)) ; native 11
(assert (let ((a!1 (mod (- (+ (* x 10486058040247411932) (* x_into_m_redc_m 16665365161116198281)) nia_r_3) 18446744073709551616))) (= a!1 0))) ; native 12
(assert (= (- (+ (* x 10486058040247411932) (* x_into_m_redc_m 16665365161116198281)) nia_r_3) (* nia_q_3 18446744073709551616))) ; native 13
(assert (>= nia_r_4 0)) ; native 14
(assert (< nia_r_4 18446744073709551616)) ; native 15
(assert (= (mod (- (* x 10486058040247411932) nia_r_4) 18446744073709551616) 0)) ; native 16
(assert (>= nia_r_5 0)) ; native 17
(assert (< nia_r_5 18446744073709551616)) ; native 18
(assert (= (mod (- (* nia_r_4 5061578420178542407) nia_r_5) 18446744073709551616) 0)) ; native 19
(assert (>= nia_r_6 0)) ; native 20
(assert (< nia_r_6 18446744073709551616)) ; native 21
(assert (let ((a!1 (mod (- (+ (* y 10486058040247411932) (* y_into_m_redc_m 16665365161116198281)) nia_r_6) 18446744073709551616))) (= a!1 0))) ; native 22
(assert (= (- (+ (* y 10486058040247411932) (* y_into_m_redc_m 16665365161116198281)) nia_r_6) (* nia_q_6 18446744073709551616))) ; native 23
(assert (>= nia_r_7 0)) ; native 24
(assert (< nia_r_7 18446744073709551616)) ; native 25
(assert (= (mod (- (* y 10486058040247411932) nia_r_7) 18446744073709551616) 0)) ; native 26
(assert (>= nia_r_8 0)) ; native 27
(assert (< nia_r_8 18446744073709551616)) ; native 28
(assert (= (mod (- (* nia_r_7 5061578420178542407) nia_r_8) 18446744073709551616) 0)) ; native 29
(assert (>= y 0)) ; native 30
(assert (< y 16665365161116198281)) ; native 31
(assert (= y_into_m_redc_m nia_r_8)) ; native 32
(assert (= y_into_m_redc_tp nia_q_6)) ; native 33
(assert (= y_into_m_redc_out (ite (>= y_into_m_redc_tp 16665365161116198281) (- y_into_m_redc_tp 16665365161116198281) y_into_m_redc_tp))) ; native 34
(assert (>= x 0)) ; native 35
(assert (< x 16665365161116198281)) ; native 36
(assert (= x_into_m_redc_m nia_r_5)) ; native 37
(assert (= x_into_m_redc_tp nia_q_3)) ; native 38
(assert (= x_into_m_redc_out (ite (>= x_into_m_redc_tp 16665365161116198281) (- x_into_m_redc_tp 16665365161116198281) x_into_m_redc_tp))) ; native 39
(assert (= sub (ite (< (- x_into_m_redc_out y_into_m_redc_out) 0) (+ (- x_into_m_redc_out y_into_m_redc_out) 16665365161116198281) (- x_into_m_redc_out y_into_m_redc_out)))) ; native 40
(assert (= from_m_redc_m nia_r_2)) ; native 41
(assert (= from_m_redc_tp nia_q_0)) ; native 42
(assert (= from_m_redc_out (ite (>= from_m_redc_tp 16665365161116198281) (- from_m_redc_tp 16665365161116198281) from_m_redc_tp))) ; native 43
(assert (= out from_m_redc_out)) ; native 44
(assert (let ((a!1 (= (mod (- out (- x y)) 16665365161116198281) 0))) (not a!1))) ; native 45
; selector definitions
(assert (= sel_1 (ite (>= y_into_m_redc_tp 16665365161116198281) 1 0))) ; def sel_1
(assert (= sel_2 (ite (>= x_into_m_redc_tp 16665365161116198281) 1 0))) ; def sel_2
(assert (= sel_3 (ite (< (- x_into_m_redc_out y_into_m_redc_out) 0) 1 0))) ; def sel_3
(assert (= sel_4 (ite (>= from_m_redc_tp 16665365161116198281) 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 (PAdd (PConst sub) (PMul (PConst from_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_0) (PConst 18446744073709551616))) ; poly 2
(assert (let ((a!1 (PSub (PAdd (PConst sub) (PMul (PConst from_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_0)))) (eqP a!1 (PMul (PConst nia_q_0) (PConst 18446744073709551616))))) ; poly 3
(assert (eqmodP1 (PConst sub) (PConst nia_r_1) (PConst 18446744073709551616))) ; poly 6
(assert (eqmodP1 (PMul (PConst nia_r_1) (PConst 5061578420178542407)) (PConst nia_r_2) (PConst 18446744073709551616))) ; poly 9
(assert (eqmodP1 (PAdd (PMul (PConst x) (PConst 10486058040247411932)) (PMul (PConst x_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_3) (PConst 18446744073709551616))) ; poly 12
(assert (let ((a!1 (PSub (PAdd (PMul (PConst x) (PConst 10486058040247411932)) (PMul (PConst x_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_3)))) (eqP a!1 (PMul (PConst nia_q_3) (PConst 18446744073709551616))))) ; poly 13
(assert (eqmodP1 (PMul (PConst x) (PConst 10486058040247411932)) (PConst nia_r_4) (PConst 18446744073709551616))) ; poly 16
(assert (eqmodP1 (PMul (PConst nia_r_4) (PConst 5061578420178542407)) (PConst nia_r_5) (PConst 18446744073709551616))) ; poly 19
(assert (eqmodP1 (PAdd (PMul (PConst y) (PConst 10486058040247411932)) (PMul (PConst y_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_6) (PConst 18446744073709551616))) ; poly 22
(assert (let ((a!1 (PSub (PAdd (PMul (PConst y) (PConst 10486058040247411932)) (PMul (PConst y_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_6)))) (eqP a!1 (PMul (PConst nia_q_6) (PConst 18446744073709551616))))) ; poly 23
(assert (eqmodP1 (PMul (PConst y) (PConst 10486058040247411932)) (PConst nia_r_7) (PConst 18446744073709551616))) ; poly 26
(assert (eqmodP1 (PMul (PConst nia_r_7) (PConst 5061578420178542407)) (PConst nia_r_8) (PConst 18446744073709551616))) ; poly 29
(assert (eqP (PConst y_into_m_redc_m) (PConst nia_r_8))) ; poly 32
(assert (eqP (PConst y_into_m_redc_tp) (PConst nia_q_6))) ; poly 33
(assert (let ((a!1 (PAdd (PMul (PConst sel_1) (PSub (PConst y_into_m_redc_tp) (PConst 16665365161116198281))) (PMul (PSub (PConst 1) (PConst sel_1)) (PConst y_into_m_redc_tp))))) (eqP (PConst y_into_m_redc_out) a!1))) ; poly 34
(assert (eqP (PConst x_into_m_redc_m) (PConst nia_r_5))) ; poly 37
(assert (eqP (PConst x_into_m_redc_tp) (PConst nia_q_3))) ; poly 38
(assert (let ((a!1 (PAdd (PMul (PConst sel_2) (PSub (PConst x_into_m_redc_tp) (PConst 16665365161116198281))) (PMul (PSub (PConst 1) (PConst sel_2)) (PConst x_into_m_redc_tp))))) (eqP (PConst x_into_m_redc_out) a!1))) ; poly 39
(assert (let ((a!1 (PMul (PConst sel_3) (PAdd (PSub (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)) (PConst 16665365161116198281))))) (let ((a!2 (PAdd a!1 (PMul (PSub (PConst 1) (PConst sel_3)) (PSub (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)))))) (eqP (PConst sub) a!2)))) ; poly 40
(assert (eqP (PConst from_m_redc_m) (PConst nia_r_2))) ; poly 41
(assert (eqP (PConst from_m_redc_tp) (PConst nia_q_0))) ; poly 42
(assert (let ((a!1 (PAdd (PMul (PConst sel_4) (PSub (PConst from_m_redc_tp) (PConst 16665365161116198281))) (PMul (PSub (PConst 1) (PConst sel_4)) (PConst from_m_redc_tp))))) (eqP (PConst from_m_redc_out) a!1))) ; poly 43
(assert (eqP (PConst out) (PConst from_m_redc_out))) ; poly 44
(assert (not (eqmodP1 (PConst out) (PSub (PConst x) (PConst y)) (PConst 16665365161116198281)))) ; poly 45
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
