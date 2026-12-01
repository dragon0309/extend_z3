; smt2-translate --mode eq=both,mod=poly,disj=native,neg=both (eq=both,mod=poly,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/sp/expr_x*y_256bits_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 18/18/18/18 mod 12/12/0/12 disj 0/0/0/0 neg 1/1/1/1 other 28/0/28/0; selectors 4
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
(declare-fun mul () Int)
(declare-fun from_m_redc_m () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun nia_r_3 () Int)
(declare-fun x_into_m_redc_out () Int)
(declare-fun y_into_m_redc_out () Int)
(declare-fun mul_redc_m () Int)
(declare-fun nia_q_3 () Int)
(declare-fun nia_r_4 () Int)
(declare-fun nia_r_5 () Int)
(declare-fun nia_r_6 () Int)
(declare-fun x () Int)
(declare-fun x_into_m_redc_m () Int)
(declare-fun nia_q_6 () Int)
(declare-fun nia_r_7 () Int)
(declare-fun nia_r_8 () Int)
(declare-fun nia_r_9 () Int)
(declare-fun y () Int)
(declare-fun y_into_m_redc_m () Int)
(declare-fun nia_q_9 () Int)
(declare-fun nia_r_10 () Int)
(declare-fun nia_r_11 () Int)
(declare-fun y_into_m_redc_tp () Int)
(declare-fun x_into_m_redc_tp () Int)
(declare-fun mul_redc_tp () Int)
(declare-fun mul_redc_out () Int)
(declare-fun from_m_redc_tp () Int)
(declare-fun from_m_redc_out () Int)
(declare-fun out () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 1
(assert (= (- (+ mul (* from_m_redc_m 104778105256203122476811608356217768784378415327527922373614250378319798225011)) nia_r_0) (* nia_q_0 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; native 3
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 5
(assert (>= nia_r_2 0)) ; native 7
(assert (< nia_r_2 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 8
(assert (>= nia_r_3 0)) ; native 10
(assert (< nia_r_3 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 11
(assert (= (- (+ (* x_into_m_redc_out y_into_m_redc_out) (* mul_redc_m 104778105256203122476811608356217768784378415327527922373614250378319798225011)) nia_r_3) (* nia_q_3 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; native 13
(assert (>= nia_r_4 0)) ; native 14
(assert (< nia_r_4 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 15
(assert (>= nia_r_5 0)) ; native 17
(assert (< nia_r_5 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 18
(assert (>= nia_r_6 0)) ; native 20
(assert (< nia_r_6 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 21
(assert (= (- (+ (* x 80251689080663514430349514252233445451062672056490982644951061709270855159020) (* x_into_m_redc_m 104778105256203122476811608356217768784378415327527922373614250378319798225011)) nia_r_6) (* nia_q_6 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; native 23
(assert (>= nia_r_7 0)) ; native 24
(assert (< nia_r_7 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 25
(assert (>= nia_r_8 0)) ; native 27
(assert (< nia_r_8 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 28
(assert (>= nia_r_9 0)) ; native 30
(assert (< nia_r_9 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 31
(assert (= (- (+ (* y 80251689080663514430349514252233445451062672056490982644951061709270855159020) (* y_into_m_redc_m 104778105256203122476811608356217768784378415327527922373614250378319798225011)) nia_r_9) (* nia_q_9 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; native 33
(assert (>= nia_r_10 0)) ; native 34
(assert (< nia_r_10 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 35
(assert (>= nia_r_11 0)) ; native 37
(assert (< nia_r_11 115792089237316195423570985008687907853269984665640564039457584007913129639936)) ; native 38
(assert (>= y 0)) ; native 40
(assert (< y 104778105256203122476811608356217768784378415327527922373614250378319798225011)) ; native 41
(assert (= y_into_m_redc_m nia_r_11)) ; native 42
(assert (= y_into_m_redc_tp nia_q_9)) ; native 43
(assert (= y_into_m_redc_out (ite (>= y_into_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) (- y_into_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) y_into_m_redc_tp))) ; native 44
(assert (>= x 0)) ; native 45
(assert (< x 104778105256203122476811608356217768784378415327527922373614250378319798225011)) ; native 46
(assert (= x_into_m_redc_m nia_r_8)) ; native 47
(assert (= x_into_m_redc_tp nia_q_6)) ; native 48
(assert (= x_into_m_redc_out (ite (>= x_into_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) (- x_into_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) x_into_m_redc_tp))) ; native 49
(assert (= mul_redc_m nia_r_5)) ; native 50
(assert (= mul_redc_tp nia_q_3)) ; native 51
(assert (= mul_redc_out (ite (>= mul_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) (- mul_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) mul_redc_tp))) ; native 52
(assert (= mul mul_redc_out)) ; native 53
(assert (= from_m_redc_m nia_r_2)) ; native 54
(assert (= from_m_redc_tp nia_q_0)) ; native 55
(assert (= from_m_redc_out (ite (>= from_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) (- from_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) from_m_redc_tp))) ; native 56
(assert (= out from_m_redc_out)) ; native 57
(assert (let ((a!1 (= (mod (- out (* x y)) 104778105256203122476811608356217768784378415327527922373614250378319798225011) 0))) (not a!1))) ; native 58
; selector definitions
(assert (= sel_1 (ite (>= y_into_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) 1 0))) ; def sel_1
(assert (= sel_2 (ite (>= x_into_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) 1 0))) ; def sel_2
(assert (= sel_3 (ite (>= mul_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) 1 0))) ; def sel_3
(assert (= sel_4 (ite (>= from_m_redc_tp 104778105256203122476811608356217768784378415327527922373614250378319798225011) 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 (PAdd (PConst mul) (PMul (PConst from_m_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_0) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 2
(assert (let ((a!1 (PSub (PAdd (PConst mul) (PMul (PConst from_m_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_0)))) (eqP a!1 (PMul (PConst nia_q_0) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))))) ; poly 3
(assert (eqmodP1 (PConst mul) (PConst nia_r_1) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 6
(assert (eqmodP1 (PMul (PConst nia_r_1) (PConst 91983625294784398843033467133853699744056402654408490735969931041392238814021)) (PConst nia_r_2) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 9
(assert (eqmodP1 (PAdd (PMul (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)) (PMul (PConst mul_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_3) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 12
(assert (let ((a!1 (PSub (PAdd (PMul (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)) (PMul (PConst mul_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_3)))) (eqP a!1 (PMul (PConst nia_q_3) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))))) ; poly 13
(assert (eqmodP1 (PMul (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)) (PConst nia_r_4) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 16
(assert (eqmodP1 (PMul (PConst nia_r_4) (PConst 91983625294784398843033467133853699744056402654408490735969931041392238814021)) (PConst nia_r_5) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 19
(assert (eqmodP1 (PAdd (PMul (PConst x) (PConst 80251689080663514430349514252233445451062672056490982644951061709270855159020)) (PMul (PConst x_into_m_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_6) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 22
(assert (let ((a!1 (PSub (PAdd (PMul (PConst x) (PConst 80251689080663514430349514252233445451062672056490982644951061709270855159020)) (PMul (PConst x_into_m_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_6)))) (eqP a!1 (PMul (PConst nia_q_6) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))))) ; poly 23
(assert (eqmodP1 (PMul (PConst x) (PConst 80251689080663514430349514252233445451062672056490982644951061709270855159020)) (PConst nia_r_7) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 26
(assert (eqmodP1 (PMul (PConst nia_r_7) (PConst 91983625294784398843033467133853699744056402654408490735969931041392238814021)) (PConst nia_r_8) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 29
(assert (eqmodP1 (PAdd (PMul (PConst y) (PConst 80251689080663514430349514252233445451062672056490982644951061709270855159020)) (PMul (PConst y_into_m_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_9) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 32
(assert (let ((a!1 (PSub (PAdd (PMul (PConst y) (PConst 80251689080663514430349514252233445451062672056490982644951061709270855159020)) (PMul (PConst y_into_m_redc_m) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PConst nia_r_9)))) (eqP a!1 (PMul (PConst nia_q_9) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))))) ; poly 33
(assert (eqmodP1 (PMul (PConst y) (PConst 80251689080663514430349514252233445451062672056490982644951061709270855159020)) (PConst nia_r_10) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 36
(assert (eqmodP1 (PMul (PConst nia_r_10) (PConst 91983625294784398843033467133853699744056402654408490735969931041392238814021)) (PConst nia_r_11) (PConst 115792089237316195423570985008687907853269984665640564039457584007913129639936))) ; poly 39
(assert (eqP (PConst y_into_m_redc_m) (PConst nia_r_11))) ; poly 42
(assert (eqP (PConst y_into_m_redc_tp) (PConst nia_q_9))) ; poly 43
(assert (let ((a!1 (PAdd (PMul (PConst sel_1) (PSub (PConst y_into_m_redc_tp) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PMul (PSub (PConst 1) (PConst sel_1)) (PConst y_into_m_redc_tp))))) (eqP (PConst y_into_m_redc_out) a!1))) ; poly 44
(assert (eqP (PConst x_into_m_redc_m) (PConst nia_r_8))) ; poly 47
(assert (eqP (PConst x_into_m_redc_tp) (PConst nia_q_6))) ; poly 48
(assert (let ((a!1 (PAdd (PMul (PConst sel_2) (PSub (PConst x_into_m_redc_tp) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PMul (PSub (PConst 1) (PConst sel_2)) (PConst x_into_m_redc_tp))))) (eqP (PConst x_into_m_redc_out) a!1))) ; poly 49
(assert (eqP (PConst mul_redc_m) (PConst nia_r_5))) ; poly 50
(assert (eqP (PConst mul_redc_tp) (PConst nia_q_3))) ; poly 51
(assert (let ((a!1 (PAdd (PMul (PConst sel_3) (PSub (PConst mul_redc_tp) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PMul (PSub (PConst 1) (PConst sel_3)) (PConst mul_redc_tp))))) (eqP (PConst mul_redc_out) a!1))) ; poly 52
(assert (eqP (PConst mul) (PConst mul_redc_out))) ; poly 53
(assert (eqP (PConst from_m_redc_m) (PConst nia_r_2))) ; poly 54
(assert (eqP (PConst from_m_redc_tp) (PConst nia_q_0))) ; poly 55
(assert (let ((a!1 (PAdd (PMul (PConst sel_4) (PSub (PConst from_m_redc_tp) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))) (PMul (PSub (PConst 1) (PConst sel_4)) (PConst from_m_redc_tp))))) (eqP (PConst from_m_redc_out) a!1))) ; poly 56
(assert (eqP (PConst out) (PConst from_m_redc_out))) ; poly 57
(assert (not (eqmodP1 (PConst out) (PMul (PConst x) (PConst y)) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011)))) ; poly 58
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
