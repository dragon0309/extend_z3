; smt2-translate --mode disj=native (eq=both,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/sp/redc_redc_64bits_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 5/5/5/5 mod 3/3/3/3 disj 0/0/0/0 neg 1/1/1/1 other 8/0/8/0; selectors 1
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
(declare-fun in () Int)
(declare-fun redc_m () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun redc_tp () Int)
(declare-fun redc_out () Int)
(declare-fun out () Int)
(declare-fun sel_1 () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 18446744073709551616)) ; native 1
(assert (let ((a!1 (mod (- (+ in (* redc_m 16665365161116198281)) nia_r_0) 18446744073709551616))) (= a!1 0))) ; native 2
(assert (= (- (+ in (* redc_m 16665365161116198281)) nia_r_0) (* nia_q_0 18446744073709551616))) ; native 3
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 18446744073709551616)) ; native 5
(assert (= (mod (- in nia_r_1) 18446744073709551616) 0)) ; native 6
(assert (>= nia_r_2 0)) ; native 7
(assert (< nia_r_2 18446744073709551616)) ; native 8
(assert (= (mod (- (* nia_r_1 5061578420178542407) nia_r_2) 18446744073709551616) 0)) ; native 9
(assert (>= in 0)) ; native 10
(assert (< in 307421726022025857485629637367059972096)) ; native 11
(assert (= redc_m nia_r_2)) ; native 12
(assert (= redc_tp nia_q_0)) ; native 13
(assert (= redc_out (ite (>= redc_tp 16665365161116198281) (- redc_tp 16665365161116198281) redc_tp))) ; native 14
(assert (= out redc_out)) ; native 15
(assert (let ((a!1 (= (mod (- out (* in 4572788147699284098)) 16665365161116198281) 0))) (not a!1))) ; native 16
; selector definitions
(assert (= sel_1 (ite (>= redc_tp 16665365161116198281) 1 0))) ; def sel_1
; algebraic part
(assert (eqmodP1 (PAdd (PConst in) (PMul (PConst redc_m) (PConst 16665365161116198281))) (PConst nia_r_0) (PConst 18446744073709551616))) ; poly 2
(assert (let ((a!1 (PSub (PAdd (PConst in) (PMul (PConst redc_m) (PConst 16665365161116198281))) (PConst nia_r_0)))) (eqP a!1 (PMul (PConst nia_q_0) (PConst 18446744073709551616))))) ; poly 3
(assert (eqmodP1 (PConst in) (PConst nia_r_1) (PConst 18446744073709551616))) ; poly 6
(assert (eqmodP1 (PMul (PConst nia_r_1) (PConst 5061578420178542407)) (PConst nia_r_2) (PConst 18446744073709551616))) ; poly 9
(assert (eqP (PConst redc_m) (PConst nia_r_2))) ; poly 12
(assert (eqP (PConst redc_tp) (PConst nia_q_0))) ; poly 13
(assert (let ((a!1 (PAdd (PMul (PConst sel_1) (PSub (PConst redc_tp) (PConst 16665365161116198281))) (PMul (PSub (PConst 1) (PConst sel_1)) (PConst redc_tp))))) (eqP (PConst redc_out) a!1))) ; poly 14
(assert (eqP (PConst out) (PConst redc_out))) ; poly 15
(assert (not (eqmodP1 (PConst out) (PMul (PConst in) (PConst 4572788147699284098)) (PConst 16665365161116198281)))) ; poly 16
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(check-sat)
(exit)
