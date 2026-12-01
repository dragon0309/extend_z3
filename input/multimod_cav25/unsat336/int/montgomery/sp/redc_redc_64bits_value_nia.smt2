; smt2-translate --mode int (eq=native,mod=native,disj=native,neg=native)
; source: work/multimod_cav25/qf_nia/montgomery/sp/redc_redc_64bits_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 5/5/5/0 mod 3/3/3/0 disj 0/0/0/0 neg 1/1/1/0 other 8/0/8/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic QF_NIA)
(set-info :status unsat)
(declare-fun nia_r_0 () Int)
(declare-fun in () Int)
(declare-fun redc_m () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun redc_tp () Int)
(declare-fun redc_out () Int)
(declare-fun out () Int)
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
(check-sat)
(exit)
