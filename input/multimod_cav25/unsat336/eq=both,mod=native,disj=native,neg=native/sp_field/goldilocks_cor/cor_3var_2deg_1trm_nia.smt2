; smt2-translate --mode eq=both,mod=native,disj=native,neg=native (eq=both,mod=native,disj=native,neg=native)
; source: work/multimod_cav25/qf_nia/sp_field/goldilocks_cor/cor_3var_2deg_1trm_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/0 disj 0/0/0/0 neg 1/1/1/0 other 28/0/28/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic QF_NIA)
(set-info :status unsat)
(declare-fun q_0 () Int)
(declare-fun r_0 () Int)
(declare-fun x () Int)
(declare-fun q_1 () Int)
(declare-fun r_1 () Int)
(declare-fun y () Int)
(declare-fun z () Int)
; native part
(assert (<= 0 q_0)) ; native 0
(assert (< q_0 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 1
(assert (<= 0 q_0)) ; native 2
(assert (< q_0 3564220999)) ; native 3
(assert (<= 0 r_0)) ; native 4
(assert (< r_0 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 5
(assert (<= 0 r_0)) ; native 6
(assert (< r_0 3564220999)) ; native 7
(assert (<= 0 x)) ; native 8
(assert (< x 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 9
(assert (<= 0 x)) ; native 10
(assert (< x 3564220999)) ; native 11
(assert (<= 0 q_1)) ; native 12
(assert (< q_1 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 13
(assert (<= 0 q_1)) ; native 14
(assert (< q_1 3564220999)) ; native 15
(assert (<= 0 r_1)) ; native 16
(assert (< r_1 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 17
(assert (<= 0 r_1)) ; native 18
(assert (< r_1 3564220999)) ; native 19
(assert (<= 0 y)) ; native 20
(assert (< y 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 21
(assert (<= 0 y)) ; native 22
(assert (< y 3564220999)) ; native 23
(assert (<= 0 z)) ; native 24
(assert (< z 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 25
(assert (<= 0 z)) ; native 26
(assert (< z 3564220999)) ; native 27
(assert (let ((a!1 (mod (- (* y z) (+ (* q_1 3564220999) r_1)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 28
(assert (let ((a!1 (mod (- (+ x r_1) (+ (* q_0 3564220999) r_0)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 29
(assert (let ((a!1 (mod (- r_0 (+ x (* y z))) 3564220999))) (not (= a!1 0)))) ; native 30
(check-sat)
(exit)
