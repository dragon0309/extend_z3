; smt2-translate --mode eq=both,mod=native,disj=native,neg=native (eq=both,mod=native,disj=native,neg=native)
; source: work/multimod_cav25/qf_nia/mp_field/o1js_cor/o1js_adder/01js_1_0.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/0 disj 3/3/3/0 neg 1/1/1/0 other 12/0/12/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic QF_NIA)
(set-info :status unsat)
(declare-fun in_s0 () Int)
(declare-fun c0 () Int)
(declare-fun q0 () Int)
(declare-fun r0 () Int)
(declare-fun r1 () Int)
(declare-fun r2 () Int)
(declare-fun in_x0.0 () Int)
(declare-fun in_x0.1 () Int)
(declare-fun in_x0.2 () Int)
; native part
(assert (or (= in_s0 (- 1)) (= in_s0 1))) ; native 0
(assert (or (= c0 (- 1)) (= c0 0) (= c0 1))) ; native 1
(assert (or (= q0 0) (= q0 in_s0))) ; native 2
(assert (>= r0 0)) ; native 3
(assert (< r0 309485009821345068724781055)) ; native 4
(assert (>= r1 0)) ; native 5
(assert (< r1 309485009821345068724781055)) ; native 6
(assert (>= r2 0)) ; native 7
(assert (< r2 309485009821345068724781055)) ; native 8
(assert (>= in_x0.0 0)) ; native 9
(assert (< in_x0.0 309485009821345068724781055)) ; native 10
(assert (>= in_x0.1 0)) ; native 11
(assert (< in_x0.1 309485009821345068724781055)) ; native 12
(assert (>= in_x0.2 0)) ; native 13
(assert (< in_x0.2 309485009821345068724781055)) ; native 14
(assert (let ((a!1 (+ (* in_s0 (+ in_x0.0 (* 309485009821345068724781056 in_x0.1))) (* (- 24303460556453043484310010803329790766052785487789777) q0) (* (- 95780971304118053647396689196894323976171195136475136) c0)))) (let ((a!2 (mod (- (+ r0 (* 309485009821345068724781056 r1)) a!1) 25627131419012161453852508654105752825906546466908865140940902146335238715499))) (= a!2 0)))) ; native 15
(assert (let ((a!1 (- r2 (+ (* in_s0 in_x0.2) (* (- 270607553810660374861887) q0) c0)))) (= (mod a!1 25627131419012161453852508654105752825906546466908865140940902146335238715499) 0))) ; native 16
(assert (let ((a!1 (- (* in_s0 (+ in_x0.0 (* 309485009821345068724781056 in_x0.1) (* 95780971304118053647396689196894323976171195136475136 in_x0.2))) (+ r0 (* 309485009821345068724781056 r1) (* 95780971304118053647396689196894323976171195136475136 r2))))) (not (= (mod a!1 25919054346216443422676750311676725758534304309821607274305151706837497331409) 0)))) ; native 17
(check-sat)
(exit)
