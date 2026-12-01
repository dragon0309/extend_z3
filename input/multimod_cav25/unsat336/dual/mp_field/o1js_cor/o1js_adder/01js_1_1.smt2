; smt2-translate --mode dual (eq=both,mod=both,disj=both,neg=both)
; source: work/multimod_cav25/qf_nia/mp_field/o1js_cor/o1js_adder/01js_1_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 3/3/3/3 neg 1/1/1/1 other 12/0/12/0; selectors 0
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
; algebraic part
(assert (let ((a!1 (PMul (PSub (PConst in_s0) (PNeg (PConst 1))) (PSub (PConst in_s0) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 0
(assert (let ((a!1 (PMul (PSub (PConst c0) (PNeg (PConst 1))) (PSub (PConst c0) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c0) (PConst 1))) (PConst 0)))) ; poly 1
(assert (eqP (PMul (PSub (PConst q0) (PConst 0)) (PSub (PConst q0) (PConst in_s0))) (PConst 0))) ; poly 2
(assert (let ((a!1 (PMul (PConst in_s0) (PAdd (PConst in_x0.0) (PMul (PConst 309485009821345068724781056) (PConst in_x0.1)))))) (let ((a!2 (PAdd a!1 (PMul (PNeg (PConst 24303460556453043484310010803329790766052785487789777)) (PConst q0))))) (let ((a!3 (PAdd a!2 (PMul (PNeg (PConst 95780971304118053647396689196894323976171195136475136)) (PConst c0))))) (eqmodP1 (PAdd (PConst r0) (PMul (PConst 309485009821345068724781056) (PConst r1))) a!3 (PConst 25627131419012161453852508654105752825906546466908865140940902146335238715499)))))) ; poly 15
(assert (let ((a!1 (PAdd (PMul (PConst in_s0) (PConst in_x0.2)) (PMul (PNeg (PConst 270607553810660374861887)) (PConst q0))))) (eqmodP1 (PConst r2) (PAdd a!1 (PConst c0)) (PConst 25627131419012161453852508654105752825906546466908865140940902146335238715499)))) ; poly 16
(assert (let ((a!1 (PAdd (PAdd (PConst in_x0.0) (PMul (PConst 309485009821345068724781056) (PConst in_x0.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x0.2)))) (a!2 (PAdd (PAdd (PConst r0) (PMul (PConst 309485009821345068724781056) (PConst r1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst r2))))) (not (eqmodP1 (PMul (PConst in_s0) a!1) a!2 (PConst 25919054346216443422676750311676725758534304309821607274305151706837497331409))))) ; poly 17
(check-sat)
(exit)
