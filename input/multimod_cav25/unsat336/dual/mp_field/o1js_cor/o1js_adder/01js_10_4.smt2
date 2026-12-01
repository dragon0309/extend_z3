; smt2-translate --mode dual (eq=both,mod=both,disj=both,neg=both)
; source: work/multimod_cav25/qf_nia/mp_field/o1js_cor/o1js_adder/01js_10_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 30/30/30/30 neg 1/1/1/1 other 66/0/66/0; selectors 0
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
(declare-fun in_s1 () Int)
(declare-fun in_s2 () Int)
(declare-fun in_s3 () Int)
(declare-fun in_s4 () Int)
(declare-fun in_s5 () Int)
(declare-fun in_s6 () Int)
(declare-fun in_s7 () Int)
(declare-fun in_s8 () Int)
(declare-fun in_s9 () Int)
(declare-fun c0 () Int)
(declare-fun c1 () Int)
(declare-fun c2 () Int)
(declare-fun c3 () Int)
(declare-fun c4 () Int)
(declare-fun c5 () Int)
(declare-fun c6 () Int)
(declare-fun c7 () Int)
(declare-fun c8 () Int)
(declare-fun c9 () Int)
(declare-fun q0 () Int)
(declare-fun q1 () Int)
(declare-fun q2 () Int)
(declare-fun q3 () Int)
(declare-fun q4 () Int)
(declare-fun q5 () Int)
(declare-fun q6 () Int)
(declare-fun q7 () Int)
(declare-fun q8 () Int)
(declare-fun q9 () Int)
(declare-fun r0 () Int)
(declare-fun r1 () Int)
(declare-fun r2 () Int)
(declare-fun in_x0.0 () Int)
(declare-fun in_x0.1 () Int)
(declare-fun in_x0.2 () Int)
(declare-fun in_x1.0 () Int)
(declare-fun in_x1.1 () Int)
(declare-fun in_x1.2 () Int)
(declare-fun in_x2.0 () Int)
(declare-fun in_x2.1 () Int)
(declare-fun in_x2.2 () Int)
(declare-fun in_x3.0 () Int)
(declare-fun in_x3.1 () Int)
(declare-fun in_x3.2 () Int)
(declare-fun in_x4.0 () Int)
(declare-fun in_x4.1 () Int)
(declare-fun in_x4.2 () Int)
(declare-fun in_x5.0 () Int)
(declare-fun in_x5.1 () Int)
(declare-fun in_x5.2 () Int)
(declare-fun in_x6.0 () Int)
(declare-fun in_x6.1 () Int)
(declare-fun in_x6.2 () Int)
(declare-fun in_x7.0 () Int)
(declare-fun in_x7.1 () Int)
(declare-fun in_x7.2 () Int)
(declare-fun in_x8.0 () Int)
(declare-fun in_x8.1 () Int)
(declare-fun in_x8.2 () Int)
(declare-fun in_x9.0 () Int)
(declare-fun in_x9.1 () Int)
(declare-fun in_x9.2 () Int)
; native part
(assert (or (= in_s0 (- 1)) (= in_s0 1))) ; native 0
(assert (or (= in_s1 (- 1)) (= in_s1 1))) ; native 1
(assert (or (= in_s2 (- 1)) (= in_s2 1))) ; native 2
(assert (or (= in_s3 (- 1)) (= in_s3 1))) ; native 3
(assert (or (= in_s4 (- 1)) (= in_s4 1))) ; native 4
(assert (or (= in_s5 (- 1)) (= in_s5 1))) ; native 5
(assert (or (= in_s6 (- 1)) (= in_s6 1))) ; native 6
(assert (or (= in_s7 (- 1)) (= in_s7 1))) ; native 7
(assert (or (= in_s8 (- 1)) (= in_s8 1))) ; native 8
(assert (or (= in_s9 (- 1)) (= in_s9 1))) ; native 9
(assert (or (= c0 (- 1)) (= c0 0) (= c0 1))) ; native 10
(assert (or (= c1 (- 1)) (= c1 0) (= c1 1))) ; native 11
(assert (or (= c2 (- 1)) (= c2 0) (= c2 1))) ; native 12
(assert (or (= c3 (- 1)) (= c3 0) (= c3 1))) ; native 13
(assert (or (= c4 (- 1)) (= c4 0) (= c4 1))) ; native 14
(assert (or (= c5 (- 1)) (= c5 0) (= c5 1))) ; native 15
(assert (or (= c6 (- 1)) (= c6 0) (= c6 1))) ; native 16
(assert (or (= c7 (- 1)) (= c7 0) (= c7 1))) ; native 17
(assert (or (= c8 (- 1)) (= c8 0) (= c8 1))) ; native 18
(assert (or (= c9 (- 1)) (= c9 0) (= c9 1))) ; native 19
(assert (or (= q0 0) (= q0 in_s0))) ; native 20
(assert (or (= q1 0) (= q1 in_s1))) ; native 21
(assert (or (= q2 0) (= q2 in_s2))) ; native 22
(assert (or (= q3 0) (= q3 in_s3))) ; native 23
(assert (or (= q4 0) (= q4 in_s4))) ; native 24
(assert (or (= q5 0) (= q5 in_s5))) ; native 25
(assert (or (= q6 0) (= q6 in_s6))) ; native 26
(assert (or (= q7 0) (= q7 in_s7))) ; native 27
(assert (or (= q8 0) (= q8 in_s8))) ; native 28
(assert (or (= q9 0) (= q9 in_s9))) ; native 29
(assert (>= r0 0)) ; native 30
(assert (< r0 309485009821345068724781055)) ; native 31
(assert (>= r1 0)) ; native 32
(assert (< r1 309485009821345068724781055)) ; native 33
(assert (>= r2 0)) ; native 34
(assert (< r2 309485009821345068724781055)) ; native 35
(assert (>= in_x0.0 0)) ; native 36
(assert (< in_x0.0 309485009821345068724781055)) ; native 37
(assert (>= in_x0.1 0)) ; native 38
(assert (< in_x0.1 309485009821345068724781055)) ; native 39
(assert (>= in_x0.2 0)) ; native 40
(assert (< in_x0.2 309485009821345068724781055)) ; native 41
(assert (>= in_x1.0 0)) ; native 42
(assert (< in_x1.0 309485009821345068724781055)) ; native 43
(assert (>= in_x1.1 0)) ; native 44
(assert (< in_x1.1 309485009821345068724781055)) ; native 45
(assert (>= in_x1.2 0)) ; native 46
(assert (< in_x1.2 309485009821345068724781055)) ; native 47
(assert (>= in_x2.0 0)) ; native 48
(assert (< in_x2.0 309485009821345068724781055)) ; native 49
(assert (>= in_x2.1 0)) ; native 50
(assert (< in_x2.1 309485009821345068724781055)) ; native 51
(assert (>= in_x2.2 0)) ; native 52
(assert (< in_x2.2 309485009821345068724781055)) ; native 53
(assert (>= in_x3.0 0)) ; native 54
(assert (< in_x3.0 309485009821345068724781055)) ; native 55
(assert (>= in_x3.1 0)) ; native 56
(assert (< in_x3.1 309485009821345068724781055)) ; native 57
(assert (>= in_x3.2 0)) ; native 58
(assert (< in_x3.2 309485009821345068724781055)) ; native 59
(assert (>= in_x4.0 0)) ; native 60
(assert (< in_x4.0 309485009821345068724781055)) ; native 61
(assert (>= in_x4.1 0)) ; native 62
(assert (< in_x4.1 309485009821345068724781055)) ; native 63
(assert (>= in_x4.2 0)) ; native 64
(assert (< in_x4.2 309485009821345068724781055)) ; native 65
(assert (>= in_x5.0 0)) ; native 66
(assert (< in_x5.0 309485009821345068724781055)) ; native 67
(assert (>= in_x5.1 0)) ; native 68
(assert (< in_x5.1 309485009821345068724781055)) ; native 69
(assert (>= in_x5.2 0)) ; native 70
(assert (< in_x5.2 309485009821345068724781055)) ; native 71
(assert (>= in_x6.0 0)) ; native 72
(assert (< in_x6.0 309485009821345068724781055)) ; native 73
(assert (>= in_x6.1 0)) ; native 74
(assert (< in_x6.1 309485009821345068724781055)) ; native 75
(assert (>= in_x6.2 0)) ; native 76
(assert (< in_x6.2 309485009821345068724781055)) ; native 77
(assert (>= in_x7.0 0)) ; native 78
(assert (< in_x7.0 309485009821345068724781055)) ; native 79
(assert (>= in_x7.1 0)) ; native 80
(assert (< in_x7.1 309485009821345068724781055)) ; native 81
(assert (>= in_x7.2 0)) ; native 82
(assert (< in_x7.2 309485009821345068724781055)) ; native 83
(assert (>= in_x8.0 0)) ; native 84
(assert (< in_x8.0 309485009821345068724781055)) ; native 85
(assert (>= in_x8.1 0)) ; native 86
(assert (< in_x8.1 309485009821345068724781055)) ; native 87
(assert (>= in_x8.2 0)) ; native 88
(assert (< in_x8.2 309485009821345068724781055)) ; native 89
(assert (>= in_x9.0 0)) ; native 90
(assert (< in_x9.0 309485009821345068724781055)) ; native 91
(assert (>= in_x9.1 0)) ; native 92
(assert (< in_x9.1 309485009821345068724781055)) ; native 93
(assert (>= in_x9.2 0)) ; native 94
(assert (< in_x9.2 309485009821345068724781055)) ; native 95
(assert (let ((a!1 (+ (* in_s0 (+ in_x0.0 (* 309485009821345068724781056 in_x0.1))) (* in_s1 (+ in_x1.0 (* 309485009821345068724781056 in_x1.1))) (* in_s2 (+ in_x2.0 (* 309485009821345068724781056 in_x2.1))) (* in_s3 (+ in_x3.0 (* 309485009821345068724781056 in_x3.1))) (* in_s4 (+ in_x4.0 (* 309485009821345068724781056 in_x4.1))) (* in_s5 (+ in_x5.0 (* 309485009821345068724781056 in_x5.1))) (* in_s6 (+ in_x6.0 (* 309485009821345068724781056 in_x6.1))) (* in_s7 (+ in_x7.0 (* 309485009821345068724781056 in_x7.1))) (* in_s8 (+ in_x8.0 (* 309485009821345068724781056 in_x8.1))) (* in_s9 (+ in_x9.0 (* 309485009821345068724781056 in_x9.1))) (* (- 24303460556453043484310010803329790766052785487789777) (+ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9)) (* (- 95780971304118053647396689196894323976171195136475136) (+ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9))))) (let ((a!2 (mod (- (+ r0 (* 309485009821345068724781056 r1)) a!1) 25627131419012161453852508654105752825906546466908865140940902146335238715499))) (= a!2 0)))) ; native 96
(assert (let ((a!1 (- r2 (+ (* in_s0 in_x0.2) (* in_s1 in_x1.2) (* in_s2 in_x2.2) (* in_s3 in_x3.2) (* in_s4 in_x4.2) (* in_s5 in_x5.2) (* in_s6 in_x6.2) (* in_s7 in_x7.2) (* in_s8 in_x8.2) (* in_s9 in_x9.2) (* (- 270607553810660374861887) (+ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9)) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9)))) (= (mod a!1 25627131419012161453852508654105752825906546466908865140940902146335238715499) 0))) ; native 97
(assert (let ((a!1 (+ (* in_s0 (+ in_x0.0 (* 309485009821345068724781056 in_x0.1) (* 95780971304118053647396689196894323976171195136475136 in_x0.2))) (* in_s1 (+ in_x1.0 (* 309485009821345068724781056 in_x1.1) (* 95780971304118053647396689196894323976171195136475136 in_x1.2))) (* in_s2 (+ in_x2.0 (* 309485009821345068724781056 in_x2.1) (* 95780971304118053647396689196894323976171195136475136 in_x2.2))) (* in_s3 (+ in_x3.0 (* 309485009821345068724781056 in_x3.1) (* 95780971304118053647396689196894323976171195136475136 in_x3.2))) (* in_s4 (+ in_x4.0 (* 309485009821345068724781056 in_x4.1) (* 95780971304118053647396689196894323976171195136475136 in_x4.2))) (* in_s5 (+ in_x5.0 (* 309485009821345068724781056 in_x5.1) (* 95780971304118053647396689196894323976171195136475136 in_x5.2))) (* in_s6 (+ in_x6.0 (* 309485009821345068724781056 in_x6.1) (* 95780971304118053647396689196894323976171195136475136 in_x6.2))) (* in_s7 (+ in_x7.0 (* 309485009821345068724781056 in_x7.1) (* 95780971304118053647396689196894323976171195136475136 in_x7.2))) (* in_s8 (+ in_x8.0 (* 309485009821345068724781056 in_x8.1) (* 95780971304118053647396689196894323976171195136475136 in_x8.2))) (* in_s9 (+ in_x9.0 (* 309485009821345068724781056 in_x9.1) (* 95780971304118053647396689196894323976171195136475136 in_x9.2)))))) (let ((a!2 (mod (- a!1 (+ r0 (* 309485009821345068724781056 r1) (* 95780971304118053647396689196894323976171195136475136 r2))) 25919054346216443422676750311676725758534304309821607274305151706837497331409))) (not (= a!2 0))))) ; native 98
; algebraic part
(assert (let ((a!1 (PMul (PSub (PConst in_s0) (PNeg (PConst 1))) (PSub (PConst in_s0) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 0
(assert (let ((a!1 (PMul (PSub (PConst in_s1) (PNeg (PConst 1))) (PSub (PConst in_s1) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 1
(assert (let ((a!1 (PMul (PSub (PConst in_s2) (PNeg (PConst 1))) (PSub (PConst in_s2) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 2
(assert (let ((a!1 (PMul (PSub (PConst in_s3) (PNeg (PConst 1))) (PSub (PConst in_s3) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 3
(assert (let ((a!1 (PMul (PSub (PConst in_s4) (PNeg (PConst 1))) (PSub (PConst in_s4) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 4
(assert (let ((a!1 (PMul (PSub (PConst in_s5) (PNeg (PConst 1))) (PSub (PConst in_s5) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 5
(assert (let ((a!1 (PMul (PSub (PConst in_s6) (PNeg (PConst 1))) (PSub (PConst in_s6) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 6
(assert (let ((a!1 (PMul (PSub (PConst in_s7) (PNeg (PConst 1))) (PSub (PConst in_s7) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 7
(assert (let ((a!1 (PMul (PSub (PConst in_s8) (PNeg (PConst 1))) (PSub (PConst in_s8) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 8
(assert (let ((a!1 (PMul (PSub (PConst in_s9) (PNeg (PConst 1))) (PSub (PConst in_s9) (PConst 1))))) (eqP a!1 (PConst 0)))) ; poly 9
(assert (let ((a!1 (PMul (PSub (PConst c0) (PNeg (PConst 1))) (PSub (PConst c0) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c0) (PConst 1))) (PConst 0)))) ; poly 10
(assert (let ((a!1 (PMul (PSub (PConst c1) (PNeg (PConst 1))) (PSub (PConst c1) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c1) (PConst 1))) (PConst 0)))) ; poly 11
(assert (let ((a!1 (PMul (PSub (PConst c2) (PNeg (PConst 1))) (PSub (PConst c2) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c2) (PConst 1))) (PConst 0)))) ; poly 12
(assert (let ((a!1 (PMul (PSub (PConst c3) (PNeg (PConst 1))) (PSub (PConst c3) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c3) (PConst 1))) (PConst 0)))) ; poly 13
(assert (let ((a!1 (PMul (PSub (PConst c4) (PNeg (PConst 1))) (PSub (PConst c4) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c4) (PConst 1))) (PConst 0)))) ; poly 14
(assert (let ((a!1 (PMul (PSub (PConst c5) (PNeg (PConst 1))) (PSub (PConst c5) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c5) (PConst 1))) (PConst 0)))) ; poly 15
(assert (let ((a!1 (PMul (PSub (PConst c6) (PNeg (PConst 1))) (PSub (PConst c6) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c6) (PConst 1))) (PConst 0)))) ; poly 16
(assert (let ((a!1 (PMul (PSub (PConst c7) (PNeg (PConst 1))) (PSub (PConst c7) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c7) (PConst 1))) (PConst 0)))) ; poly 17
(assert (let ((a!1 (PMul (PSub (PConst c8) (PNeg (PConst 1))) (PSub (PConst c8) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c8) (PConst 1))) (PConst 0)))) ; poly 18
(assert (let ((a!1 (PMul (PSub (PConst c9) (PNeg (PConst 1))) (PSub (PConst c9) (PConst 0))))) (eqP (PMul a!1 (PSub (PConst c9) (PConst 1))) (PConst 0)))) ; poly 19
(assert (eqP (PMul (PSub (PConst q0) (PConst 0)) (PSub (PConst q0) (PConst in_s0))) (PConst 0))) ; poly 20
(assert (eqP (PMul (PSub (PConst q1) (PConst 0)) (PSub (PConst q1) (PConst in_s1))) (PConst 0))) ; poly 21
(assert (eqP (PMul (PSub (PConst q2) (PConst 0)) (PSub (PConst q2) (PConst in_s2))) (PConst 0))) ; poly 22
(assert (eqP (PMul (PSub (PConst q3) (PConst 0)) (PSub (PConst q3) (PConst in_s3))) (PConst 0))) ; poly 23
(assert (eqP (PMul (PSub (PConst q4) (PConst 0)) (PSub (PConst q4) (PConst in_s4))) (PConst 0))) ; poly 24
(assert (eqP (PMul (PSub (PConst q5) (PConst 0)) (PSub (PConst q5) (PConst in_s5))) (PConst 0))) ; poly 25
(assert (eqP (PMul (PSub (PConst q6) (PConst 0)) (PSub (PConst q6) (PConst in_s6))) (PConst 0))) ; poly 26
(assert (eqP (PMul (PSub (PConst q7) (PConst 0)) (PSub (PConst q7) (PConst in_s7))) (PConst 0))) ; poly 27
(assert (eqP (PMul (PSub (PConst q8) (PConst 0)) (PSub (PConst q8) (PConst in_s8))) (PConst 0))) ; poly 28
(assert (eqP (PMul (PSub (PConst q9) (PConst 0)) (PSub (PConst q9) (PConst in_s9))) (PConst 0))) ; poly 29
(assert (let ((a!1 (PMul (PConst in_s0) (PAdd (PConst in_x0.0) (PMul (PConst 309485009821345068724781056) (PConst in_x0.1))))) (a!2 (PMul (PConst in_s1) (PAdd (PConst in_x1.0) (PMul (PConst 309485009821345068724781056) (PConst in_x1.1))))) (a!3 (PMul (PConst in_s2) (PAdd (PConst in_x2.0) (PMul (PConst 309485009821345068724781056) (PConst in_x2.1))))) (a!4 (PMul (PConst in_s3) (PAdd (PConst in_x3.0) (PMul (PConst 309485009821345068724781056) (PConst in_x3.1))))) (a!5 (PMul (PConst in_s4) (PAdd (PConst in_x4.0) (PMul (PConst 309485009821345068724781056) (PConst in_x4.1))))) (a!7 (PMul (PConst in_s5) (PAdd (PConst in_x5.0) (PMul (PConst 309485009821345068724781056) (PConst in_x5.1))))) (a!8 (PMul (PConst in_s6) (PAdd (PConst in_x6.0) (PMul (PConst 309485009821345068724781056) (PConst in_x6.1))))) (a!9 (PMul (PConst in_s7) (PAdd (PConst in_x7.0) (PMul (PConst 309485009821345068724781056) (PConst in_x7.1))))) (a!10 (PMul (PConst in_s8) (PAdd (PConst in_x8.0) (PMul (PConst 309485009821345068724781056) (PConst in_x8.1))))) (a!12 (PMul (PConst in_s9) (PAdd (PConst in_x9.0) (PMul (PConst 309485009821345068724781056) (PConst in_x9.1))))) (a!13 (PAdd (PAdd (PAdd (PConst q0) (PConst q1)) (PConst q2)) (PConst q3))) (a!17 (PAdd (PAdd (PAdd (PConst c0) (PConst c1)) (PConst c2)) (PConst c3)))) (let ((a!6 (PAdd (PAdd (PAdd (PAdd a!1 a!2) a!3) a!4) a!5)) (a!14 (PAdd (PAdd (PAdd a!13 (PConst q4)) (PConst q5)) (PConst q6))) (a!18 (PAdd (PAdd (PAdd a!17 (PConst c4)) (PConst c5)) (PConst c6)))) (let ((a!11 (PAdd (PAdd (PAdd (PAdd a!6 a!7) a!8) a!9) a!10)) (a!15 (PAdd (PAdd (PAdd a!14 (PConst q7)) (PConst q8)) (PConst q9))) (a!19 (PAdd (PAdd (PAdd a!18 (PConst c7)) (PConst c8)) (PConst c9)))) (let ((a!16 (PAdd (PAdd a!11 a!12) (PMul (PNeg (PConst 24303460556453043484310010803329790766052785487789777)) a!15)))) (let ((a!20 (PAdd a!16 (PMul (PNeg (PConst 95780971304118053647396689196894323976171195136475136)) a!19)))) (eqmodP1 (PAdd (PConst r0) (PMul (PConst 309485009821345068724781056) (PConst r1))) a!20 (PConst 25627131419012161453852508654105752825906546466908865140940902146335238715499)))))))) ; poly 96
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst in_s0) (PConst in_x0.2)) (PMul (PConst in_s1) (PConst in_x1.2))) (PMul (PConst in_s2) (PConst in_x2.2)))) (a!5 (PAdd (PAdd (PAdd (PConst q0) (PConst q1)) (PConst q2)) (PConst q3))) (a!9 (PAdd (PAdd (PAdd (PConst c0) (PConst c1)) (PConst c2)) (PConst c3)))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst in_s3) (PConst in_x3.2))) (PMul (PConst in_s4) (PConst in_x4.2)))) (a!6 (PAdd (PAdd (PAdd a!5 (PConst q4)) (PConst q5)) (PConst q6))) (a!10 (PAdd (PAdd (PAdd a!9 (PConst c4)) (PConst c5)) (PConst c6)))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst in_s5) (PConst in_x5.2))) (PMul (PConst in_s6) (PConst in_x6.2)))) (a!7 (PAdd (PAdd (PAdd a!6 (PConst q7)) (PConst q8)) (PConst q9))) (a!11 (PAdd (PAdd (PAdd a!10 (PConst c7)) (PConst c8)) (PConst c9)))) (let ((a!4 (PAdd (PAdd a!3 (PMul (PConst in_s7) (PConst in_x7.2))) (PMul (PConst in_s8) (PConst in_x8.2))))) (let ((a!8 (PAdd (PAdd a!4 (PMul (PConst in_s9) (PConst in_x9.2))) (PMul (PNeg (PConst 270607553810660374861887)) a!7)))) (eqmodP1 (PConst r2) (PAdd a!8 a!11) (PConst 25627131419012161453852508654105752825906546466908865140940902146335238715499)))))))) ; poly 97
(assert (let ((a!1 (PAdd (PAdd (PConst in_x0.0) (PMul (PConst 309485009821345068724781056) (PConst in_x0.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x0.2)))) (a!2 (PAdd (PAdd (PConst in_x1.0) (PMul (PConst 309485009821345068724781056) (PConst in_x1.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x1.2)))) (a!3 (PAdd (PAdd (PConst in_x2.0) (PMul (PConst 309485009821345068724781056) (PConst in_x2.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x2.2)))) (a!5 (PAdd (PAdd (PConst in_x3.0) (PMul (PConst 309485009821345068724781056) (PConst in_x3.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x3.2)))) (a!6 (PAdd (PAdd (PConst in_x4.0) (PMul (PConst 309485009821345068724781056) (PConst in_x4.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x4.2)))) (a!8 (PAdd (PAdd (PConst in_x5.0) (PMul (PConst 309485009821345068724781056) (PConst in_x5.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x5.2)))) (a!9 (PAdd (PAdd (PConst in_x6.0) (PMul (PConst 309485009821345068724781056) (PConst in_x6.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x6.2)))) (a!11 (PAdd (PAdd (PConst in_x7.0) (PMul (PConst 309485009821345068724781056) (PConst in_x7.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x7.2)))) (a!12 (PAdd (PAdd (PConst in_x8.0) (PMul (PConst 309485009821345068724781056) (PConst in_x8.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x8.2)))) (a!14 (PAdd (PAdd (PConst in_x9.0) (PMul (PConst 309485009821345068724781056) (PConst in_x9.1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst in_x9.2)))) (a!15 (PAdd (PAdd (PConst r0) (PMul (PConst 309485009821345068724781056) (PConst r1))) (PMul (PConst 95780971304118053647396689196894323976171195136475136) (PConst r2))))) (let ((a!4 (PAdd (PAdd (PMul (PConst in_s0) a!1) (PMul (PConst in_s1) a!2)) (PMul (PConst in_s2) a!3)))) (let ((a!7 (PAdd (PAdd a!4 (PMul (PConst in_s3) a!5)) (PMul (PConst in_s4) a!6)))) (let ((a!10 (PAdd (PAdd a!7 (PMul (PConst in_s5) a!8)) (PMul (PConst in_s6) a!9)))) (let ((a!13 (PAdd (PAdd a!10 (PMul (PConst in_s7) a!11)) (PMul (PConst in_s8) a!12)))) (let ((a!16 (eqmodP1 (PAdd a!13 (PMul (PConst in_s9) a!14)) a!15 (PConst 25919054346216443422676750311676725758534304309821607274305151706837497331409)))) (not a!16)))))))) ; poly 98
(check-sat)
(exit)
