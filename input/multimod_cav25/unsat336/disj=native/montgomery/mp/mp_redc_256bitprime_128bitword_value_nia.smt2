; smt2-translate --mode disj=native (eq=both,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/mp/mp_redc_256bitprime_128bitword_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 25/25/25/25 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 52/0/52/0; selectors 0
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
(declare-fun redc_t0_1 () Int)
(declare-fun redc_m1 () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun redc_t0_2 () Int)
(declare-fun nia_q_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun redc_t0_3 () Int)
(declare-fun nia_q_2 () Int)
(declare-fun nia_r_3 () Int)
(declare-fun redc_t0_4 () Int)
(declare-fun nia_r_4 () Int)
(declare-fun nia_r_5 () Int)
(declare-fun nia_r_6 () Int)
(declare-fun nia_r_7 () Int)
(declare-fun nia_r_8 () Int)
(declare-fun in0 () Int)
(declare-fun redc_m0 () Int)
(declare-fun nia_q_8 () Int)
(declare-fun nia_r_9 () Int)
(declare-fun in1 () Int)
(declare-fun nia_q_9 () Int)
(declare-fun nia_r_10 () Int)
(declare-fun in2 () Int)
(declare-fun nia_q_10 () Int)
(declare-fun nia_r_11 () Int)
(declare-fun in3 () Int)
(declare-fun nia_q_11 () Int)
(declare-fun nia_r_12 () Int)
(declare-fun nia_r_13 () Int)
(declare-fun nia_r_14 () Int)
(declare-fun nia_r_15 () Int)
(declare-fun nia_r_16 () Int)
(declare-fun nia_r_17 () Int)
(declare-fun redc_t0_0 () Int)
(declare-fun redc_t1_1 () Int)
(declare-fun redc_t1_2 () Int)
(declare-fun redc_t1_3 () Int)
(declare-fun redc_t1_4 () Int)
(declare-fun redc_s0 () Int)
(declare-fun redc_s1 () Int)
(declare-fun redc_s2 () Int)
(declare-fun redc_subn_subfull () Int)
(declare-fun redc_subn_intodigits_digit0 () Int)
(declare-fun redc_subn_intodigits_digit1 () Int)
(declare-fun redc_subn_intodigits_digit2 () Int)
(declare-fun out0 () Int)
(declare-fun out1 () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 340282366920938463463374607431768211456)) ; native 1
(assert (let ((a!1 (mod (- (+ redc_t0_1 (* redc_m1 282060125519940731051999536383761860723) 0) nia_r_0) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 2
(assert (= (- (+ redc_t0_1 (* redc_m1 282060125519940731051999536383761860723) 0) nia_r_0) (* nia_q_0 340282366920938463463374607431768211456))) ; native 3
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 340282366920938463463374607431768211456)) ; native 5
(assert (let ((a!1 (mod (- (+ redc_t0_2 (* redc_m1 307915177046324499961648230917055122448) nia_q_0) nia_r_1) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 6
(assert (= (- (+ redc_t0_2 (* redc_m1 307915177046324499961648230917055122448) nia_q_0) nia_r_1) (* nia_q_1 340282366920938463463374607431768211456))) ; native 7
(assert (>= nia_r_2 0)) ; native 8
(assert (< nia_r_2 340282366920938463463374607431768211456)) ; native 9
(assert (= (mod (- (+ redc_t0_3 nia_q_1) nia_r_2) 340282366920938463463374607431768211456) 0)) ; native 10
(assert (= (- (+ redc_t0_3 nia_q_1) nia_r_2) (* nia_q_2 340282366920938463463374607431768211456))) ; native 11
(assert (>= nia_r_3 0)) ; native 12
(assert (< nia_r_3 340282366920938463463374607431768211456)) ; native 13
(assert (= (mod (- (+ redc_t0_4 nia_q_2) nia_r_3) 340282366920938463463374607431768211456) 0)) ; native 14
(assert (>= nia_r_4 0)) ; native 15
(assert (< nia_r_4 340282366920938463463374607431768211456)) ; native 16
(assert (= (mod (- (+ redc_t0_3 nia_q_1) nia_r_4) 340282366920938463463374607431768211456) 0)) ; native 17
(assert (>= nia_r_5 0)) ; native 18
(assert (< nia_r_5 340282366920938463463374607431768211456)) ; native 19
(assert (let ((a!1 (mod (- (+ redc_t0_2 (* redc_m1 307915177046324499961648230917055122448) nia_q_0) nia_r_5) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 20
(assert (>= nia_r_6 0)) ; native 21
(assert (< nia_r_6 340282366920938463463374607431768211456)) ; native 22
(assert (let ((a!1 (mod (- (+ redc_t0_1 (* redc_m1 282060125519940731051999536383761860723) 0) nia_r_6) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 23
(assert (>= nia_r_7 0)) ; native 24
(assert (< nia_r_7 340282366920938463463374607431768211456)) ; native 25
(assert (= (mod (- (* redc_t0_1 240152663244929732723186430684931056453) nia_r_7) 340282366920938463463374607431768211456) 0)) ; native 26
(assert (>= nia_r_8 0)) ; native 27
(assert (< nia_r_8 340282366920938463463374607431768211456)) ; native 28
(assert (let ((a!1 (mod (- (+ in0 (* redc_m0 282060125519940731051999536383761860723) 0) nia_r_8) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 29
(assert (= (- (+ in0 (* redc_m0 282060125519940731051999536383761860723) 0) nia_r_8) (* nia_q_8 340282366920938463463374607431768211456))) ; native 30
(assert (>= nia_r_9 0)) ; native 31
(assert (< nia_r_9 340282366920938463463374607431768211456)) ; native 32
(assert (let ((a!1 (mod (- (+ in1 (* redc_m0 307915177046324499961648230917055122448) nia_q_8) nia_r_9) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 33
(assert (= (- (+ in1 (* redc_m0 307915177046324499961648230917055122448) nia_q_8) nia_r_9) (* nia_q_9 340282366920938463463374607431768211456))) ; native 34
(assert (>= nia_r_10 0)) ; native 35
(assert (< nia_r_10 340282366920938463463374607431768211456)) ; native 36
(assert (= (mod (- (+ in2 nia_q_9) nia_r_10) 340282366920938463463374607431768211456) 0)) ; native 37
(assert (= (- (+ in2 nia_q_9) nia_r_10) (* nia_q_10 340282366920938463463374607431768211456))) ; native 38
(assert (>= nia_r_11 0)) ; native 39
(assert (< nia_r_11 340282366920938463463374607431768211456)) ; native 40
(assert (= (mod (- (+ in3 nia_q_10) nia_r_11) 340282366920938463463374607431768211456) 0)) ; native 41
(assert (= (- (+ in3 nia_q_10) nia_r_11) (* nia_q_11 340282366920938463463374607431768211456))) ; native 42
(assert (>= nia_r_12 0)) ; native 43
(assert (< nia_r_12 340282366920938463463374607431768211456)) ; native 44
(assert (= (mod (- (+ 0 nia_q_11) nia_r_12) 340282366920938463463374607431768211456) 0)) ; native 45
(assert (>= nia_r_13 0)) ; native 46
(assert (< nia_r_13 340282366920938463463374607431768211456)) ; native 47
(assert (= (mod (- (+ in3 nia_q_10) nia_r_13) 340282366920938463463374607431768211456) 0)) ; native 48
(assert (>= nia_r_14 0)) ; native 49
(assert (< nia_r_14 340282366920938463463374607431768211456)) ; native 50
(assert (= (mod (- (+ in2 nia_q_9) nia_r_14) 340282366920938463463374607431768211456) 0)) ; native 51
(assert (>= nia_r_15 0)) ; native 52
(assert (< nia_r_15 340282366920938463463374607431768211456)) ; native 53
(assert (let ((a!1 (mod (- (+ in1 (* redc_m0 307915177046324499961648230917055122448) nia_q_8) nia_r_15) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 54
(assert (>= nia_r_16 0)) ; native 55
(assert (< nia_r_16 340282366920938463463374607431768211456)) ; native 56
(assert (let ((a!1 (mod (- (+ in0 (* redc_m0 282060125519940731051999536383761860723) 0) nia_r_16) 340282366920938463463374607431768211456))) (= a!1 0))) ; native 57
(assert (>= nia_r_17 0)) ; native 58
(assert (< nia_r_17 340282366920938463463374607431768211456)) ; native 59
(assert (= (mod (- (* in0 240152663244929732723186430684931056453) nia_r_17) 340282366920938463463374607431768211456) 0)) ; native 60
(assert (let ((a!1 (* 340282366920938463463374607431768211456 (+ in2 (* 340282366920938463463374607431768211456 (+ in3 0)))))) (>= (+ in0 (* 340282366920938463463374607431768211456 (+ in1 a!1))) 0))) ; native 61
(assert (let ((a!1 (* 340282366920938463463374607431768211456 (+ in2 (* 340282366920938463463374607431768211456 (+ in3 0)))))) (< (+ in0 (* 340282366920938463463374607431768211456 (+ in1 a!1))) 12132475713943181063005460615046154684474821533903389709813681932889231199713399347579407329848054318174751340082023192467410455093574730132941466339639296))) ; native 62
(assert (>= in0 0)) ; native 63
(assert (< in0 340282366920938463463374607431768211456)) ; native 64
(assert (>= in1 0)) ; native 65
(assert (< in1 340282366920938463463374607431768211456)) ; native 66
(assert (>= in2 0)) ; native 67
(assert (< in2 340282366920938463463374607431768211456)) ; native 68
(assert (>= in3 0)) ; native 69
(assert (< in3 340282366920938463463374607431768211456)) ; native 70
(assert (= redc_m0 nia_r_17)) ; native 71
(assert (= redc_t0_0 nia_r_16)) ; native 72
(assert (= redc_t0_1 nia_r_15)) ; native 73
(assert (= redc_t0_2 nia_r_14)) ; native 74
(assert (= redc_t0_3 nia_r_13)) ; native 75
(assert (= redc_t0_4 nia_r_12)) ; native 76
(assert (= redc_m1 nia_r_7)) ; native 77
(assert (= redc_t1_1 nia_r_6)) ; native 78
(assert (= redc_t1_2 nia_r_5)) ; native 79
(assert (= redc_t1_3 nia_r_4)) ; native 80
(assert (= redc_t1_4 nia_r_3)) ; native 81
(assert (= redc_s0 redc_t1_2)) ; native 82
(assert (= redc_s1 redc_t1_3)) ; native 83
(assert (= redc_s2 redc_t1_4)) ; native 84
(assert (let ((a!1 (* 340282366920938463463374607431768211456 (+ redc_s1 (* 340282366920938463463374607431768211456 (+ redc_s2 0)))))) (= redc_subn_subfull (- (+ redc_s0 a!1) 104778105256203122476811608356217768784378415327527922373614250378319798225011)))) ; native 85
(assert (>= redc_subn_intodigits_digit0 0)) ; native 86
(assert (< redc_subn_intodigits_digit0 340282366920938463463374607431768211456)) ; native 87
(assert (>= redc_subn_intodigits_digit1 0)) ; native 88
(assert (< redc_subn_intodigits_digit1 340282366920938463463374607431768211456)) ; native 89
(assert (>= redc_subn_intodigits_digit2 0)) ; native 90
(assert (< redc_subn_intodigits_digit2 340282366920938463463374607431768211456)) ; native 91
(assert (let ((a!1 (* 340282366920938463463374607431768211456 (+ redc_subn_intodigits_digit1 (* 340282366920938463463374607431768211456 (+ redc_subn_intodigits_digit2 0)))))) (= (+ redc_subn_intodigits_digit0 a!1) redc_subn_subfull))) ; native 92
(assert (= out0 redc_subn_intodigits_digit0)) ; native 93
(assert (= out1 redc_subn_intodigits_digit1)) ; native 94
(assert (let ((a!1 (* 340282366920938463463374607431768211456 (+ in2 (* 340282366920938463463374607431768211456 (+ in3 0)))))) (let ((a!2 (* (+ in0 (* 340282366920938463463374607431768211456 (+ in1 a!1))) 83234269598773950106014588724403805476263708192231729699013207990468273687512))) (let ((a!3 (- (+ out0 (* 340282366920938463463374607431768211456 (+ out1 0))) a!2))) (not (= (mod a!3 104778105256203122476811608356217768784378415327527922373614250378319798225011) 0)))))) ; native 95
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 282060125519940731051999536383761860723))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_0) (PConst 340282366920938463463374607431768211456)))) ; poly 2
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 282060125519940731051999536383761860723))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_0)) (PMul (PConst nia_q_0) (PConst 340282366920938463463374607431768211456))))) ; poly 3
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 307915177046324499961648230917055122448))) (PConst nia_q_0)))) (eqmodP1 a!1 (PConst nia_r_1) (PConst 340282366920938463463374607431768211456)))) ; poly 6
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 307915177046324499961648230917055122448))) (PConst nia_q_0)))) (eqP (PSub a!1 (PConst nia_r_1)) (PMul (PConst nia_q_1) (PConst 340282366920938463463374607431768211456))))) ; poly 7
(assert (eqmodP1 (PAdd (PConst redc_t0_3) (PConst nia_q_1)) (PConst nia_r_2) (PConst 340282366920938463463374607431768211456))) ; poly 10
(assert (eqP (PSub (PAdd (PConst redc_t0_3) (PConst nia_q_1)) (PConst nia_r_2)) (PMul (PConst nia_q_2) (PConst 340282366920938463463374607431768211456)))) ; poly 11
(assert (eqmodP1 (PAdd (PConst redc_t0_4) (PConst nia_q_2)) (PConst nia_r_3) (PConst 340282366920938463463374607431768211456))) ; poly 14
(assert (eqmodP1 (PAdd (PConst redc_t0_3) (PConst nia_q_1)) (PConst nia_r_4) (PConst 340282366920938463463374607431768211456))) ; poly 17
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 307915177046324499961648230917055122448))) (PConst nia_q_0)))) (eqmodP1 a!1 (PConst nia_r_5) (PConst 340282366920938463463374607431768211456)))) ; poly 20
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 282060125519940731051999536383761860723))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_6) (PConst 340282366920938463463374607431768211456)))) ; poly 23
(assert (eqmodP1 (PMul (PConst redc_t0_1) (PConst 240152663244929732723186430684931056453)) (PConst nia_r_7) (PConst 340282366920938463463374607431768211456))) ; poly 26
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 282060125519940731051999536383761860723))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_8) (PConst 340282366920938463463374607431768211456)))) ; poly 29
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 282060125519940731051999536383761860723))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_8)) (PMul (PConst nia_q_8) (PConst 340282366920938463463374607431768211456))))) ; poly 30
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 307915177046324499961648230917055122448))) (PConst nia_q_8)))) (eqmodP1 a!1 (PConst nia_r_9) (PConst 340282366920938463463374607431768211456)))) ; poly 33
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 307915177046324499961648230917055122448))) (PConst nia_q_8)))) (eqP (PSub a!1 (PConst nia_r_9)) (PMul (PConst nia_q_9) (PConst 340282366920938463463374607431768211456))))) ; poly 34
(assert (eqmodP1 (PAdd (PConst in2) (PConst nia_q_9)) (PConst nia_r_10) (PConst 340282366920938463463374607431768211456))) ; poly 37
(assert (eqP (PSub (PAdd (PConst in2) (PConst nia_q_9)) (PConst nia_r_10)) (PMul (PConst nia_q_10) (PConst 340282366920938463463374607431768211456)))) ; poly 38
(assert (eqmodP1 (PAdd (PConst in3) (PConst nia_q_10)) (PConst nia_r_11) (PConst 340282366920938463463374607431768211456))) ; poly 41
(assert (eqP (PSub (PAdd (PConst in3) (PConst nia_q_10)) (PConst nia_r_11)) (PMul (PConst nia_q_11) (PConst 340282366920938463463374607431768211456)))) ; poly 42
(assert (eqmodP1 (PAdd (PConst 0) (PConst nia_q_11)) (PConst nia_r_12) (PConst 340282366920938463463374607431768211456))) ; poly 45
(assert (eqmodP1 (PAdd (PConst in3) (PConst nia_q_10)) (PConst nia_r_13) (PConst 340282366920938463463374607431768211456))) ; poly 48
(assert (eqmodP1 (PAdd (PConst in2) (PConst nia_q_9)) (PConst nia_r_14) (PConst 340282366920938463463374607431768211456))) ; poly 51
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 307915177046324499961648230917055122448))) (PConst nia_q_8)))) (eqmodP1 a!1 (PConst nia_r_15) (PConst 340282366920938463463374607431768211456)))) ; poly 54
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 282060125519940731051999536383761860723))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_16) (PConst 340282366920938463463374607431768211456)))) ; poly 57
(assert (eqmodP1 (PMul (PConst in0) (PConst 240152663244929732723186430684931056453)) (PConst nia_r_17) (PConst 340282366920938463463374607431768211456))) ; poly 60
(assert (eqP (PConst redc_m0) (PConst nia_r_17))) ; poly 71
(assert (eqP (PConst redc_t0_0) (PConst nia_r_16))) ; poly 72
(assert (eqP (PConst redc_t0_1) (PConst nia_r_15))) ; poly 73
(assert (eqP (PConst redc_t0_2) (PConst nia_r_14))) ; poly 74
(assert (eqP (PConst redc_t0_3) (PConst nia_r_13))) ; poly 75
(assert (eqP (PConst redc_t0_4) (PConst nia_r_12))) ; poly 76
(assert (eqP (PConst redc_m1) (PConst nia_r_7))) ; poly 77
(assert (eqP (PConst redc_t1_1) (PConst nia_r_6))) ; poly 78
(assert (eqP (PConst redc_t1_2) (PConst nia_r_5))) ; poly 79
(assert (eqP (PConst redc_t1_3) (PConst nia_r_4))) ; poly 80
(assert (eqP (PConst redc_t1_4) (PConst nia_r_3))) ; poly 81
(assert (eqP (PConst redc_s0) (PConst redc_t1_2))) ; poly 82
(assert (eqP (PConst redc_s1) (PConst redc_t1_3))) ; poly 83
(assert (eqP (PConst redc_s2) (PConst redc_t1_4))) ; poly 84
(assert (let ((a!1 (PAdd (PConst redc_s1) (PMul (PConst 340282366920938463463374607431768211456) (PAdd (PConst redc_s2) (PConst 0)))))) (let ((a!2 (PSub (PAdd (PConst redc_s0) (PMul (PConst 340282366920938463463374607431768211456) a!1)) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011)))) (eqP (PConst redc_subn_subfull) a!2)))) ; poly 85
(assert (let ((a!1 (PAdd (PConst redc_subn_intodigits_digit1) (PMul (PConst 340282366920938463463374607431768211456) (PAdd (PConst redc_subn_intodigits_digit2) (PConst 0)))))) (eqP (PAdd (PConst redc_subn_intodigits_digit0) (PMul (PConst 340282366920938463463374607431768211456) a!1)) (PConst redc_subn_subfull)))) ; poly 92
(assert (eqP (PConst out0) (PConst redc_subn_intodigits_digit0))) ; poly 93
(assert (eqP (PConst out1) (PConst redc_subn_intodigits_digit1))) ; poly 94
(assert (let ((a!1 (PAdd (PConst out0) (PMul (PConst 340282366920938463463374607431768211456) (PAdd (PConst out1) (PConst 0))))) (a!2 (PAdd (PConst in2) (PMul (PConst 340282366920938463463374607431768211456) (PAdd (PConst in3) (PConst 0)))))) (let ((a!3 (PMul (PConst 340282366920938463463374607431768211456) (PAdd (PConst in1) (PMul (PConst 340282366920938463463374607431768211456) a!2))))) (let ((a!4 (eqmodP1 a!1 (PMul (PAdd (PConst in0) a!3) (PConst 83234269598773950106014588724403805476263708192231729699013207990468273687512)) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011)))) (not a!4))))) ; poly 95
(check-sat)
(exit)
