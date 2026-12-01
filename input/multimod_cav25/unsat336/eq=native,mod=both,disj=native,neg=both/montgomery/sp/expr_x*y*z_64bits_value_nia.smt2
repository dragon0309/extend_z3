; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/sp/expr_x*y*z_64bits_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 27/27/27/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 42/0/42/0; selectors 0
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
(declare-fun mul_0 () Int)
(declare-fun from_m_redc_m () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun nia_r_3 () Int)
(declare-fun mul () Int)
(declare-fun z_into_m_redc_out () Int)
(declare-fun mul_redc_m_0 () Int)
(declare-fun nia_q_3 () Int)
(declare-fun nia_r_4 () Int)
(declare-fun nia_r_5 () Int)
(declare-fun nia_r_6 () Int)
(declare-fun x_into_m_redc_out () Int)
(declare-fun y_into_m_redc_out () Int)
(declare-fun mul_redc_m () Int)
(declare-fun nia_q_6 () Int)
(declare-fun nia_r_7 () Int)
(declare-fun nia_r_8 () Int)
(declare-fun nia_r_9 () Int)
(declare-fun x () Int)
(declare-fun x_into_m_redc_m () Int)
(declare-fun nia_q_9 () Int)
(declare-fun nia_r_10 () Int)
(declare-fun nia_r_11 () Int)
(declare-fun nia_r_12 () Int)
(declare-fun y () Int)
(declare-fun y_into_m_redc_m () Int)
(declare-fun nia_q_12 () Int)
(declare-fun nia_r_13 () Int)
(declare-fun nia_r_14 () Int)
(declare-fun nia_r_15 () Int)
(declare-fun z () Int)
(declare-fun z_into_m_redc_m () Int)
(declare-fun nia_q_15 () Int)
(declare-fun nia_r_16 () Int)
(declare-fun nia_r_17 () Int)
(declare-fun z_into_m_redc_tp () Int)
(declare-fun y_into_m_redc_tp () Int)
(declare-fun x_into_m_redc_tp () Int)
(declare-fun mul_redc_tp () Int)
(declare-fun mul_redc_out () Int)
(declare-fun mul_redc_tp_0 () Int)
(declare-fun mul_redc_out_0 () Int)
(declare-fun from_m_redc_tp () Int)
(declare-fun from_m_redc_out () Int)
(declare-fun out () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 18446744073709551616)) ; native 1
(assert (let ((a!1 (mod (- (+ mul_0 (* from_m_redc_m 16665365161116198281)) nia_r_0) 18446744073709551616))) (= a!1 0))) ; native 2
(assert (= (- (+ mul_0 (* from_m_redc_m 16665365161116198281)) nia_r_0) (* nia_q_0 18446744073709551616))) ; native 3
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 18446744073709551616)) ; native 5
(assert (= (mod (- mul_0 nia_r_1) 18446744073709551616) 0)) ; native 6
(assert (>= nia_r_2 0)) ; native 7
(assert (< nia_r_2 18446744073709551616)) ; native 8
(assert (= (mod (- (* nia_r_1 5061578420178542407) nia_r_2) 18446744073709551616) 0)) ; native 9
(assert (>= nia_r_3 0)) ; native 10
(assert (< nia_r_3 18446744073709551616)) ; native 11
(assert (let ((a!1 (mod (- (+ (* mul z_into_m_redc_out) (* mul_redc_m_0 16665365161116198281)) nia_r_3) 18446744073709551616))) (= a!1 0))) ; native 12
(assert (= (- (+ (* mul z_into_m_redc_out) (* mul_redc_m_0 16665365161116198281)) nia_r_3) (* nia_q_3 18446744073709551616))) ; native 13
(assert (>= nia_r_4 0)) ; native 14
(assert (< nia_r_4 18446744073709551616)) ; native 15
(assert (= (mod (- (* mul z_into_m_redc_out) nia_r_4) 18446744073709551616) 0)) ; native 16
(assert (>= nia_r_5 0)) ; native 17
(assert (< nia_r_5 18446744073709551616)) ; native 18
(assert (= (mod (- (* nia_r_4 5061578420178542407) nia_r_5) 18446744073709551616) 0)) ; native 19
(assert (>= nia_r_6 0)) ; native 20
(assert (< nia_r_6 18446744073709551616)) ; native 21
(assert (let ((a!1 (mod (- (+ (* x_into_m_redc_out y_into_m_redc_out) (* mul_redc_m 16665365161116198281)) nia_r_6) 18446744073709551616))) (= a!1 0))) ; native 22
(assert (= (- (+ (* x_into_m_redc_out y_into_m_redc_out) (* mul_redc_m 16665365161116198281)) nia_r_6) (* nia_q_6 18446744073709551616))) ; native 23
(assert (>= nia_r_7 0)) ; native 24
(assert (< nia_r_7 18446744073709551616)) ; native 25
(assert (= (mod (- (* x_into_m_redc_out y_into_m_redc_out) nia_r_7) 18446744073709551616) 0)) ; native 26
(assert (>= nia_r_8 0)) ; native 27
(assert (< nia_r_8 18446744073709551616)) ; native 28
(assert (= (mod (- (* nia_r_7 5061578420178542407) nia_r_8) 18446744073709551616) 0)) ; native 29
(assert (>= nia_r_9 0)) ; native 30
(assert (< nia_r_9 18446744073709551616)) ; native 31
(assert (let ((a!1 (mod (- (+ (* x 10486058040247411932) (* x_into_m_redc_m 16665365161116198281)) nia_r_9) 18446744073709551616))) (= a!1 0))) ; native 32
(assert (= (- (+ (* x 10486058040247411932) (* x_into_m_redc_m 16665365161116198281)) nia_r_9) (* nia_q_9 18446744073709551616))) ; native 33
(assert (>= nia_r_10 0)) ; native 34
(assert (< nia_r_10 18446744073709551616)) ; native 35
(assert (= (mod (- (* x 10486058040247411932) nia_r_10) 18446744073709551616) 0)) ; native 36
(assert (>= nia_r_11 0)) ; native 37
(assert (< nia_r_11 18446744073709551616)) ; native 38
(assert (= (mod (- (* nia_r_10 5061578420178542407) nia_r_11) 18446744073709551616) 0)) ; native 39
(assert (>= nia_r_12 0)) ; native 40
(assert (< nia_r_12 18446744073709551616)) ; native 41
(assert (let ((a!1 (mod (- (+ (* y 10486058040247411932) (* y_into_m_redc_m 16665365161116198281)) nia_r_12) 18446744073709551616))) (= a!1 0))) ; native 42
(assert (= (- (+ (* y 10486058040247411932) (* y_into_m_redc_m 16665365161116198281)) nia_r_12) (* nia_q_12 18446744073709551616))) ; native 43
(assert (>= nia_r_13 0)) ; native 44
(assert (< nia_r_13 18446744073709551616)) ; native 45
(assert (= (mod (- (* y 10486058040247411932) nia_r_13) 18446744073709551616) 0)) ; native 46
(assert (>= nia_r_14 0)) ; native 47
(assert (< nia_r_14 18446744073709551616)) ; native 48
(assert (= (mod (- (* nia_r_13 5061578420178542407) nia_r_14) 18446744073709551616) 0)) ; native 49
(assert (>= nia_r_15 0)) ; native 50
(assert (< nia_r_15 18446744073709551616)) ; native 51
(assert (let ((a!1 (mod (- (+ (* z 10486058040247411932) (* z_into_m_redc_m 16665365161116198281)) nia_r_15) 18446744073709551616))) (= a!1 0))) ; native 52
(assert (= (- (+ (* z 10486058040247411932) (* z_into_m_redc_m 16665365161116198281)) nia_r_15) (* nia_q_15 18446744073709551616))) ; native 53
(assert (>= nia_r_16 0)) ; native 54
(assert (< nia_r_16 18446744073709551616)) ; native 55
(assert (= (mod (- (* z 10486058040247411932) nia_r_16) 18446744073709551616) 0)) ; native 56
(assert (>= nia_r_17 0)) ; native 57
(assert (< nia_r_17 18446744073709551616)) ; native 58
(assert (= (mod (- (* nia_r_16 5061578420178542407) nia_r_17) 18446744073709551616) 0)) ; native 59
(assert (>= z 0)) ; native 60
(assert (< z 16665365161116198281)) ; native 61
(assert (= z_into_m_redc_m nia_r_17)) ; native 62
(assert (= z_into_m_redc_tp nia_q_15)) ; native 63
(assert (= z_into_m_redc_out (ite (>= z_into_m_redc_tp 16665365161116198281) (- z_into_m_redc_tp 16665365161116198281) z_into_m_redc_tp))) ; native 64
(assert (>= y 0)) ; native 65
(assert (< y 16665365161116198281)) ; native 66
(assert (= y_into_m_redc_m nia_r_14)) ; native 67
(assert (= y_into_m_redc_tp nia_q_12)) ; native 68
(assert (= y_into_m_redc_out (ite (>= y_into_m_redc_tp 16665365161116198281) (- y_into_m_redc_tp 16665365161116198281) y_into_m_redc_tp))) ; native 69
(assert (>= x 0)) ; native 70
(assert (< x 16665365161116198281)) ; native 71
(assert (= x_into_m_redc_m nia_r_11)) ; native 72
(assert (= x_into_m_redc_tp nia_q_9)) ; native 73
(assert (= x_into_m_redc_out (ite (>= x_into_m_redc_tp 16665365161116198281) (- x_into_m_redc_tp 16665365161116198281) x_into_m_redc_tp))) ; native 74
(assert (= mul_redc_m nia_r_8)) ; native 75
(assert (= mul_redc_tp nia_q_6)) ; native 76
(assert (= mul_redc_out (ite (>= mul_redc_tp 16665365161116198281) (- mul_redc_tp 16665365161116198281) mul_redc_tp))) ; native 77
(assert (= mul mul_redc_out)) ; native 78
(assert (= mul_redc_m_0 nia_r_5)) ; native 79
(assert (= mul_redc_tp_0 nia_q_3)) ; native 80
(assert (= mul_redc_out_0 (ite (>= mul_redc_tp_0 16665365161116198281) (- mul_redc_tp_0 16665365161116198281) mul_redc_tp_0))) ; native 81
(assert (= mul_0 mul_redc_out_0)) ; native 82
(assert (= from_m_redc_m nia_r_2)) ; native 83
(assert (= from_m_redc_tp nia_q_0)) ; native 84
(assert (= from_m_redc_out (ite (>= from_m_redc_tp 16665365161116198281) (- from_m_redc_tp 16665365161116198281) from_m_redc_tp))) ; native 85
(assert (= out from_m_redc_out)) ; native 86
(assert (let ((a!1 (= (mod (- out (* x y z)) 16665365161116198281) 0))) (not a!1))) ; native 87
; algebraic part
(assert (eqmodP1 (PAdd (PConst mul_0) (PMul (PConst from_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_0) (PConst 18446744073709551616))) ; poly 2
(assert (eqmodP1 (PConst mul_0) (PConst nia_r_1) (PConst 18446744073709551616))) ; poly 6
(assert (eqmodP1 (PMul (PConst nia_r_1) (PConst 5061578420178542407)) (PConst nia_r_2) (PConst 18446744073709551616))) ; poly 9
(assert (eqmodP1 (PAdd (PMul (PConst mul) (PConst z_into_m_redc_out)) (PMul (PConst mul_redc_m_0) (PConst 16665365161116198281))) (PConst nia_r_3) (PConst 18446744073709551616))) ; poly 12
(assert (eqmodP1 (PMul (PConst mul) (PConst z_into_m_redc_out)) (PConst nia_r_4) (PConst 18446744073709551616))) ; poly 16
(assert (eqmodP1 (PMul (PConst nia_r_4) (PConst 5061578420178542407)) (PConst nia_r_5) (PConst 18446744073709551616))) ; poly 19
(assert (eqmodP1 (PAdd (PMul (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)) (PMul (PConst mul_redc_m) (PConst 16665365161116198281))) (PConst nia_r_6) (PConst 18446744073709551616))) ; poly 22
(assert (eqmodP1 (PMul (PConst x_into_m_redc_out) (PConst y_into_m_redc_out)) (PConst nia_r_7) (PConst 18446744073709551616))) ; poly 26
(assert (eqmodP1 (PMul (PConst nia_r_7) (PConst 5061578420178542407)) (PConst nia_r_8) (PConst 18446744073709551616))) ; poly 29
(assert (eqmodP1 (PAdd (PMul (PConst x) (PConst 10486058040247411932)) (PMul (PConst x_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_9) (PConst 18446744073709551616))) ; poly 32
(assert (eqmodP1 (PMul (PConst x) (PConst 10486058040247411932)) (PConst nia_r_10) (PConst 18446744073709551616))) ; poly 36
(assert (eqmodP1 (PMul (PConst nia_r_10) (PConst 5061578420178542407)) (PConst nia_r_11) (PConst 18446744073709551616))) ; poly 39
(assert (eqmodP1 (PAdd (PMul (PConst y) (PConst 10486058040247411932)) (PMul (PConst y_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_12) (PConst 18446744073709551616))) ; poly 42
(assert (eqmodP1 (PMul (PConst y) (PConst 10486058040247411932)) (PConst nia_r_13) (PConst 18446744073709551616))) ; poly 46
(assert (eqmodP1 (PMul (PConst nia_r_13) (PConst 5061578420178542407)) (PConst nia_r_14) (PConst 18446744073709551616))) ; poly 49
(assert (eqmodP1 (PAdd (PMul (PConst z) (PConst 10486058040247411932)) (PMul (PConst z_into_m_redc_m) (PConst 16665365161116198281))) (PConst nia_r_15) (PConst 18446744073709551616))) ; poly 52
(assert (eqmodP1 (PMul (PConst z) (PConst 10486058040247411932)) (PConst nia_r_16) (PConst 18446744073709551616))) ; poly 56
(assert (eqmodP1 (PMul (PConst nia_r_16) (PConst 5061578420178542407)) (PConst nia_r_17) (PConst 18446744073709551616))) ; poly 59
(assert (let ((a!1 (eqmodP1 (PConst out) (PMul (PMul (PConst x) (PConst y)) (PConst z)) (PConst 16665365161116198281)))) (not a!1))) ; poly 87
(check-sat)
(exit)
