; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/cor/add_cor_32b_4l_4l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 9/9/9/9 disj 0/0/0/0 neg 1/1/1/1 other 74/0/74/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic ALL)
(set-info :status unknown)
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
(declare-fun z_4 () Int)
(declare-fun add_carry_s3_carry () Int)
(declare-fun z_3 () Int)
(declare-fun add_carry_s3_out () Int)
(declare-fun z_2 () Int)
(declare-fun add_carry_s2_out () Int)
(declare-fun z_1 () Int)
(declare-fun add_carry_s1_out () Int)
(declare-fun z_0 () Int)
(declare-fun add_carry_s0_out () Int)
(declare-fun add_carry_s2_carry () Int)
(declare-fun y_3 () Int)
(declare-fun x_3 () Int)
(declare-fun add_carry_s1_carry () Int)
(declare-fun y_2 () Int)
(declare-fun x_2 () Int)
(declare-fun add_carry_s0_carry () Int)
(declare-fun y_1 () Int)
(declare-fun x_1 () Int)
(declare-fun y_0 () Int)
(declare-fun x_0 () Int)
; native part
(assert (>= z_4 0)) ; native 0
(assert (< z_4 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= add_carry_s3_carry 0)) ; native 2
(assert (< add_carry_s3_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= z_3 0)) ; native 4
(assert (< z_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= add_carry_s3_out 0)) ; native 6
(assert (< add_carry_s3_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= z_2 0)) ; native 8
(assert (< z_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= add_carry_s2_out 0)) ; native 10
(assert (< add_carry_s2_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= z_1 0)) ; native 12
(assert (< z_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= add_carry_s1_out 0)) ; native 14
(assert (< add_carry_s1_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= z_0 0)) ; native 16
(assert (< z_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= add_carry_s0_out 0)) ; native 18
(assert (< add_carry_s0_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= add_carry_s2_carry 0)) ; native 20
(assert (< add_carry_s2_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= y_3 0)) ; native 22
(assert (< y_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (>= x_3 0)) ; native 24
(assert (< x_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 25
(assert (>= add_carry_s1_carry 0)) ; native 26
(assert (< add_carry_s1_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 27
(assert (>= y_2 0)) ; native 28
(assert (< y_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 29
(assert (>= x_2 0)) ; native 30
(assert (< x_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 31
(assert (>= add_carry_s0_carry 0)) ; native 32
(assert (< add_carry_s0_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 33
(assert (>= y_1 0)) ; native 34
(assert (< y_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 35
(assert (>= x_1 0)) ; native 36
(assert (< x_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= y_0 0)) ; native 38
(assert (< y_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= x_0 0)) ; native 40
(assert (< x_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (< x_0 4294967296)) ; native 42
(assert (>= x_0 0)) ; native 43
(assert (< x_1 4294967296)) ; native 44
(assert (>= x_1 0)) ; native 45
(assert (< x_2 4294967296)) ; native 46
(assert (>= x_2 0)) ; native 47
(assert (< x_3 4294967296)) ; native 48
(assert (>= x_3 0)) ; native 49
(assert (< y_0 4294967296)) ; native 50
(assert (>= y_0 0)) ; native 51
(assert (< y_1 4294967296)) ; native 52
(assert (>= y_1 0)) ; native 53
(assert (< y_2 4294967296)) ; native 54
(assert (>= y_2 0)) ; native 55
(assert (< y_3 4294967296)) ; native 56
(assert (>= y_3 0)) ; native 57
(assert (< add_carry_s0_out 4294967296)) ; native 58
(assert (>= add_carry_s0_out 0)) ; native 59
(assert (< add_carry_s0_carry 2)) ; native 60
(assert (>= add_carry_s0_carry 0)) ; native 61
(assert (let ((a!1 (mod (- (+ (* add_carry_s0_carry 4294967296) add_carry_s0_out) (+ x_0 y_0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 62
(assert (< add_carry_s1_out 4294967296)) ; native 63
(assert (>= add_carry_s1_out 0)) ; native 64
(assert (< add_carry_s1_carry 2)) ; native 65
(assert (>= add_carry_s1_carry 0)) ; native 66
(assert (let ((a!1 (mod (- (+ (* add_carry_s1_carry 4294967296) add_carry_s1_out) (+ x_1 y_1 add_carry_s0_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 67
(assert (< add_carry_s2_out 4294967296)) ; native 68
(assert (>= add_carry_s2_out 0)) ; native 69
(assert (< add_carry_s2_carry 2)) ; native 70
(assert (>= add_carry_s2_carry 0)) ; native 71
(assert (let ((a!1 (mod (- (+ (* add_carry_s2_carry 4294967296) add_carry_s2_out) (+ x_2 y_2 add_carry_s1_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 72
(assert (< add_carry_s3_out 4294967296)) ; native 73
(assert (>= add_carry_s3_out 0)) ; native 74
(assert (< add_carry_s3_carry 2)) ; native 75
(assert (>= add_carry_s3_carry 0)) ; native 76
(assert (let ((a!1 (mod (- (+ (* add_carry_s3_carry 4294967296) add_carry_s3_out) (+ x_3 y_3 add_carry_s2_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 77
(assert (= (mod (- add_carry_s0_out z_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 78
(assert (= (mod (- add_carry_s1_out z_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 79
(assert (= (mod (- add_carry_s2_out z_2) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 80
(assert (= (mod (- add_carry_s3_out z_3) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 81
(assert (= (mod (- add_carry_s3_carry z_4) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 82
(assert (not (= (+ (* x_0 1) (* x_1 4294967296) (* x_2 18446744073709551616) (* x_3 79228162514264337593543950336) (* y_0 1) (* y_1 4294967296) (* y_2 18446744073709551616) (* y_3 79228162514264337593543950336)) (+ (* z_0 1) (* z_1 4294967296) (* z_2 18446744073709551616) (* z_3 79228162514264337593543950336) (* z_4 340282366920938463463374607431768211456))))) ; native 83
; algebraic part
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s0_carry) (PConst 4294967296)) (PConst add_carry_s0_out)) (PAdd (PAdd (PConst x_0) (PConst y_0)) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 62
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s1_carry) (PConst 4294967296)) (PConst add_carry_s1_out)) (PAdd (PAdd (PConst x_1) (PConst y_1)) (PConst add_carry_s0_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 67
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s2_carry) (PConst 4294967296)) (PConst add_carry_s2_out)) (PAdd (PAdd (PConst x_2) (PConst y_2)) (PConst add_carry_s1_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 72
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s3_carry) (PConst 4294967296)) (PConst add_carry_s3_out)) (PAdd (PAdd (PConst x_3) (PConst y_3)) (PConst add_carry_s2_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 77
(assert (eqmodP1 (PConst add_carry_s0_out) (PConst z_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 78
(assert (eqmodP1 (PConst add_carry_s1_out) (PConst z_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 79
(assert (eqmodP1 (PConst add_carry_s2_out) (PConst z_2) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 80
(assert (eqmodP1 (PConst add_carry_s3_out) (PConst z_3) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 81
(assert (eqmodP1 (PConst add_carry_s3_carry) (PConst z_4) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 82
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 4294967296))) (PMul (PConst x_2) (PConst 18446744073709551616)))) (a!2 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 4294967296))) (PMul (PConst y_2) (PConst 18446744073709551616)))) (a!4 (PAdd (PAdd (PMul (PConst z_0) (PConst 1)) (PMul (PConst z_1) (PConst 4294967296))) (PMul (PConst z_2) (PConst 18446744073709551616))))) (let ((a!3 (PAdd (PAdd a!1 (PMul (PConst x_3) (PConst 79228162514264337593543950336))) (PAdd a!2 (PMul (PConst y_3) (PConst 79228162514264337593543950336))))) (a!5 (PAdd (PAdd a!4 (PMul (PConst z_3) (PConst 79228162514264337593543950336))) (PMul (PConst z_4) (PConst 340282366920938463463374607431768211456))))) (not (eqP a!3 a!5))))) ; poly 83
(check-sat)
(exit)
