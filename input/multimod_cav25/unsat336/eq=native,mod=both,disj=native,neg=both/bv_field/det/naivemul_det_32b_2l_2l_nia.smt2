; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/naivemul_det_32b_2l_2l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 96/0/96/0; selectors 0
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
(declare-fun z_0_1 () Int)
(declare-fun z_0_0 () Int)
(declare-fun y_1_1 () Int)
(declare-fun y_1_0 () Int)
(declare-fun y_0_1 () Int)
(declare-fun y_0_0 () Int)
(declare-fun x_1_1 () Int)
(declare-fun x_1_0 () Int)
(declare-fun x_0_1 () Int)
(declare-fun x_0_0 () Int)
(declare-fun z_3_1 () Int)
(declare-fun mul_carry_s2_carry_1 () Int)
(declare-fun z_2_1 () Int)
(declare-fun mul_carry_s2_out_1 () Int)
(declare-fun z_1_1 () Int)
(declare-fun mul_carry_s1_out_1 () Int)
(declare-fun mul_carry_s0_out_1 () Int)
(declare-fun mul_carry_s1_carry_1 () Int)
(declare-fun mul_carry_s0_carry_1 () Int)
(declare-fun z_3_0 () Int)
(declare-fun mul_carry_s2_carry_0 () Int)
(declare-fun z_2_0 () Int)
(declare-fun mul_carry_s2_out_0 () Int)
(declare-fun z_1_0 () Int)
(declare-fun mul_carry_s1_out_0 () Int)
(declare-fun mul_carry_s0_out_0 () Int)
(declare-fun mul_carry_s1_carry_0 () Int)
(declare-fun mul_carry_s0_carry_0 () Int)
; native part
(assert (>= z_0_1 0)) ; native 0
(assert (< z_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= z_0_0 0)) ; native 2
(assert (< z_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= y_1_1 0)) ; native 4
(assert (< y_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= y_1_0 0)) ; native 6
(assert (< y_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= y_0_1 0)) ; native 8
(assert (< y_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= y_0_0 0)) ; native 10
(assert (< y_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= x_1_1 0)) ; native 12
(assert (< x_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= x_1_0 0)) ; native 14
(assert (< x_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= x_0_1 0)) ; native 16
(assert (< x_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= x_0_0 0)) ; native 18
(assert (< x_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= z_3_1 0)) ; native 20
(assert (< z_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= mul_carry_s2_carry_1 0)) ; native 22
(assert (< mul_carry_s2_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (>= z_2_1 0)) ; native 24
(assert (< z_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 25
(assert (>= mul_carry_s2_out_1 0)) ; native 26
(assert (< mul_carry_s2_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 27
(assert (>= z_1_1 0)) ; native 28
(assert (< z_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 29
(assert (>= mul_carry_s1_out_1 0)) ; native 30
(assert (< mul_carry_s1_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 31
(assert (>= mul_carry_s0_out_1 0)) ; native 32
(assert (< mul_carry_s0_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 33
(assert (>= mul_carry_s1_carry_1 0)) ; native 34
(assert (< mul_carry_s1_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 35
(assert (>= mul_carry_s0_carry_1 0)) ; native 36
(assert (< mul_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= z_3_0 0)) ; native 38
(assert (< z_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= mul_carry_s2_carry_0 0)) ; native 40
(assert (< mul_carry_s2_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (>= z_2_0 0)) ; native 42
(assert (< z_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 43
(assert (>= mul_carry_s2_out_0 0)) ; native 44
(assert (< mul_carry_s2_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 45
(assert (>= z_1_0 0)) ; native 46
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 47
(assert (>= mul_carry_s1_out_0 0)) ; native 48
(assert (< mul_carry_s1_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 49
(assert (>= mul_carry_s0_out_0 0)) ; native 50
(assert (< mul_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 51
(assert (>= mul_carry_s1_carry_0 0)) ; native 52
(assert (< mul_carry_s1_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 53
(assert (>= mul_carry_s0_carry_0 0)) ; native 54
(assert (< mul_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 55
(assert (< x_0_0 4294967296)) ; native 56
(assert (>= x_0_0 0)) ; native 57
(assert (< x_1_0 4294967296)) ; native 58
(assert (>= x_1_0 0)) ; native 59
(assert (< y_0_0 4294967296)) ; native 60
(assert (>= y_0_0 0)) ; native 61
(assert (< y_1_0 4294967296)) ; native 62
(assert (>= y_1_0 0)) ; native 63
(assert (< mul_carry_s0_out_0 4294967296)) ; native 64
(assert (>= mul_carry_s0_out_0 0)) ; native 65
(assert (< mul_carry_s0_carry_0 4294967296)) ; native 66
(assert (>= mul_carry_s0_carry_0 0)) ; native 67
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_0 4294967296) mul_carry_s0_out_0) (+ 0 (* x_0_0 y_0_0) 0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 68
(assert (< mul_carry_s1_out_0 4294967296)) ; native 69
(assert (>= mul_carry_s1_out_0 0)) ; native 70
(assert (< mul_carry_s1_carry_0 8589934592)) ; native 71
(assert (>= mul_carry_s1_carry_0 0)) ; native 72
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_0 4294967296) mul_carry_s1_out_0) (+ 0 (* x_1_0 y_0_0) (* x_0_0 y_1_0) mul_carry_s0_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 73
(assert (< mul_carry_s2_out_0 4294967296)) ; native 74
(assert (>= mul_carry_s2_out_0 0)) ; native 75
(assert (< mul_carry_s2_carry_0 4294967296)) ; native 76
(assert (>= mul_carry_s2_carry_0 0)) ; native 77
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_0 4294967296) mul_carry_s2_out_0) (+ 0 (* x_1_0 y_1_0) mul_carry_s1_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 78
(assert (= (mod (- mul_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 79
(assert (= (mod (- mul_carry_s1_out_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 80
(assert (= (mod (- mul_carry_s2_out_0 z_2_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 81
(assert (= (mod (- mul_carry_s2_carry_0 z_3_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 82
(assert (< x_0_1 4294967296)) ; native 83
(assert (>= x_0_1 0)) ; native 84
(assert (< x_1_1 4294967296)) ; native 85
(assert (>= x_1_1 0)) ; native 86
(assert (< y_0_1 4294967296)) ; native 87
(assert (>= y_0_1 0)) ; native 88
(assert (< y_1_1 4294967296)) ; native 89
(assert (>= y_1_1 0)) ; native 90
(assert (< mul_carry_s0_out_1 4294967296)) ; native 91
(assert (>= mul_carry_s0_out_1 0)) ; native 92
(assert (< mul_carry_s0_carry_1 4294967296)) ; native 93
(assert (>= mul_carry_s0_carry_1 0)) ; native 94
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_1 4294967296) mul_carry_s0_out_1) (+ 0 (* x_0_1 y_0_1) 0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 95
(assert (< mul_carry_s1_out_1 4294967296)) ; native 96
(assert (>= mul_carry_s1_out_1 0)) ; native 97
(assert (< mul_carry_s1_carry_1 8589934592)) ; native 98
(assert (>= mul_carry_s1_carry_1 0)) ; native 99
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_1 4294967296) mul_carry_s1_out_1) (+ 0 (* x_1_1 y_0_1) (* x_0_1 y_1_1) mul_carry_s0_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 100
(assert (< mul_carry_s2_out_1 4294967296)) ; native 101
(assert (>= mul_carry_s2_out_1 0)) ; native 102
(assert (< mul_carry_s2_carry_1 4294967296)) ; native 103
(assert (>= mul_carry_s2_carry_1 0)) ; native 104
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_1 4294967296) mul_carry_s2_out_1) (+ 0 (* x_1_1 y_1_1) mul_carry_s1_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 105
(assert (= (mod (- mul_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 106
(assert (= (mod (- mul_carry_s1_out_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 107
(assert (= (mod (- mul_carry_s2_out_1 z_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 108
(assert (= (mod (- mul_carry_s2_carry_1 z_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 109
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 110
(assert (= (mod (- x_1_0 x_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 111
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 112
(assert (= (mod (- y_1_0 y_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 113
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 114
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_0_0) (PConst y_0_0))) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_0) (PConst 4294967296)) (PConst mul_carry_s0_out_0)) (PAdd a!1 (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 68
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_1_0) (PConst y_0_0))) (PMul (PConst x_0_0) (PConst y_1_0))))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_0) (PConst 4294967296)) (PConst mul_carry_s1_out_0)) (PAdd a!1 (PConst mul_carry_s0_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 73
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_1_0) (PConst y_1_0))) (PConst mul_carry_s1_carry_0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_0) (PConst 4294967296)) (PConst mul_carry_s2_out_0)) a!1 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 78
(assert (eqmodP1 (PConst mul_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 79
(assert (eqmodP1 (PConst mul_carry_s1_out_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 80
(assert (eqmodP1 (PConst mul_carry_s2_out_0) (PConst z_2_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 81
(assert (eqmodP1 (PConst mul_carry_s2_carry_0) (PConst z_3_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 82
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_0_1) (PConst y_0_1))) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_1) (PConst 4294967296)) (PConst mul_carry_s0_out_1)) (PAdd a!1 (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 95
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_1_1) (PConst y_0_1))) (PMul (PConst x_0_1) (PConst y_1_1))))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_1) (PConst 4294967296)) (PConst mul_carry_s1_out_1)) (PAdd a!1 (PConst mul_carry_s0_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 100
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_1_1) (PConst y_1_1))) (PConst mul_carry_s1_carry_1)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_1) (PConst 4294967296)) (PConst mul_carry_s2_out_1)) a!1 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 105
(assert (eqmodP1 (PConst mul_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 106
(assert (eqmodP1 (PConst mul_carry_s1_out_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 107
(assert (eqmodP1 (PConst mul_carry_s2_out_1) (PConst z_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 108
(assert (eqmodP1 (PConst mul_carry_s2_carry_1) (PConst z_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 109
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 110
(assert (eqmodP1 (PConst x_1_0) (PConst x_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 111
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 112
(assert (eqmodP1 (PConst y_1_0) (PConst y_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 113
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 114
(check-sat)
(exit)
