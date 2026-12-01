; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/add_det_32b_3l_3l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 112/0/112/0; selectors 0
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
(declare-fun y_2_1 () Int)
(declare-fun y_2_0 () Int)
(declare-fun y_1_1 () Int)
(declare-fun y_1_0 () Int)
(declare-fun y_0_1 () Int)
(declare-fun y_0_0 () Int)
(declare-fun x_2_1 () Int)
(declare-fun x_2_0 () Int)
(declare-fun x_1_1 () Int)
(declare-fun x_1_0 () Int)
(declare-fun x_0_1 () Int)
(declare-fun x_0_0 () Int)
(declare-fun z_3_1 () Int)
(declare-fun add_carry_s2_carry_1 () Int)
(declare-fun z_2_1 () Int)
(declare-fun add_carry_s2_out_1 () Int)
(declare-fun z_1_1 () Int)
(declare-fun add_carry_s1_out_1 () Int)
(declare-fun add_carry_s0_out_1 () Int)
(declare-fun add_carry_s1_carry_1 () Int)
(declare-fun add_carry_s0_carry_1 () Int)
(declare-fun z_3_0 () Int)
(declare-fun add_carry_s2_carry_0 () Int)
(declare-fun z_2_0 () Int)
(declare-fun add_carry_s2_out_0 () Int)
(declare-fun z_1_0 () Int)
(declare-fun add_carry_s1_out_0 () Int)
(declare-fun add_carry_s0_out_0 () Int)
(declare-fun add_carry_s1_carry_0 () Int)
(declare-fun add_carry_s0_carry_0 () Int)
; native part
(assert (>= z_0_1 0)) ; native 0
(assert (< z_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= z_0_0 0)) ; native 2
(assert (< z_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= y_2_1 0)) ; native 4
(assert (< y_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= y_2_0 0)) ; native 6
(assert (< y_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= y_1_1 0)) ; native 8
(assert (< y_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= y_1_0 0)) ; native 10
(assert (< y_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= y_0_1 0)) ; native 12
(assert (< y_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= y_0_0 0)) ; native 14
(assert (< y_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= x_2_1 0)) ; native 16
(assert (< x_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= x_2_0 0)) ; native 18
(assert (< x_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= x_1_1 0)) ; native 20
(assert (< x_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= x_1_0 0)) ; native 22
(assert (< x_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (>= x_0_1 0)) ; native 24
(assert (< x_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 25
(assert (>= x_0_0 0)) ; native 26
(assert (< x_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 27
(assert (>= z_3_1 0)) ; native 28
(assert (< z_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 29
(assert (>= add_carry_s2_carry_1 0)) ; native 30
(assert (< add_carry_s2_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 31
(assert (>= z_2_1 0)) ; native 32
(assert (< z_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 33
(assert (>= add_carry_s2_out_1 0)) ; native 34
(assert (< add_carry_s2_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 35
(assert (>= z_1_1 0)) ; native 36
(assert (< z_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= add_carry_s1_out_1 0)) ; native 38
(assert (< add_carry_s1_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= add_carry_s0_out_1 0)) ; native 40
(assert (< add_carry_s0_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (>= add_carry_s1_carry_1 0)) ; native 42
(assert (< add_carry_s1_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 43
(assert (>= add_carry_s0_carry_1 0)) ; native 44
(assert (< add_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 45
(assert (>= z_3_0 0)) ; native 46
(assert (< z_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 47
(assert (>= add_carry_s2_carry_0 0)) ; native 48
(assert (< add_carry_s2_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 49
(assert (>= z_2_0 0)) ; native 50
(assert (< z_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 51
(assert (>= add_carry_s2_out_0 0)) ; native 52
(assert (< add_carry_s2_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 53
(assert (>= z_1_0 0)) ; native 54
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 55
(assert (>= add_carry_s1_out_0 0)) ; native 56
(assert (< add_carry_s1_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 57
(assert (>= add_carry_s0_out_0 0)) ; native 58
(assert (< add_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 59
(assert (>= add_carry_s1_carry_0 0)) ; native 60
(assert (< add_carry_s1_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 61
(assert (>= add_carry_s0_carry_0 0)) ; native 62
(assert (< add_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 63
(assert (< x_0_0 4294967296)) ; native 64
(assert (>= x_0_0 0)) ; native 65
(assert (< x_1_0 4294967296)) ; native 66
(assert (>= x_1_0 0)) ; native 67
(assert (< x_2_0 4294967296)) ; native 68
(assert (>= x_2_0 0)) ; native 69
(assert (< y_0_0 4294967296)) ; native 70
(assert (>= y_0_0 0)) ; native 71
(assert (< y_1_0 4294967296)) ; native 72
(assert (>= y_1_0 0)) ; native 73
(assert (< y_2_0 4294967296)) ; native 74
(assert (>= y_2_0 0)) ; native 75
(assert (< add_carry_s0_out_0 4294967296)) ; native 76
(assert (>= add_carry_s0_out_0 0)) ; native 77
(assert (< add_carry_s0_carry_0 2)) ; native 78
(assert (>= add_carry_s0_carry_0 0)) ; native 79
(assert (let ((a!1 (mod (- (+ (* add_carry_s0_carry_0 4294967296) add_carry_s0_out_0) (+ x_0_0 y_0_0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 80
(assert (< add_carry_s1_out_0 4294967296)) ; native 81
(assert (>= add_carry_s1_out_0 0)) ; native 82
(assert (< add_carry_s1_carry_0 2)) ; native 83
(assert (>= add_carry_s1_carry_0 0)) ; native 84
(assert (let ((a!1 (mod (- (+ (* add_carry_s1_carry_0 4294967296) add_carry_s1_out_0) (+ x_1_0 y_1_0 add_carry_s0_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 85
(assert (< add_carry_s2_out_0 4294967296)) ; native 86
(assert (>= add_carry_s2_out_0 0)) ; native 87
(assert (< add_carry_s2_carry_0 2)) ; native 88
(assert (>= add_carry_s2_carry_0 0)) ; native 89
(assert (let ((a!1 (mod (- (+ (* add_carry_s2_carry_0 4294967296) add_carry_s2_out_0) (+ x_2_0 y_2_0 add_carry_s1_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 90
(assert (= (mod (- add_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 91
(assert (= (mod (- add_carry_s1_out_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 92
(assert (= (mod (- add_carry_s2_out_0 z_2_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 93
(assert (= (mod (- add_carry_s2_carry_0 z_3_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 94
(assert (< x_0_1 4294967296)) ; native 95
(assert (>= x_0_1 0)) ; native 96
(assert (< x_1_1 4294967296)) ; native 97
(assert (>= x_1_1 0)) ; native 98
(assert (< x_2_1 4294967296)) ; native 99
(assert (>= x_2_1 0)) ; native 100
(assert (< y_0_1 4294967296)) ; native 101
(assert (>= y_0_1 0)) ; native 102
(assert (< y_1_1 4294967296)) ; native 103
(assert (>= y_1_1 0)) ; native 104
(assert (< y_2_1 4294967296)) ; native 105
(assert (>= y_2_1 0)) ; native 106
(assert (< add_carry_s0_out_1 4294967296)) ; native 107
(assert (>= add_carry_s0_out_1 0)) ; native 108
(assert (< add_carry_s0_carry_1 2)) ; native 109
(assert (>= add_carry_s0_carry_1 0)) ; native 110
(assert (let ((a!1 (mod (- (+ (* add_carry_s0_carry_1 4294967296) add_carry_s0_out_1) (+ x_0_1 y_0_1 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 111
(assert (< add_carry_s1_out_1 4294967296)) ; native 112
(assert (>= add_carry_s1_out_1 0)) ; native 113
(assert (< add_carry_s1_carry_1 2)) ; native 114
(assert (>= add_carry_s1_carry_1 0)) ; native 115
(assert (let ((a!1 (mod (- (+ (* add_carry_s1_carry_1 4294967296) add_carry_s1_out_1) (+ x_1_1 y_1_1 add_carry_s0_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 116
(assert (< add_carry_s2_out_1 4294967296)) ; native 117
(assert (>= add_carry_s2_out_1 0)) ; native 118
(assert (< add_carry_s2_carry_1 2)) ; native 119
(assert (>= add_carry_s2_carry_1 0)) ; native 120
(assert (let ((a!1 (mod (- (+ (* add_carry_s2_carry_1 4294967296) add_carry_s2_out_1) (+ x_2_1 y_2_1 add_carry_s1_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 121
(assert (= (mod (- add_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 122
(assert (= (mod (- add_carry_s1_out_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 123
(assert (= (mod (- add_carry_s2_out_1 z_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 124
(assert (= (mod (- add_carry_s2_carry_1 z_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 125
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 126
(assert (= (mod (- x_1_0 x_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 127
(assert (= (mod (- x_2_0 x_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 128
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 129
(assert (= (mod (- y_1_0 y_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 130
(assert (= (mod (- y_2_0 y_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 131
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 132
; algebraic part
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s0_carry_0) (PConst 4294967296)) (PConst add_carry_s0_out_0)) (PAdd (PAdd (PConst x_0_0) (PConst y_0_0)) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 80
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s1_carry_0) (PConst 4294967296)) (PConst add_carry_s1_out_0)) (PAdd (PAdd (PConst x_1_0) (PConst y_1_0)) (PConst add_carry_s0_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 85
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s2_carry_0) (PConst 4294967296)) (PConst add_carry_s2_out_0)) (PAdd (PAdd (PConst x_2_0) (PConst y_2_0)) (PConst add_carry_s1_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 90
(assert (eqmodP1 (PConst add_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 91
(assert (eqmodP1 (PConst add_carry_s1_out_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 92
(assert (eqmodP1 (PConst add_carry_s2_out_0) (PConst z_2_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 93
(assert (eqmodP1 (PConst add_carry_s2_carry_0) (PConst z_3_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 94
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s0_carry_1) (PConst 4294967296)) (PConst add_carry_s0_out_1)) (PAdd (PAdd (PConst x_0_1) (PConst y_0_1)) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 111
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s1_carry_1) (PConst 4294967296)) (PConst add_carry_s1_out_1)) (PAdd (PAdd (PConst x_1_1) (PConst y_1_1)) (PConst add_carry_s0_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 116
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s2_carry_1) (PConst 4294967296)) (PConst add_carry_s2_out_1)) (PAdd (PAdd (PConst x_2_1) (PConst y_2_1)) (PConst add_carry_s1_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 121
(assert (eqmodP1 (PConst add_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 122
(assert (eqmodP1 (PConst add_carry_s1_out_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 123
(assert (eqmodP1 (PConst add_carry_s2_out_1) (PConst z_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 124
(assert (eqmodP1 (PConst add_carry_s2_carry_1) (PConst z_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 125
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 126
(assert (eqmodP1 (PConst x_1_0) (PConst x_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 127
(assert (eqmodP1 (PConst x_2_0) (PConst x_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 128
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 129
(assert (eqmodP1 (PConst y_1_0) (PConst y_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 130
(assert (eqmodP1 (PConst y_2_0) (PConst y_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 131
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 132
(check-sat)
(exit)
