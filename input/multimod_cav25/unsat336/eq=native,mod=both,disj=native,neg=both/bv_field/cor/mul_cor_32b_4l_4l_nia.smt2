; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/cor/mul_cor_32b_4l_4l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 22/22/22/22 disj 0/0/0/0 neg 1/1/1/1 other 118/0/118/0; selectors 0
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
(declare-fun z_7 () Int)
(declare-fun mul_carry_s6_carry () Int)
(declare-fun z_6 () Int)
(declare-fun mul_carry_s6_out () Int)
(declare-fun z_5 () Int)
(declare-fun mul_carry_s5_out () Int)
(declare-fun z_4 () Int)
(declare-fun mul_carry_s4_out () Int)
(declare-fun z_3 () Int)
(declare-fun mul_carry_s3_out () Int)
(declare-fun z_2 () Int)
(declare-fun mul_carry_s2_out () Int)
(declare-fun z_1 () Int)
(declare-fun mul_carry_s1_out () Int)
(declare-fun z_0 () Int)
(declare-fun mul_carry_s0_out () Int)
(declare-fun mul_carry_s5_carry () Int)
(declare-fun mul_out6 () Int)
(declare-fun mul_carry_s4_carry () Int)
(declare-fun mul_out5 () Int)
(declare-fun mul_carry_s3_carry () Int)
(declare-fun mul_out4 () Int)
(declare-fun mul_carry_s2_carry () Int)
(declare-fun mul_out3 () Int)
(declare-fun mul_carry_s1_carry () Int)
(declare-fun mul_out2 () Int)
(declare-fun mul_carry_s0_carry () Int)
(declare-fun mul_out1 () Int)
(declare-fun mul_out0 () Int)
(declare-fun y_3 () Int)
(declare-fun y_2 () Int)
(declare-fun y_1 () Int)
(declare-fun y_0 () Int)
(declare-fun x_3 () Int)
(declare-fun x_2 () Int)
(declare-fun x_1 () Int)
(declare-fun x_0 () Int)
; native part
(assert (>= z_7 0)) ; native 0
(assert (< z_7 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= mul_carry_s6_carry 0)) ; native 2
(assert (< mul_carry_s6_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= z_6 0)) ; native 4
(assert (< z_6 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= mul_carry_s6_out 0)) ; native 6
(assert (< mul_carry_s6_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= z_5 0)) ; native 8
(assert (< z_5 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= mul_carry_s5_out 0)) ; native 10
(assert (< mul_carry_s5_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= z_4 0)) ; native 12
(assert (< z_4 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= mul_carry_s4_out 0)) ; native 14
(assert (< mul_carry_s4_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= z_3 0)) ; native 16
(assert (< z_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= mul_carry_s3_out 0)) ; native 18
(assert (< mul_carry_s3_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= z_2 0)) ; native 20
(assert (< z_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= mul_carry_s2_out 0)) ; native 22
(assert (< mul_carry_s2_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (>= z_1 0)) ; native 24
(assert (< z_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 25
(assert (>= mul_carry_s1_out 0)) ; native 26
(assert (< mul_carry_s1_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 27
(assert (>= z_0 0)) ; native 28
(assert (< z_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 29
(assert (>= mul_carry_s0_out 0)) ; native 30
(assert (< mul_carry_s0_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 31
(assert (>= mul_carry_s5_carry 0)) ; native 32
(assert (< mul_carry_s5_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 33
(assert (>= mul_out6 0)) ; native 34
(assert (< mul_out6 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 35
(assert (>= mul_carry_s4_carry 0)) ; native 36
(assert (< mul_carry_s4_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= mul_out5 0)) ; native 38
(assert (< mul_out5 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= mul_carry_s3_carry 0)) ; native 40
(assert (< mul_carry_s3_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (>= mul_out4 0)) ; native 42
(assert (< mul_out4 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 43
(assert (>= mul_carry_s2_carry 0)) ; native 44
(assert (< mul_carry_s2_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 45
(assert (>= mul_out3 0)) ; native 46
(assert (< mul_out3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 47
(assert (>= mul_carry_s1_carry 0)) ; native 48
(assert (< mul_carry_s1_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 49
(assert (>= mul_out2 0)) ; native 50
(assert (< mul_out2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 51
(assert (>= mul_carry_s0_carry 0)) ; native 52
(assert (< mul_carry_s0_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 53
(assert (>= mul_out1 0)) ; native 54
(assert (< mul_out1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 55
(assert (>= mul_out0 0)) ; native 56
(assert (< mul_out0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 57
(assert (>= y_3 0)) ; native 58
(assert (< y_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 59
(assert (>= y_2 0)) ; native 60
(assert (< y_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 61
(assert (>= y_1 0)) ; native 62
(assert (< y_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 63
(assert (>= y_0 0)) ; native 64
(assert (< y_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 65
(assert (>= x_3 0)) ; native 66
(assert (< x_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 67
(assert (>= x_2 0)) ; native 68
(assert (< x_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 69
(assert (>= x_1 0)) ; native 70
(assert (< x_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 71
(assert (>= x_0 0)) ; native 72
(assert (< x_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 73
(assert (< x_0 4294967296)) ; native 74
(assert (>= x_0 0)) ; native 75
(assert (< x_1 4294967296)) ; native 76
(assert (>= x_1 0)) ; native 77
(assert (< x_2 4294967296)) ; native 78
(assert (>= x_2 0)) ; native 79
(assert (< x_3 4294967296)) ; native 80
(assert (>= x_3 0)) ; native 81
(assert (< y_0 4294967296)) ; native 82
(assert (>= y_0 0)) ; native 83
(assert (< y_1 4294967296)) ; native 84
(assert (>= y_1 0)) ; native 85
(assert (< y_2 4294967296)) ; native 86
(assert (>= y_2 0)) ; native 87
(assert (< y_3 4294967296)) ; native 88
(assert (>= y_3 0)) ; native 89
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 0) (* mul_out2 0) (* mul_out3 0) (* mul_out4 0) (* mul_out5 0) (* mul_out6 0)) (* (+ (* x_0 1) (* x_1 0) (* x_2 0) (* x_3 0)) (+ (* y_0 1) (* y_1 0) (* y_2 0) (* y_3 0)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 90
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 1) (* mul_out2 1) (* mul_out3 1) (* mul_out4 1) (* mul_out5 1) (* mul_out6 1)) (* (+ (* x_0 1) (* x_1 1) (* x_2 1) (* x_3 1)) (+ (* y_0 1) (* y_1 1) (* y_2 1) (* y_3 1)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 91
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 2) (* mul_out2 4) (* mul_out3 8) (* mul_out4 16) (* mul_out5 32) (* mul_out6 64)) (* (+ (* x_0 1) (* x_1 2) (* x_2 4) (* x_3 8)) (+ (* y_0 1) (* y_1 2) (* y_2 4) (* y_3 8)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 92
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 3) (* mul_out2 9) (* mul_out3 27) (* mul_out4 81) (* mul_out5 243) (* mul_out6 729)) (* (+ (* x_0 1) (* x_1 3) (* x_2 9) (* x_3 27)) (+ (* y_0 1) (* y_1 3) (* y_2 9) (* y_3 27)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 93
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 4) (* mul_out2 16) (* mul_out3 64) (* mul_out4 256) (* mul_out5 1024) (* mul_out6 4096)) (* (+ (* x_0 1) (* x_1 4) (* x_2 16) (* x_3 64)) (+ (* y_0 1) (* y_1 4) (* y_2 16) (* y_3 64)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 94
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 5) (* mul_out2 25) (* mul_out3 125) (* mul_out4 625) (* mul_out5 3125) (* mul_out6 15625)) (* (+ (* x_0 1) (* x_1 5) (* x_2 25) (* x_3 125)) (+ (* y_0 1) (* y_1 5) (* y_2 25) (* y_3 125)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 95
(assert (let ((a!1 (- (+ (* mul_out0 1) (* mul_out1 6) (* mul_out2 36) (* mul_out3 216) (* mul_out4 1296) (* mul_out5 7776) (* mul_out6 46656)) (* (+ (* x_0 1) (* x_1 6) (* x_2 36) (* x_3 216)) (+ (* y_0 1) (* y_1 6) (* y_2 36) (* y_3 216)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 96
(assert (< mul_carry_s0_out 4294967296)) ; native 97
(assert (>= mul_carry_s0_out 0)) ; native 98
(assert (< mul_carry_s0_carry 4294967296)) ; native 99
(assert (>= mul_carry_s0_carry 0)) ; native 100
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry 4294967296) mul_carry_s0_out) (+ mul_out0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 101
(assert (< mul_carry_s1_out 4294967296)) ; native 102
(assert (>= mul_carry_s1_out 0)) ; native 103
(assert (< mul_carry_s1_carry 4294967296)) ; native 104
(assert (>= mul_carry_s1_carry 0)) ; native 105
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry 4294967296) mul_carry_s1_out) (+ mul_out1 mul_carry_s0_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 106
(assert (< mul_carry_s2_out 4294967296)) ; native 107
(assert (>= mul_carry_s2_out 0)) ; native 108
(assert (< mul_carry_s2_carry 4294967296)) ; native 109
(assert (>= mul_carry_s2_carry 0)) ; native 110
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry 4294967296) mul_carry_s2_out) (+ mul_out2 mul_carry_s1_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 111
(assert (< mul_carry_s3_out 4294967296)) ; native 112
(assert (>= mul_carry_s3_out 0)) ; native 113
(assert (< mul_carry_s3_carry 4294967296)) ; native 114
(assert (>= mul_carry_s3_carry 0)) ; native 115
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry 4294967296) mul_carry_s3_out) (+ mul_out3 mul_carry_s2_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 116
(assert (< mul_carry_s4_out 4294967296)) ; native 117
(assert (>= mul_carry_s4_out 0)) ; native 118
(assert (< mul_carry_s4_carry 4294967296)) ; native 119
(assert (>= mul_carry_s4_carry 0)) ; native 120
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry 4294967296) mul_carry_s4_out) (+ mul_out4 mul_carry_s3_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 121
(assert (< mul_carry_s5_out 4294967296)) ; native 122
(assert (>= mul_carry_s5_out 0)) ; native 123
(assert (< mul_carry_s5_carry 4294967296)) ; native 124
(assert (>= mul_carry_s5_carry 0)) ; native 125
(assert (let ((a!1 (mod (- (+ (* mul_carry_s5_carry 4294967296) mul_carry_s5_out) (+ mul_out5 mul_carry_s4_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 126
(assert (< mul_carry_s6_out 4294967296)) ; native 127
(assert (>= mul_carry_s6_out 0)) ; native 128
(assert (< mul_carry_s6_carry 4294967296)) ; native 129
(assert (>= mul_carry_s6_carry 0)) ; native 130
(assert (let ((a!1 (mod (- (+ (* mul_carry_s6_carry 4294967296) mul_carry_s6_out) (+ mul_out6 mul_carry_s5_carry)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 131
(assert (= (mod (- mul_carry_s0_out z_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 132
(assert (= (mod (- mul_carry_s1_out z_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 133
(assert (= (mod (- mul_carry_s2_out z_2) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 134
(assert (= (mod (- mul_carry_s3_out z_3) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 135
(assert (= (mod (- mul_carry_s4_out z_4) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 136
(assert (= (mod (- mul_carry_s5_out z_5) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 137
(assert (= (mod (- mul_carry_s6_out z_6) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 138
(assert (= (mod (- mul_carry_s6_carry z_7) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 139
(assert (let ((a!1 (= (* (+ (* x_0 1) (* x_1 4294967296) (* x_2 18446744073709551616) (* x_3 79228162514264337593543950336)) (+ (* y_0 1) (* y_1 4294967296) (* y_2 18446744073709551616) (* y_3 79228162514264337593543950336))) (+ (* z_0 1) (* z_1 4294967296) (* z_2 18446744073709551616) (* z_3 79228162514264337593543950336) (* z_4 340282366920938463463374607431768211456) (* z_5 1461501637330902918203684832716283019655932542976) (* z_6 6277101735386680763835789423207666416102355444464034512896) (* z_7 26959946667150639794667015087019630673637144422540572481103610249216))))) (not a!1))) ; native 140
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 0))) (PMul (PConst mul_out2) (PConst 0)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 0))) (PMul (PConst x_2) (PConst 0)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 0))) (PMul (PConst y_2) (PConst 0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 0))) (PMul (PConst mul_out4) (PConst 0)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 0))) (PAdd a!5 (PMul (PConst y_3) (PConst 0)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 0))) (PMul (PConst mul_out6) (PConst 0))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 90
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 1))) (PMul (PConst mul_out2) (PConst 1)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 1))) (PMul (PConst x_2) (PConst 1)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 1))) (PMul (PConst y_2) (PConst 1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 1))) (PMul (PConst mul_out4) (PConst 1)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 1))) (PAdd a!5 (PMul (PConst y_3) (PConst 1)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 1))) (PMul (PConst mul_out6) (PConst 1))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 91
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 2))) (PMul (PConst mul_out2) (PConst 4)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 2))) (PMul (PConst x_2) (PConst 4)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 2))) (PMul (PConst y_2) (PConst 4))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 8))) (PMul (PConst mul_out4) (PConst 16)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 8))) (PAdd a!5 (PMul (PConst y_3) (PConst 8)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 32))) (PMul (PConst mul_out6) (PConst 64))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 92
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 3))) (PMul (PConst mul_out2) (PConst 9)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 3))) (PMul (PConst x_2) (PConst 9)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 3))) (PMul (PConst y_2) (PConst 9))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 27))) (PMul (PConst mul_out4) (PConst 81)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 27))) (PAdd a!5 (PMul (PConst y_3) (PConst 27)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 243))) (PMul (PConst mul_out6) (PConst 729))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 93
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 4))) (PMul (PConst mul_out2) (PConst 16)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 4))) (PMul (PConst x_2) (PConst 16)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 4))) (PMul (PConst y_2) (PConst 16))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 64))) (PMul (PConst mul_out4) (PConst 256)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 64))) (PAdd a!5 (PMul (PConst y_3) (PConst 64)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 1024))) (PMul (PConst mul_out6) (PConst 4096))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 94
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 5))) (PMul (PConst mul_out2) (PConst 25)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 5))) (PMul (PConst x_2) (PConst 25)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 5))) (PMul (PConst y_2) (PConst 25))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 125))) (PMul (PConst mul_out4) (PConst 625)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 125))) (PAdd a!5 (PMul (PConst y_3) (PConst 125)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 3125))) (PMul (PConst mul_out6) (PConst 15625))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 95
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0) (PConst 1)) (PMul (PConst mul_out1) (PConst 6))) (PMul (PConst mul_out2) (PConst 36)))) (a!4 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 6))) (PMul (PConst x_2) (PConst 36)))) (a!5 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 6))) (PMul (PConst y_2) (PConst 36))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3) (PConst 216))) (PMul (PConst mul_out4) (PConst 1296)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3) (PConst 216))) (PAdd a!5 (PMul (PConst y_3) (PConst 216)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5) (PConst 7776))) (PMul (PConst mul_out6) (PConst 46656))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 96
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry) (PConst 4294967296)) (PConst mul_carry_s0_out)) (PAdd (PConst mul_out0) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 101
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry) (PConst 4294967296)) (PConst mul_carry_s1_out)) (PAdd (PConst mul_out1) (PConst mul_carry_s0_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 106
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry) (PConst 4294967296)) (PConst mul_carry_s2_out)) (PAdd (PConst mul_out2) (PConst mul_carry_s1_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 111
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry) (PConst 4294967296)) (PConst mul_carry_s3_out)) (PAdd (PConst mul_out3) (PConst mul_carry_s2_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 116
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry) (PConst 4294967296)) (PConst mul_carry_s4_out)) (PAdd (PConst mul_out4) (PConst mul_carry_s3_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 121
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s5_carry) (PConst 4294967296)) (PConst mul_carry_s5_out)) (PAdd (PConst mul_out5) (PConst mul_carry_s4_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 126
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s6_carry) (PConst 4294967296)) (PConst mul_carry_s6_out)) (PAdd (PConst mul_out6) (PConst mul_carry_s5_carry)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 131
(assert (eqmodP1 (PConst mul_carry_s0_out) (PConst z_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 132
(assert (eqmodP1 (PConst mul_carry_s1_out) (PConst z_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 133
(assert (eqmodP1 (PConst mul_carry_s2_out) (PConst z_2) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 134
(assert (eqmodP1 (PConst mul_carry_s3_out) (PConst z_3) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 135
(assert (eqmodP1 (PConst mul_carry_s4_out) (PConst z_4) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 136
(assert (eqmodP1 (PConst mul_carry_s5_out) (PConst z_5) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 137
(assert (eqmodP1 (PConst mul_carry_s6_out) (PConst z_6) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 138
(assert (eqmodP1 (PConst mul_carry_s6_carry) (PConst z_7) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 139
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst x_0) (PConst 1)) (PMul (PConst x_1) (PConst 4294967296))) (PMul (PConst x_2) (PConst 18446744073709551616)))) (a!2 (PAdd (PAdd (PMul (PConst y_0) (PConst 1)) (PMul (PConst y_1) (PConst 4294967296))) (PMul (PConst y_2) (PConst 18446744073709551616)))) (a!4 (PAdd (PAdd (PMul (PConst z_0) (PConst 1)) (PMul (PConst z_1) (PConst 4294967296))) (PMul (PConst z_2) (PConst 18446744073709551616))))) (let ((a!3 (PMul (PAdd a!1 (PMul (PConst x_3) (PConst 79228162514264337593543950336))) (PAdd a!2 (PMul (PConst y_3) (PConst 79228162514264337593543950336))))) (a!5 (PAdd (PAdd a!4 (PMul (PConst z_3) (PConst 79228162514264337593543950336))) (PMul (PConst z_4) (PConst 340282366920938463463374607431768211456))))) (let ((a!6 (PAdd (PAdd a!5 (PMul (PConst z_5) (PConst 1461501637330902918203684832716283019655932542976))) (PMul (PConst z_6) (PConst 6277101735386680763835789423207666416102355444464034512896))))) (let ((a!7 (eqP a!3 (PAdd a!6 (PMul (PConst z_7) (PConst 26959946667150639794667015087019630673637144422540572481103610249216)))))) (not a!7)))))) ; poly 140
(check-sat)
(exit)
