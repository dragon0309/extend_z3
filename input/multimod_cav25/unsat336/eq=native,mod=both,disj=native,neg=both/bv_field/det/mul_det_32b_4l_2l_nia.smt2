; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/mul_det_32b_4l_2l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 38/38/38/38 disj 0/0/0/0 neg 1/1/1/1 other 172/0/172/0; selectors 0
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
(declare-fun x_3_1 () Int)
(declare-fun x_3_0 () Int)
(declare-fun x_2_1 () Int)
(declare-fun x_2_0 () Int)
(declare-fun x_1_1 () Int)
(declare-fun x_1_0 () Int)
(declare-fun x_0_1 () Int)
(declare-fun x_0_0 () Int)
(declare-fun z_5_1 () Int)
(declare-fun mul_carry_s4_carry_1 () Int)
(declare-fun z_4_1 () Int)
(declare-fun mul_carry_s4_out_1 () Int)
(declare-fun z_3_1 () Int)
(declare-fun mul_carry_s3_out_1 () Int)
(declare-fun z_2_1 () Int)
(declare-fun mul_carry_s2_out_1 () Int)
(declare-fun z_1_1 () Int)
(declare-fun mul_carry_s1_out_1 () Int)
(declare-fun mul_carry_s0_out_1 () Int)
(declare-fun mul_carry_s3_carry_1 () Int)
(declare-fun mul_out4_1 () Int)
(declare-fun mul_carry_s2_carry_1 () Int)
(declare-fun mul_out3_1 () Int)
(declare-fun mul_carry_s1_carry_1 () Int)
(declare-fun mul_out2_1 () Int)
(declare-fun mul_carry_s0_carry_1 () Int)
(declare-fun mul_out1_1 () Int)
(declare-fun mul_out0_1 () Int)
(declare-fun z_5_0 () Int)
(declare-fun mul_carry_s4_carry_0 () Int)
(declare-fun z_4_0 () Int)
(declare-fun mul_carry_s4_out_0 () Int)
(declare-fun z_3_0 () Int)
(declare-fun mul_carry_s3_out_0 () Int)
(declare-fun z_2_0 () Int)
(declare-fun mul_carry_s2_out_0 () Int)
(declare-fun z_1_0 () Int)
(declare-fun mul_carry_s1_out_0 () Int)
(declare-fun mul_carry_s0_out_0 () Int)
(declare-fun mul_carry_s3_carry_0 () Int)
(declare-fun mul_out4_0 () Int)
(declare-fun mul_carry_s2_carry_0 () Int)
(declare-fun mul_out3_0 () Int)
(declare-fun mul_carry_s1_carry_0 () Int)
(declare-fun mul_out2_0 () Int)
(declare-fun mul_carry_s0_carry_0 () Int)
(declare-fun mul_out1_0 () Int)
(declare-fun mul_out0_0 () Int)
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
(assert (>= x_3_1 0)) ; native 12
(assert (< x_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= x_3_0 0)) ; native 14
(assert (< x_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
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
(assert (>= z_5_1 0)) ; native 28
(assert (< z_5_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 29
(assert (>= mul_carry_s4_carry_1 0)) ; native 30
(assert (< mul_carry_s4_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 31
(assert (>= z_4_1 0)) ; native 32
(assert (< z_4_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 33
(assert (>= mul_carry_s4_out_1 0)) ; native 34
(assert (< mul_carry_s4_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 35
(assert (>= z_3_1 0)) ; native 36
(assert (< z_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= mul_carry_s3_out_1 0)) ; native 38
(assert (< mul_carry_s3_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= z_2_1 0)) ; native 40
(assert (< z_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (>= mul_carry_s2_out_1 0)) ; native 42
(assert (< mul_carry_s2_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 43
(assert (>= z_1_1 0)) ; native 44
(assert (< z_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 45
(assert (>= mul_carry_s1_out_1 0)) ; native 46
(assert (< mul_carry_s1_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 47
(assert (>= mul_carry_s0_out_1 0)) ; native 48
(assert (< mul_carry_s0_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 49
(assert (>= mul_carry_s3_carry_1 0)) ; native 50
(assert (< mul_carry_s3_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 51
(assert (>= mul_out4_1 0)) ; native 52
(assert (< mul_out4_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 53
(assert (>= mul_carry_s2_carry_1 0)) ; native 54
(assert (< mul_carry_s2_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 55
(assert (>= mul_out3_1 0)) ; native 56
(assert (< mul_out3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 57
(assert (>= mul_carry_s1_carry_1 0)) ; native 58
(assert (< mul_carry_s1_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 59
(assert (>= mul_out2_1 0)) ; native 60
(assert (< mul_out2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 61
(assert (>= mul_carry_s0_carry_1 0)) ; native 62
(assert (< mul_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 63
(assert (>= mul_out1_1 0)) ; native 64
(assert (< mul_out1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 65
(assert (>= mul_out0_1 0)) ; native 66
(assert (< mul_out0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 67
(assert (>= z_5_0 0)) ; native 68
(assert (< z_5_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 69
(assert (>= mul_carry_s4_carry_0 0)) ; native 70
(assert (< mul_carry_s4_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 71
(assert (>= z_4_0 0)) ; native 72
(assert (< z_4_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 73
(assert (>= mul_carry_s4_out_0 0)) ; native 74
(assert (< mul_carry_s4_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 75
(assert (>= z_3_0 0)) ; native 76
(assert (< z_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 77
(assert (>= mul_carry_s3_out_0 0)) ; native 78
(assert (< mul_carry_s3_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 79
(assert (>= z_2_0 0)) ; native 80
(assert (< z_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 81
(assert (>= mul_carry_s2_out_0 0)) ; native 82
(assert (< mul_carry_s2_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 83
(assert (>= z_1_0 0)) ; native 84
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 85
(assert (>= mul_carry_s1_out_0 0)) ; native 86
(assert (< mul_carry_s1_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 87
(assert (>= mul_carry_s0_out_0 0)) ; native 88
(assert (< mul_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 89
(assert (>= mul_carry_s3_carry_0 0)) ; native 90
(assert (< mul_carry_s3_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 91
(assert (>= mul_out4_0 0)) ; native 92
(assert (< mul_out4_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 93
(assert (>= mul_carry_s2_carry_0 0)) ; native 94
(assert (< mul_carry_s2_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 95
(assert (>= mul_out3_0 0)) ; native 96
(assert (< mul_out3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 97
(assert (>= mul_carry_s1_carry_0 0)) ; native 98
(assert (< mul_carry_s1_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 99
(assert (>= mul_out2_0 0)) ; native 100
(assert (< mul_out2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 101
(assert (>= mul_carry_s0_carry_0 0)) ; native 102
(assert (< mul_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 103
(assert (>= mul_out1_0 0)) ; native 104
(assert (< mul_out1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 105
(assert (>= mul_out0_0 0)) ; native 106
(assert (< mul_out0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 107
(assert (< x_0_0 4294967296)) ; native 108
(assert (>= x_0_0 0)) ; native 109
(assert (< x_1_0 4294967296)) ; native 110
(assert (>= x_1_0 0)) ; native 111
(assert (< x_2_0 4294967296)) ; native 112
(assert (>= x_2_0 0)) ; native 113
(assert (< x_3_0 4294967296)) ; native 114
(assert (>= x_3_0 0)) ; native 115
(assert (< y_0_0 4294967296)) ; native 116
(assert (>= y_0_0 0)) ; native 117
(assert (< y_1_0 4294967296)) ; native 118
(assert (>= y_1_0 0)) ; native 119
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 0) (* mul_out2_0 0) (* mul_out3_0 0) (* mul_out4_0 0)) (* (+ (* x_0_0 1) (* x_1_0 0) (* x_2_0 0) (* x_3_0 0)) (+ (* y_0_0 1) (* y_1_0 0)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 120
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 1) (* mul_out2_0 1) (* mul_out3_0 1) (* mul_out4_0 1)) (* (+ (* x_0_0 1) (* x_1_0 1) (* x_2_0 1) (* x_3_0 1)) (+ (* y_0_0 1) (* y_1_0 1)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 121
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 2) (* mul_out2_0 4) (* mul_out3_0 8) (* mul_out4_0 16)) (* (+ (* x_0_0 1) (* x_1_0 2) (* x_2_0 4) (* x_3_0 8)) (+ (* y_0_0 1) (* y_1_0 2)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 122
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 3) (* mul_out2_0 9) (* mul_out3_0 27) (* mul_out4_0 81)) (* (+ (* x_0_0 1) (* x_1_0 3) (* x_2_0 9) (* x_3_0 27)) (+ (* y_0_0 1) (* y_1_0 3)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 123
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 4) (* mul_out2_0 16) (* mul_out3_0 64) (* mul_out4_0 256)) (* (+ (* x_0_0 1) (* x_1_0 4) (* x_2_0 16) (* x_3_0 64)) (+ (* y_0_0 1) (* y_1_0 4)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 124
(assert (< mul_carry_s0_out_0 4294967296)) ; native 125
(assert (>= mul_carry_s0_out_0 0)) ; native 126
(assert (< mul_carry_s0_carry_0 4294967296)) ; native 127
(assert (>= mul_carry_s0_carry_0 0)) ; native 128
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_0 4294967296) mul_carry_s0_out_0) (+ mul_out0_0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 129
(assert (< mul_carry_s1_out_0 4294967296)) ; native 130
(assert (>= mul_carry_s1_out_0 0)) ; native 131
(assert (< mul_carry_s1_carry_0 4294967296)) ; native 132
(assert (>= mul_carry_s1_carry_0 0)) ; native 133
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_0 4294967296) mul_carry_s1_out_0) (+ mul_out1_0 mul_carry_s0_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 134
(assert (< mul_carry_s2_out_0 4294967296)) ; native 135
(assert (>= mul_carry_s2_out_0 0)) ; native 136
(assert (< mul_carry_s2_carry_0 4294967296)) ; native 137
(assert (>= mul_carry_s2_carry_0 0)) ; native 138
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_0 4294967296) mul_carry_s2_out_0) (+ mul_out2_0 mul_carry_s1_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 139
(assert (< mul_carry_s3_out_0 4294967296)) ; native 140
(assert (>= mul_carry_s3_out_0 0)) ; native 141
(assert (< mul_carry_s3_carry_0 4294967296)) ; native 142
(assert (>= mul_carry_s3_carry_0 0)) ; native 143
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry_0 4294967296) mul_carry_s3_out_0) (+ mul_out3_0 mul_carry_s2_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 144
(assert (< mul_carry_s4_out_0 4294967296)) ; native 145
(assert (>= mul_carry_s4_out_0 0)) ; native 146
(assert (< mul_carry_s4_carry_0 4294967296)) ; native 147
(assert (>= mul_carry_s4_carry_0 0)) ; native 148
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry_0 4294967296) mul_carry_s4_out_0) (+ mul_out4_0 mul_carry_s3_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 149
(assert (= (mod (- mul_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 150
(assert (= (mod (- mul_carry_s1_out_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 151
(assert (= (mod (- mul_carry_s2_out_0 z_2_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 152
(assert (= (mod (- mul_carry_s3_out_0 z_3_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 153
(assert (= (mod (- mul_carry_s4_out_0 z_4_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 154
(assert (= (mod (- mul_carry_s4_carry_0 z_5_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 155
(assert (< x_0_1 4294967296)) ; native 156
(assert (>= x_0_1 0)) ; native 157
(assert (< x_1_1 4294967296)) ; native 158
(assert (>= x_1_1 0)) ; native 159
(assert (< x_2_1 4294967296)) ; native 160
(assert (>= x_2_1 0)) ; native 161
(assert (< x_3_1 4294967296)) ; native 162
(assert (>= x_3_1 0)) ; native 163
(assert (< y_0_1 4294967296)) ; native 164
(assert (>= y_0_1 0)) ; native 165
(assert (< y_1_1 4294967296)) ; native 166
(assert (>= y_1_1 0)) ; native 167
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 0) (* mul_out2_1 0) (* mul_out3_1 0) (* mul_out4_1 0)) (* (+ (* x_0_1 1) (* x_1_1 0) (* x_2_1 0) (* x_3_1 0)) (+ (* y_0_1 1) (* y_1_1 0)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 168
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 1) (* mul_out2_1 1) (* mul_out3_1 1) (* mul_out4_1 1)) (* (+ (* x_0_1 1) (* x_1_1 1) (* x_2_1 1) (* x_3_1 1)) (+ (* y_0_1 1) (* y_1_1 1)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 169
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 2) (* mul_out2_1 4) (* mul_out3_1 8) (* mul_out4_1 16)) (* (+ (* x_0_1 1) (* x_1_1 2) (* x_2_1 4) (* x_3_1 8)) (+ (* y_0_1 1) (* y_1_1 2)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 170
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 3) (* mul_out2_1 9) (* mul_out3_1 27) (* mul_out4_1 81)) (* (+ (* x_0_1 1) (* x_1_1 3) (* x_2_1 9) (* x_3_1 27)) (+ (* y_0_1 1) (* y_1_1 3)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 171
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 4) (* mul_out2_1 16) (* mul_out3_1 64) (* mul_out4_1 256)) (* (+ (* x_0_1 1) (* x_1_1 4) (* x_2_1 16) (* x_3_1 64)) (+ (* y_0_1 1) (* y_1_1 4)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 172
(assert (< mul_carry_s0_out_1 4294967296)) ; native 173
(assert (>= mul_carry_s0_out_1 0)) ; native 174
(assert (< mul_carry_s0_carry_1 4294967296)) ; native 175
(assert (>= mul_carry_s0_carry_1 0)) ; native 176
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_1 4294967296) mul_carry_s0_out_1) (+ mul_out0_1 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 177
(assert (< mul_carry_s1_out_1 4294967296)) ; native 178
(assert (>= mul_carry_s1_out_1 0)) ; native 179
(assert (< mul_carry_s1_carry_1 4294967296)) ; native 180
(assert (>= mul_carry_s1_carry_1 0)) ; native 181
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_1 4294967296) mul_carry_s1_out_1) (+ mul_out1_1 mul_carry_s0_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 182
(assert (< mul_carry_s2_out_1 4294967296)) ; native 183
(assert (>= mul_carry_s2_out_1 0)) ; native 184
(assert (< mul_carry_s2_carry_1 4294967296)) ; native 185
(assert (>= mul_carry_s2_carry_1 0)) ; native 186
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_1 4294967296) mul_carry_s2_out_1) (+ mul_out2_1 mul_carry_s1_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 187
(assert (< mul_carry_s3_out_1 4294967296)) ; native 188
(assert (>= mul_carry_s3_out_1 0)) ; native 189
(assert (< mul_carry_s3_carry_1 4294967296)) ; native 190
(assert (>= mul_carry_s3_carry_1 0)) ; native 191
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry_1 4294967296) mul_carry_s3_out_1) (+ mul_out3_1 mul_carry_s2_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 192
(assert (< mul_carry_s4_out_1 4294967296)) ; native 193
(assert (>= mul_carry_s4_out_1 0)) ; native 194
(assert (< mul_carry_s4_carry_1 4294967296)) ; native 195
(assert (>= mul_carry_s4_carry_1 0)) ; native 196
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry_1 4294967296) mul_carry_s4_out_1) (+ mul_out4_1 mul_carry_s3_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 197
(assert (= (mod (- mul_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 198
(assert (= (mod (- mul_carry_s1_out_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 199
(assert (= (mod (- mul_carry_s2_out_1 z_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 200
(assert (= (mod (- mul_carry_s3_out_1 z_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 201
(assert (= (mod (- mul_carry_s4_out_1 z_4_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 202
(assert (= (mod (- mul_carry_s4_carry_1 z_5_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 203
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 204
(assert (= (mod (- x_1_0 x_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 205
(assert (= (mod (- x_2_0 x_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 206
(assert (= (mod (- x_3_0 x_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 207
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 208
(assert (= (mod (- y_1_0 y_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 209
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 210
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 0))) (PMul (PConst mul_out2_0) (PConst 0)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 0))) (PMul (PConst x_2_0) (PConst 0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 0))) (PMul (PConst mul_out4_0) (PConst 0)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_0) (PConst 0))) (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 0)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 120
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 1))) (PMul (PConst mul_out2_0) (PConst 1)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 1))) (PMul (PConst x_2_0) (PConst 1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 1))) (PMul (PConst mul_out4_0) (PConst 1)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_0) (PConst 1))) (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 1)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 121
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 2))) (PMul (PConst mul_out2_0) (PConst 4)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 2))) (PMul (PConst x_2_0) (PConst 4))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 8))) (PMul (PConst mul_out4_0) (PConst 16)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_0) (PConst 8))) (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 2)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 122
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 3))) (PMul (PConst mul_out2_0) (PConst 9)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 3))) (PMul (PConst x_2_0) (PConst 9))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 27))) (PMul (PConst mul_out4_0) (PConst 81)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_0) (PConst 27))) (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 3)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 123
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 4))) (PMul (PConst mul_out2_0) (PConst 16)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 4))) (PMul (PConst x_2_0) (PConst 16))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 64))) (PMul (PConst mul_out4_0) (PConst 256)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_0) (PConst 64))) (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 4)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 124
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_0) (PConst 4294967296)) (PConst mul_carry_s0_out_0)) (PAdd (PConst mul_out0_0) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 129
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_0) (PConst 4294967296)) (PConst mul_carry_s1_out_0)) (PAdd (PConst mul_out1_0) (PConst mul_carry_s0_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 134
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_0) (PConst 4294967296)) (PConst mul_carry_s2_out_0)) (PAdd (PConst mul_out2_0) (PConst mul_carry_s1_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 139
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry_0) (PConst 4294967296)) (PConst mul_carry_s3_out_0)) (PAdd (PConst mul_out3_0) (PConst mul_carry_s2_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 144
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry_0) (PConst 4294967296)) (PConst mul_carry_s4_out_0)) (PAdd (PConst mul_out4_0) (PConst mul_carry_s3_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 149
(assert (eqmodP1 (PConst mul_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 150
(assert (eqmodP1 (PConst mul_carry_s1_out_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 151
(assert (eqmodP1 (PConst mul_carry_s2_out_0) (PConst z_2_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 152
(assert (eqmodP1 (PConst mul_carry_s3_out_0) (PConst z_3_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 153
(assert (eqmodP1 (PConst mul_carry_s4_out_0) (PConst z_4_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 154
(assert (eqmodP1 (PConst mul_carry_s4_carry_0) (PConst z_5_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 155
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 0))) (PMul (PConst mul_out2_1) (PConst 0)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 0))) (PMul (PConst x_2_1) (PConst 0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 0))) (PMul (PConst mul_out4_1) (PConst 0)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_1) (PConst 0))) (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 0)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 168
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 1))) (PMul (PConst mul_out2_1) (PConst 1)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 1))) (PMul (PConst x_2_1) (PConst 1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 1))) (PMul (PConst mul_out4_1) (PConst 1)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_1) (PConst 1))) (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 1)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 169
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 2))) (PMul (PConst mul_out2_1) (PConst 4)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 2))) (PMul (PConst x_2_1) (PConst 4))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 8))) (PMul (PConst mul_out4_1) (PConst 16)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_1) (PConst 8))) (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 2)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 170
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 3))) (PMul (PConst mul_out2_1) (PConst 9)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 3))) (PMul (PConst x_2_1) (PConst 9))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 27))) (PMul (PConst mul_out4_1) (PConst 81)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_1) (PConst 27))) (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 3)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 171
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 4))) (PMul (PConst mul_out2_1) (PConst 16)))) (a!3 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 4))) (PMul (PConst x_2_1) (PConst 16))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 64))) (PMul (PConst mul_out4_1) (PConst 256)))) (a!4 (PMul (PAdd a!3 (PMul (PConst x_3_1) (PConst 64))) (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 4)))))) (eqmodP1 a!2 a!4 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 172
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_1) (PConst 4294967296)) (PConst mul_carry_s0_out_1)) (PAdd (PConst mul_out0_1) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 177
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_1) (PConst 4294967296)) (PConst mul_carry_s1_out_1)) (PAdd (PConst mul_out1_1) (PConst mul_carry_s0_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 182
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_1) (PConst 4294967296)) (PConst mul_carry_s2_out_1)) (PAdd (PConst mul_out2_1) (PConst mul_carry_s1_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 187
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry_1) (PConst 4294967296)) (PConst mul_carry_s3_out_1)) (PAdd (PConst mul_out3_1) (PConst mul_carry_s2_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 192
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry_1) (PConst 4294967296)) (PConst mul_carry_s4_out_1)) (PAdd (PConst mul_out4_1) (PConst mul_carry_s3_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 197
(assert (eqmodP1 (PConst mul_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 198
(assert (eqmodP1 (PConst mul_carry_s1_out_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 199
(assert (eqmodP1 (PConst mul_carry_s2_out_1) (PConst z_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 200
(assert (eqmodP1 (PConst mul_carry_s3_out_1) (PConst z_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 201
(assert (eqmodP1 (PConst mul_carry_s4_out_1) (PConst z_4_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 202
(assert (eqmodP1 (PConst mul_carry_s4_carry_1) (PConst z_5_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 203
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 204
(assert (eqmodP1 (PConst x_1_0) (PConst x_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 205
(assert (eqmodP1 (PConst x_2_0) (PConst x_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 206
(assert (eqmodP1 (PConst x_3_0) (PConst x_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 207
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 208
(assert (eqmodP1 (PConst y_1_0) (PConst y_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 209
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 210
(check-sat)
(exit)
