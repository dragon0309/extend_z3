; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/mul_det_32b_4l_4l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 52/52/52/52 disj 0/0/0/0 neg 1/1/1/1 other 236/0/236/0; selectors 0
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
(declare-fun y_3_1 () Int)
(declare-fun y_3_0 () Int)
(declare-fun y_2_1 () Int)
(declare-fun y_2_0 () Int)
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
(declare-fun z_7_1 () Int)
(declare-fun mul_carry_s6_carry_1 () Int)
(declare-fun z_6_1 () Int)
(declare-fun mul_carry_s6_out_1 () Int)
(declare-fun z_5_1 () Int)
(declare-fun mul_carry_s5_out_1 () Int)
(declare-fun z_4_1 () Int)
(declare-fun mul_carry_s4_out_1 () Int)
(declare-fun z_3_1 () Int)
(declare-fun mul_carry_s3_out_1 () Int)
(declare-fun z_2_1 () Int)
(declare-fun mul_carry_s2_out_1 () Int)
(declare-fun z_1_1 () Int)
(declare-fun mul_carry_s1_out_1 () Int)
(declare-fun mul_carry_s0_out_1 () Int)
(declare-fun mul_carry_s5_carry_1 () Int)
(declare-fun mul_out6_1 () Int)
(declare-fun mul_carry_s4_carry_1 () Int)
(declare-fun mul_out5_1 () Int)
(declare-fun mul_carry_s3_carry_1 () Int)
(declare-fun mul_out4_1 () Int)
(declare-fun mul_carry_s2_carry_1 () Int)
(declare-fun mul_out3_1 () Int)
(declare-fun mul_carry_s1_carry_1 () Int)
(declare-fun mul_out2_1 () Int)
(declare-fun mul_carry_s0_carry_1 () Int)
(declare-fun mul_out1_1 () Int)
(declare-fun mul_out0_1 () Int)
(declare-fun z_7_0 () Int)
(declare-fun mul_carry_s6_carry_0 () Int)
(declare-fun z_6_0 () Int)
(declare-fun mul_carry_s6_out_0 () Int)
(declare-fun z_5_0 () Int)
(declare-fun mul_carry_s5_out_0 () Int)
(declare-fun z_4_0 () Int)
(declare-fun mul_carry_s4_out_0 () Int)
(declare-fun z_3_0 () Int)
(declare-fun mul_carry_s3_out_0 () Int)
(declare-fun z_2_0 () Int)
(declare-fun mul_carry_s2_out_0 () Int)
(declare-fun z_1_0 () Int)
(declare-fun mul_carry_s1_out_0 () Int)
(declare-fun mul_carry_s0_out_0 () Int)
(declare-fun mul_carry_s5_carry_0 () Int)
(declare-fun mul_out6_0 () Int)
(declare-fun mul_carry_s4_carry_0 () Int)
(declare-fun mul_out5_0 () Int)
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
(assert (>= y_3_1 0)) ; native 4
(assert (< y_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= y_3_0 0)) ; native 6
(assert (< y_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= y_2_1 0)) ; native 8
(assert (< y_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= y_2_0 0)) ; native 10
(assert (< y_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= y_1_1 0)) ; native 12
(assert (< y_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= y_1_0 0)) ; native 14
(assert (< y_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= y_0_1 0)) ; native 16
(assert (< y_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= y_0_0 0)) ; native 18
(assert (< y_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= x_3_1 0)) ; native 20
(assert (< x_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= x_3_0 0)) ; native 22
(assert (< x_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (>= x_2_1 0)) ; native 24
(assert (< x_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 25
(assert (>= x_2_0 0)) ; native 26
(assert (< x_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 27
(assert (>= x_1_1 0)) ; native 28
(assert (< x_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 29
(assert (>= x_1_0 0)) ; native 30
(assert (< x_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 31
(assert (>= x_0_1 0)) ; native 32
(assert (< x_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 33
(assert (>= x_0_0 0)) ; native 34
(assert (< x_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 35
(assert (>= z_7_1 0)) ; native 36
(assert (< z_7_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= mul_carry_s6_carry_1 0)) ; native 38
(assert (< mul_carry_s6_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= z_6_1 0)) ; native 40
(assert (< z_6_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (>= mul_carry_s6_out_1 0)) ; native 42
(assert (< mul_carry_s6_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 43
(assert (>= z_5_1 0)) ; native 44
(assert (< z_5_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 45
(assert (>= mul_carry_s5_out_1 0)) ; native 46
(assert (< mul_carry_s5_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 47
(assert (>= z_4_1 0)) ; native 48
(assert (< z_4_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 49
(assert (>= mul_carry_s4_out_1 0)) ; native 50
(assert (< mul_carry_s4_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 51
(assert (>= z_3_1 0)) ; native 52
(assert (< z_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 53
(assert (>= mul_carry_s3_out_1 0)) ; native 54
(assert (< mul_carry_s3_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 55
(assert (>= z_2_1 0)) ; native 56
(assert (< z_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 57
(assert (>= mul_carry_s2_out_1 0)) ; native 58
(assert (< mul_carry_s2_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 59
(assert (>= z_1_1 0)) ; native 60
(assert (< z_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 61
(assert (>= mul_carry_s1_out_1 0)) ; native 62
(assert (< mul_carry_s1_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 63
(assert (>= mul_carry_s0_out_1 0)) ; native 64
(assert (< mul_carry_s0_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 65
(assert (>= mul_carry_s5_carry_1 0)) ; native 66
(assert (< mul_carry_s5_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 67
(assert (>= mul_out6_1 0)) ; native 68
(assert (< mul_out6_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 69
(assert (>= mul_carry_s4_carry_1 0)) ; native 70
(assert (< mul_carry_s4_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 71
(assert (>= mul_out5_1 0)) ; native 72
(assert (< mul_out5_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 73
(assert (>= mul_carry_s3_carry_1 0)) ; native 74
(assert (< mul_carry_s3_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 75
(assert (>= mul_out4_1 0)) ; native 76
(assert (< mul_out4_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 77
(assert (>= mul_carry_s2_carry_1 0)) ; native 78
(assert (< mul_carry_s2_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 79
(assert (>= mul_out3_1 0)) ; native 80
(assert (< mul_out3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 81
(assert (>= mul_carry_s1_carry_1 0)) ; native 82
(assert (< mul_carry_s1_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 83
(assert (>= mul_out2_1 0)) ; native 84
(assert (< mul_out2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 85
(assert (>= mul_carry_s0_carry_1 0)) ; native 86
(assert (< mul_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 87
(assert (>= mul_out1_1 0)) ; native 88
(assert (< mul_out1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 89
(assert (>= mul_out0_1 0)) ; native 90
(assert (< mul_out0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 91
(assert (>= z_7_0 0)) ; native 92
(assert (< z_7_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 93
(assert (>= mul_carry_s6_carry_0 0)) ; native 94
(assert (< mul_carry_s6_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 95
(assert (>= z_6_0 0)) ; native 96
(assert (< z_6_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 97
(assert (>= mul_carry_s6_out_0 0)) ; native 98
(assert (< mul_carry_s6_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 99
(assert (>= z_5_0 0)) ; native 100
(assert (< z_5_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 101
(assert (>= mul_carry_s5_out_0 0)) ; native 102
(assert (< mul_carry_s5_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 103
(assert (>= z_4_0 0)) ; native 104
(assert (< z_4_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 105
(assert (>= mul_carry_s4_out_0 0)) ; native 106
(assert (< mul_carry_s4_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 107
(assert (>= z_3_0 0)) ; native 108
(assert (< z_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 109
(assert (>= mul_carry_s3_out_0 0)) ; native 110
(assert (< mul_carry_s3_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 111
(assert (>= z_2_0 0)) ; native 112
(assert (< z_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 113
(assert (>= mul_carry_s2_out_0 0)) ; native 114
(assert (< mul_carry_s2_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 115
(assert (>= z_1_0 0)) ; native 116
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 117
(assert (>= mul_carry_s1_out_0 0)) ; native 118
(assert (< mul_carry_s1_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 119
(assert (>= mul_carry_s0_out_0 0)) ; native 120
(assert (< mul_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 121
(assert (>= mul_carry_s5_carry_0 0)) ; native 122
(assert (< mul_carry_s5_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 123
(assert (>= mul_out6_0 0)) ; native 124
(assert (< mul_out6_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 125
(assert (>= mul_carry_s4_carry_0 0)) ; native 126
(assert (< mul_carry_s4_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 127
(assert (>= mul_out5_0 0)) ; native 128
(assert (< mul_out5_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 129
(assert (>= mul_carry_s3_carry_0 0)) ; native 130
(assert (< mul_carry_s3_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 131
(assert (>= mul_out4_0 0)) ; native 132
(assert (< mul_out4_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 133
(assert (>= mul_carry_s2_carry_0 0)) ; native 134
(assert (< mul_carry_s2_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 135
(assert (>= mul_out3_0 0)) ; native 136
(assert (< mul_out3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 137
(assert (>= mul_carry_s1_carry_0 0)) ; native 138
(assert (< mul_carry_s1_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 139
(assert (>= mul_out2_0 0)) ; native 140
(assert (< mul_out2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 141
(assert (>= mul_carry_s0_carry_0 0)) ; native 142
(assert (< mul_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 143
(assert (>= mul_out1_0 0)) ; native 144
(assert (< mul_out1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 145
(assert (>= mul_out0_0 0)) ; native 146
(assert (< mul_out0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 147
(assert (< x_0_0 4294967296)) ; native 148
(assert (>= x_0_0 0)) ; native 149
(assert (< x_1_0 4294967296)) ; native 150
(assert (>= x_1_0 0)) ; native 151
(assert (< x_2_0 4294967296)) ; native 152
(assert (>= x_2_0 0)) ; native 153
(assert (< x_3_0 4294967296)) ; native 154
(assert (>= x_3_0 0)) ; native 155
(assert (< y_0_0 4294967296)) ; native 156
(assert (>= y_0_0 0)) ; native 157
(assert (< y_1_0 4294967296)) ; native 158
(assert (>= y_1_0 0)) ; native 159
(assert (< y_2_0 4294967296)) ; native 160
(assert (>= y_2_0 0)) ; native 161
(assert (< y_3_0 4294967296)) ; native 162
(assert (>= y_3_0 0)) ; native 163
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 0) (* mul_out2_0 0) (* mul_out3_0 0) (* mul_out4_0 0) (* mul_out5_0 0) (* mul_out6_0 0)) (* (+ (* x_0_0 1) (* x_1_0 0) (* x_2_0 0) (* x_3_0 0)) (+ (* y_0_0 1) (* y_1_0 0) (* y_2_0 0) (* y_3_0 0)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 164
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 1) (* mul_out2_0 1) (* mul_out3_0 1) (* mul_out4_0 1) (* mul_out5_0 1) (* mul_out6_0 1)) (* (+ (* x_0_0 1) (* x_1_0 1) (* x_2_0 1) (* x_3_0 1)) (+ (* y_0_0 1) (* y_1_0 1) (* y_2_0 1) (* y_3_0 1)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 165
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 2) (* mul_out2_0 4) (* mul_out3_0 8) (* mul_out4_0 16) (* mul_out5_0 32) (* mul_out6_0 64)) (* (+ (* x_0_0 1) (* x_1_0 2) (* x_2_0 4) (* x_3_0 8)) (+ (* y_0_0 1) (* y_1_0 2) (* y_2_0 4) (* y_3_0 8)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 166
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 3) (* mul_out2_0 9) (* mul_out3_0 27) (* mul_out4_0 81) (* mul_out5_0 243) (* mul_out6_0 729)) (* (+ (* x_0_0 1) (* x_1_0 3) (* x_2_0 9) (* x_3_0 27)) (+ (* y_0_0 1) (* y_1_0 3) (* y_2_0 9) (* y_3_0 27)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 167
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 4) (* mul_out2_0 16) (* mul_out3_0 64) (* mul_out4_0 256) (* mul_out5_0 1024) (* mul_out6_0 4096)) (* (+ (* x_0_0 1) (* x_1_0 4) (* x_2_0 16) (* x_3_0 64)) (+ (* y_0_0 1) (* y_1_0 4) (* y_2_0 16) (* y_3_0 64)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 168
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 5) (* mul_out2_0 25) (* mul_out3_0 125) (* mul_out4_0 625) (* mul_out5_0 3125) (* mul_out6_0 15625)) (* (+ (* x_0_0 1) (* x_1_0 5) (* x_2_0 25) (* x_3_0 125)) (+ (* y_0_0 1) (* y_1_0 5) (* y_2_0 25) (* y_3_0 125)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 169
(assert (let ((a!1 (- (+ (* mul_out0_0 1) (* mul_out1_0 6) (* mul_out2_0 36) (* mul_out3_0 216) (* mul_out4_0 1296) (* mul_out5_0 7776) (* mul_out6_0 46656)) (* (+ (* x_0_0 1) (* x_1_0 6) (* x_2_0 36) (* x_3_0 216)) (+ (* y_0_0 1) (* y_1_0 6) (* y_2_0 36) (* y_3_0 216)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 170
(assert (< mul_carry_s0_out_0 4294967296)) ; native 171
(assert (>= mul_carry_s0_out_0 0)) ; native 172
(assert (< mul_carry_s0_carry_0 4294967296)) ; native 173
(assert (>= mul_carry_s0_carry_0 0)) ; native 174
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_0 4294967296) mul_carry_s0_out_0) (+ mul_out0_0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 175
(assert (< mul_carry_s1_out_0 4294967296)) ; native 176
(assert (>= mul_carry_s1_out_0 0)) ; native 177
(assert (< mul_carry_s1_carry_0 4294967296)) ; native 178
(assert (>= mul_carry_s1_carry_0 0)) ; native 179
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_0 4294967296) mul_carry_s1_out_0) (+ mul_out1_0 mul_carry_s0_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 180
(assert (< mul_carry_s2_out_0 4294967296)) ; native 181
(assert (>= mul_carry_s2_out_0 0)) ; native 182
(assert (< mul_carry_s2_carry_0 4294967296)) ; native 183
(assert (>= mul_carry_s2_carry_0 0)) ; native 184
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_0 4294967296) mul_carry_s2_out_0) (+ mul_out2_0 mul_carry_s1_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 185
(assert (< mul_carry_s3_out_0 4294967296)) ; native 186
(assert (>= mul_carry_s3_out_0 0)) ; native 187
(assert (< mul_carry_s3_carry_0 4294967296)) ; native 188
(assert (>= mul_carry_s3_carry_0 0)) ; native 189
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry_0 4294967296) mul_carry_s3_out_0) (+ mul_out3_0 mul_carry_s2_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 190
(assert (< mul_carry_s4_out_0 4294967296)) ; native 191
(assert (>= mul_carry_s4_out_0 0)) ; native 192
(assert (< mul_carry_s4_carry_0 4294967296)) ; native 193
(assert (>= mul_carry_s4_carry_0 0)) ; native 194
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry_0 4294967296) mul_carry_s4_out_0) (+ mul_out4_0 mul_carry_s3_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 195
(assert (< mul_carry_s5_out_0 4294967296)) ; native 196
(assert (>= mul_carry_s5_out_0 0)) ; native 197
(assert (< mul_carry_s5_carry_0 4294967296)) ; native 198
(assert (>= mul_carry_s5_carry_0 0)) ; native 199
(assert (let ((a!1 (mod (- (+ (* mul_carry_s5_carry_0 4294967296) mul_carry_s5_out_0) (+ mul_out5_0 mul_carry_s4_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 200
(assert (< mul_carry_s6_out_0 4294967296)) ; native 201
(assert (>= mul_carry_s6_out_0 0)) ; native 202
(assert (< mul_carry_s6_carry_0 4294967296)) ; native 203
(assert (>= mul_carry_s6_carry_0 0)) ; native 204
(assert (let ((a!1 (mod (- (+ (* mul_carry_s6_carry_0 4294967296) mul_carry_s6_out_0) (+ mul_out6_0 mul_carry_s5_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 205
(assert (= (mod (- mul_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 206
(assert (= (mod (- mul_carry_s1_out_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 207
(assert (= (mod (- mul_carry_s2_out_0 z_2_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 208
(assert (= (mod (- mul_carry_s3_out_0 z_3_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 209
(assert (= (mod (- mul_carry_s4_out_0 z_4_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 210
(assert (= (mod (- mul_carry_s5_out_0 z_5_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 211
(assert (= (mod (- mul_carry_s6_out_0 z_6_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 212
(assert (= (mod (- mul_carry_s6_carry_0 z_7_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 213
(assert (< x_0_1 4294967296)) ; native 214
(assert (>= x_0_1 0)) ; native 215
(assert (< x_1_1 4294967296)) ; native 216
(assert (>= x_1_1 0)) ; native 217
(assert (< x_2_1 4294967296)) ; native 218
(assert (>= x_2_1 0)) ; native 219
(assert (< x_3_1 4294967296)) ; native 220
(assert (>= x_3_1 0)) ; native 221
(assert (< y_0_1 4294967296)) ; native 222
(assert (>= y_0_1 0)) ; native 223
(assert (< y_1_1 4294967296)) ; native 224
(assert (>= y_1_1 0)) ; native 225
(assert (< y_2_1 4294967296)) ; native 226
(assert (>= y_2_1 0)) ; native 227
(assert (< y_3_1 4294967296)) ; native 228
(assert (>= y_3_1 0)) ; native 229
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 0) (* mul_out2_1 0) (* mul_out3_1 0) (* mul_out4_1 0) (* mul_out5_1 0) (* mul_out6_1 0)) (* (+ (* x_0_1 1) (* x_1_1 0) (* x_2_1 0) (* x_3_1 0)) (+ (* y_0_1 1) (* y_1_1 0) (* y_2_1 0) (* y_3_1 0)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 230
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 1) (* mul_out2_1 1) (* mul_out3_1 1) (* mul_out4_1 1) (* mul_out5_1 1) (* mul_out6_1 1)) (* (+ (* x_0_1 1) (* x_1_1 1) (* x_2_1 1) (* x_3_1 1)) (+ (* y_0_1 1) (* y_1_1 1) (* y_2_1 1) (* y_3_1 1)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 231
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 2) (* mul_out2_1 4) (* mul_out3_1 8) (* mul_out4_1 16) (* mul_out5_1 32) (* mul_out6_1 64)) (* (+ (* x_0_1 1) (* x_1_1 2) (* x_2_1 4) (* x_3_1 8)) (+ (* y_0_1 1) (* y_1_1 2) (* y_2_1 4) (* y_3_1 8)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 232
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 3) (* mul_out2_1 9) (* mul_out3_1 27) (* mul_out4_1 81) (* mul_out5_1 243) (* mul_out6_1 729)) (* (+ (* x_0_1 1) (* x_1_1 3) (* x_2_1 9) (* x_3_1 27)) (+ (* y_0_1 1) (* y_1_1 3) (* y_2_1 9) (* y_3_1 27)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 233
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 4) (* mul_out2_1 16) (* mul_out3_1 64) (* mul_out4_1 256) (* mul_out5_1 1024) (* mul_out6_1 4096)) (* (+ (* x_0_1 1) (* x_1_1 4) (* x_2_1 16) (* x_3_1 64)) (+ (* y_0_1 1) (* y_1_1 4) (* y_2_1 16) (* y_3_1 64)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 234
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 5) (* mul_out2_1 25) (* mul_out3_1 125) (* mul_out4_1 625) (* mul_out5_1 3125) (* mul_out6_1 15625)) (* (+ (* x_0_1 1) (* x_1_1 5) (* x_2_1 25) (* x_3_1 125)) (+ (* y_0_1 1) (* y_1_1 5) (* y_2_1 25) (* y_3_1 125)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 235
(assert (let ((a!1 (- (+ (* mul_out0_1 1) (* mul_out1_1 6) (* mul_out2_1 36) (* mul_out3_1 216) (* mul_out4_1 1296) (* mul_out5_1 7776) (* mul_out6_1 46656)) (* (+ (* x_0_1 1) (* x_1_1 6) (* x_2_1 36) (* x_3_1 216)) (+ (* y_0_1 1) (* y_1_1 6) (* y_2_1 36) (* y_3_1 216)))))) (= (mod a!1 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 236
(assert (< mul_carry_s0_out_1 4294967296)) ; native 237
(assert (>= mul_carry_s0_out_1 0)) ; native 238
(assert (< mul_carry_s0_carry_1 4294967296)) ; native 239
(assert (>= mul_carry_s0_carry_1 0)) ; native 240
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_1 4294967296) mul_carry_s0_out_1) (+ mul_out0_1 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 241
(assert (< mul_carry_s1_out_1 4294967296)) ; native 242
(assert (>= mul_carry_s1_out_1 0)) ; native 243
(assert (< mul_carry_s1_carry_1 4294967296)) ; native 244
(assert (>= mul_carry_s1_carry_1 0)) ; native 245
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_1 4294967296) mul_carry_s1_out_1) (+ mul_out1_1 mul_carry_s0_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 246
(assert (< mul_carry_s2_out_1 4294967296)) ; native 247
(assert (>= mul_carry_s2_out_1 0)) ; native 248
(assert (< mul_carry_s2_carry_1 4294967296)) ; native 249
(assert (>= mul_carry_s2_carry_1 0)) ; native 250
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_1 4294967296) mul_carry_s2_out_1) (+ mul_out2_1 mul_carry_s1_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 251
(assert (< mul_carry_s3_out_1 4294967296)) ; native 252
(assert (>= mul_carry_s3_out_1 0)) ; native 253
(assert (< mul_carry_s3_carry_1 4294967296)) ; native 254
(assert (>= mul_carry_s3_carry_1 0)) ; native 255
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry_1 4294967296) mul_carry_s3_out_1) (+ mul_out3_1 mul_carry_s2_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 256
(assert (< mul_carry_s4_out_1 4294967296)) ; native 257
(assert (>= mul_carry_s4_out_1 0)) ; native 258
(assert (< mul_carry_s4_carry_1 4294967296)) ; native 259
(assert (>= mul_carry_s4_carry_1 0)) ; native 260
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry_1 4294967296) mul_carry_s4_out_1) (+ mul_out4_1 mul_carry_s3_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 261
(assert (< mul_carry_s5_out_1 4294967296)) ; native 262
(assert (>= mul_carry_s5_out_1 0)) ; native 263
(assert (< mul_carry_s5_carry_1 4294967296)) ; native 264
(assert (>= mul_carry_s5_carry_1 0)) ; native 265
(assert (let ((a!1 (mod (- (+ (* mul_carry_s5_carry_1 4294967296) mul_carry_s5_out_1) (+ mul_out5_1 mul_carry_s4_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 266
(assert (< mul_carry_s6_out_1 4294967296)) ; native 267
(assert (>= mul_carry_s6_out_1 0)) ; native 268
(assert (< mul_carry_s6_carry_1 4294967296)) ; native 269
(assert (>= mul_carry_s6_carry_1 0)) ; native 270
(assert (let ((a!1 (mod (- (+ (* mul_carry_s6_carry_1 4294967296) mul_carry_s6_out_1) (+ mul_out6_1 mul_carry_s5_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 271
(assert (= (mod (- mul_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 272
(assert (= (mod (- mul_carry_s1_out_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 273
(assert (= (mod (- mul_carry_s2_out_1 z_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 274
(assert (= (mod (- mul_carry_s3_out_1 z_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 275
(assert (= (mod (- mul_carry_s4_out_1 z_4_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 276
(assert (= (mod (- mul_carry_s5_out_1 z_5_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 277
(assert (= (mod (- mul_carry_s6_out_1 z_6_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 278
(assert (= (mod (- mul_carry_s6_carry_1 z_7_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 279
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 280
(assert (= (mod (- x_1_0 x_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 281
(assert (= (mod (- x_2_0 x_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 282
(assert (= (mod (- x_3_0 x_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 283
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 284
(assert (= (mod (- y_1_0 y_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 285
(assert (= (mod (- y_2_0 y_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 286
(assert (= (mod (- y_3_0 y_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 287
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 288
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 0))) (PMul (PConst mul_out2_0) (PConst 0)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 0))) (PMul (PConst x_2_0) (PConst 0)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 0))) (PMul (PConst y_2_0) (PConst 0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 0))) (PMul (PConst mul_out4_0) (PConst 0)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 0))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 0)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 0))) (PMul (PConst mul_out6_0) (PConst 0))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 164
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 1))) (PMul (PConst mul_out2_0) (PConst 1)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 1))) (PMul (PConst x_2_0) (PConst 1)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 1))) (PMul (PConst y_2_0) (PConst 1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 1))) (PMul (PConst mul_out4_0) (PConst 1)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 1))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 1)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 1))) (PMul (PConst mul_out6_0) (PConst 1))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 165
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 2))) (PMul (PConst mul_out2_0) (PConst 4)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 2))) (PMul (PConst x_2_0) (PConst 4)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 2))) (PMul (PConst y_2_0) (PConst 4))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 8))) (PMul (PConst mul_out4_0) (PConst 16)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 8))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 8)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 32))) (PMul (PConst mul_out6_0) (PConst 64))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 166
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 3))) (PMul (PConst mul_out2_0) (PConst 9)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 3))) (PMul (PConst x_2_0) (PConst 9)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 3))) (PMul (PConst y_2_0) (PConst 9))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 27))) (PMul (PConst mul_out4_0) (PConst 81)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 27))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 27)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 243))) (PMul (PConst mul_out6_0) (PConst 729))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 167
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 4))) (PMul (PConst mul_out2_0) (PConst 16)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 4))) (PMul (PConst x_2_0) (PConst 16)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 4))) (PMul (PConst y_2_0) (PConst 16))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 64))) (PMul (PConst mul_out4_0) (PConst 256)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 64))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 64)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 1024))) (PMul (PConst mul_out6_0) (PConst 4096))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 168
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 5))) (PMul (PConst mul_out2_0) (PConst 25)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 5))) (PMul (PConst x_2_0) (PConst 25)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 5))) (PMul (PConst y_2_0) (PConst 25))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 125))) (PMul (PConst mul_out4_0) (PConst 625)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 125))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 125)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 3125))) (PMul (PConst mul_out6_0) (PConst 15625))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 169
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_0) (PConst 1)) (PMul (PConst mul_out1_0) (PConst 6))) (PMul (PConst mul_out2_0) (PConst 36)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_0) (PConst 1)) (PMul (PConst x_1_0) (PConst 6))) (PMul (PConst x_2_0) (PConst 36)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_0) (PConst 1)) (PMul (PConst y_1_0) (PConst 6))) (PMul (PConst y_2_0) (PConst 36))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_0) (PConst 216))) (PMul (PConst mul_out4_0) (PConst 1296)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_0) (PConst 216))) (PAdd a!5 (PMul (PConst y_3_0) (PConst 216)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_0) (PConst 7776))) (PMul (PConst mul_out6_0) (PConst 46656))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 170
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_0) (PConst 4294967296)) (PConst mul_carry_s0_out_0)) (PAdd (PConst mul_out0_0) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 175
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_0) (PConst 4294967296)) (PConst mul_carry_s1_out_0)) (PAdd (PConst mul_out1_0) (PConst mul_carry_s0_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 180
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_0) (PConst 4294967296)) (PConst mul_carry_s2_out_0)) (PAdd (PConst mul_out2_0) (PConst mul_carry_s1_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 185
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry_0) (PConst 4294967296)) (PConst mul_carry_s3_out_0)) (PAdd (PConst mul_out3_0) (PConst mul_carry_s2_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 190
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry_0) (PConst 4294967296)) (PConst mul_carry_s4_out_0)) (PAdd (PConst mul_out4_0) (PConst mul_carry_s3_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 195
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s5_carry_0) (PConst 4294967296)) (PConst mul_carry_s5_out_0)) (PAdd (PConst mul_out5_0) (PConst mul_carry_s4_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 200
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s6_carry_0) (PConst 4294967296)) (PConst mul_carry_s6_out_0)) (PAdd (PConst mul_out6_0) (PConst mul_carry_s5_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 205
(assert (eqmodP1 (PConst mul_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 206
(assert (eqmodP1 (PConst mul_carry_s1_out_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 207
(assert (eqmodP1 (PConst mul_carry_s2_out_0) (PConst z_2_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 208
(assert (eqmodP1 (PConst mul_carry_s3_out_0) (PConst z_3_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 209
(assert (eqmodP1 (PConst mul_carry_s4_out_0) (PConst z_4_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 210
(assert (eqmodP1 (PConst mul_carry_s5_out_0) (PConst z_5_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 211
(assert (eqmodP1 (PConst mul_carry_s6_out_0) (PConst z_6_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 212
(assert (eqmodP1 (PConst mul_carry_s6_carry_0) (PConst z_7_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 213
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 0))) (PMul (PConst mul_out2_1) (PConst 0)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 0))) (PMul (PConst x_2_1) (PConst 0)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 0))) (PMul (PConst y_2_1) (PConst 0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 0))) (PMul (PConst mul_out4_1) (PConst 0)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 0))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 0)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 0))) (PMul (PConst mul_out6_1) (PConst 0))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 230
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 1))) (PMul (PConst mul_out2_1) (PConst 1)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 1))) (PMul (PConst x_2_1) (PConst 1)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 1))) (PMul (PConst y_2_1) (PConst 1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 1))) (PMul (PConst mul_out4_1) (PConst 1)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 1))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 1)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 1))) (PMul (PConst mul_out6_1) (PConst 1))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 231
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 2))) (PMul (PConst mul_out2_1) (PConst 4)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 2))) (PMul (PConst x_2_1) (PConst 4)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 2))) (PMul (PConst y_2_1) (PConst 4))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 8))) (PMul (PConst mul_out4_1) (PConst 16)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 8))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 8)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 32))) (PMul (PConst mul_out6_1) (PConst 64))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 232
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 3))) (PMul (PConst mul_out2_1) (PConst 9)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 3))) (PMul (PConst x_2_1) (PConst 9)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 3))) (PMul (PConst y_2_1) (PConst 9))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 27))) (PMul (PConst mul_out4_1) (PConst 81)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 27))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 27)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 243))) (PMul (PConst mul_out6_1) (PConst 729))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 233
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 4))) (PMul (PConst mul_out2_1) (PConst 16)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 4))) (PMul (PConst x_2_1) (PConst 16)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 4))) (PMul (PConst y_2_1) (PConst 16))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 64))) (PMul (PConst mul_out4_1) (PConst 256)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 64))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 64)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 1024))) (PMul (PConst mul_out6_1) (PConst 4096))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 234
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 5))) (PMul (PConst mul_out2_1) (PConst 25)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 5))) (PMul (PConst x_2_1) (PConst 25)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 5))) (PMul (PConst y_2_1) (PConst 25))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 125))) (PMul (PConst mul_out4_1) (PConst 625)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 125))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 125)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 3125))) (PMul (PConst mul_out6_1) (PConst 15625))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 235
(assert (let ((a!1 (PAdd (PAdd (PMul (PConst mul_out0_1) (PConst 1)) (PMul (PConst mul_out1_1) (PConst 6))) (PMul (PConst mul_out2_1) (PConst 36)))) (a!4 (PAdd (PAdd (PMul (PConst x_0_1) (PConst 1)) (PMul (PConst x_1_1) (PConst 6))) (PMul (PConst x_2_1) (PConst 36)))) (a!5 (PAdd (PAdd (PMul (PConst y_0_1) (PConst 1)) (PMul (PConst y_1_1) (PConst 6))) (PMul (PConst y_2_1) (PConst 36))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst mul_out3_1) (PConst 216))) (PMul (PConst mul_out4_1) (PConst 1296)))) (a!6 (PMul (PAdd a!4 (PMul (PConst x_3_1) (PConst 216))) (PAdd a!5 (PMul (PConst y_3_1) (PConst 216)))))) (let ((a!3 (PAdd (PAdd a!2 (PMul (PConst mul_out5_1) (PConst 7776))) (PMul (PConst mul_out6_1) (PConst 46656))))) (eqmodP1 a!3 a!6 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))))) ; poly 236
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_1) (PConst 4294967296)) (PConst mul_carry_s0_out_1)) (PAdd (PConst mul_out0_1) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 241
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_1) (PConst 4294967296)) (PConst mul_carry_s1_out_1)) (PAdd (PConst mul_out1_1) (PConst mul_carry_s0_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 246
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_1) (PConst 4294967296)) (PConst mul_carry_s2_out_1)) (PAdd (PConst mul_out2_1) (PConst mul_carry_s1_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 251
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry_1) (PConst 4294967296)) (PConst mul_carry_s3_out_1)) (PAdd (PConst mul_out3_1) (PConst mul_carry_s2_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 256
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry_1) (PConst 4294967296)) (PConst mul_carry_s4_out_1)) (PAdd (PConst mul_out4_1) (PConst mul_carry_s3_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 261
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s5_carry_1) (PConst 4294967296)) (PConst mul_carry_s5_out_1)) (PAdd (PConst mul_out5_1) (PConst mul_carry_s4_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 266
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s6_carry_1) (PConst 4294967296)) (PConst mul_carry_s6_out_1)) (PAdd (PConst mul_out6_1) (PConst mul_carry_s5_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 271
(assert (eqmodP1 (PConst mul_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 272
(assert (eqmodP1 (PConst mul_carry_s1_out_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 273
(assert (eqmodP1 (PConst mul_carry_s2_out_1) (PConst z_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 274
(assert (eqmodP1 (PConst mul_carry_s3_out_1) (PConst z_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 275
(assert (eqmodP1 (PConst mul_carry_s4_out_1) (PConst z_4_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 276
(assert (eqmodP1 (PConst mul_carry_s5_out_1) (PConst z_5_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 277
(assert (eqmodP1 (PConst mul_carry_s6_out_1) (PConst z_6_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 278
(assert (eqmodP1 (PConst mul_carry_s6_carry_1) (PConst z_7_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 279
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 280
(assert (eqmodP1 (PConst x_1_0) (PConst x_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 281
(assert (eqmodP1 (PConst x_2_0) (PConst x_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 282
(assert (eqmodP1 (PConst x_3_0) (PConst x_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 283
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 284
(assert (eqmodP1 (PConst y_1_0) (PConst y_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 285
(assert (eqmodP1 (PConst y_2_0) (PConst y_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 286
(assert (eqmodP1 (PConst y_3_0) (PConst y_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 287
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 288
(check-sat)
(exit)
