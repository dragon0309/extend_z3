; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/naivemul_det_32b_4l_4l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 38/38/38/38 disj 0/0/0/0 neg 1/1/1/1 other 208/0/208/0; selectors 0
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
(declare-fun mul_carry_s4_carry_1 () Int)
(declare-fun mul_carry_s3_carry_1 () Int)
(declare-fun mul_carry_s2_carry_1 () Int)
(declare-fun mul_carry_s1_carry_1 () Int)
(declare-fun mul_carry_s0_carry_1 () Int)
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
(declare-fun mul_carry_s4_carry_0 () Int)
(declare-fun mul_carry_s3_carry_0 () Int)
(declare-fun mul_carry_s2_carry_0 () Int)
(declare-fun mul_carry_s1_carry_0 () Int)
(declare-fun mul_carry_s0_carry_0 () Int)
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
(assert (>= mul_carry_s4_carry_1 0)) ; native 68
(assert (< mul_carry_s4_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 69
(assert (>= mul_carry_s3_carry_1 0)) ; native 70
(assert (< mul_carry_s3_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 71
(assert (>= mul_carry_s2_carry_1 0)) ; native 72
(assert (< mul_carry_s2_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 73
(assert (>= mul_carry_s1_carry_1 0)) ; native 74
(assert (< mul_carry_s1_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 75
(assert (>= mul_carry_s0_carry_1 0)) ; native 76
(assert (< mul_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 77
(assert (>= z_7_0 0)) ; native 78
(assert (< z_7_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 79
(assert (>= mul_carry_s6_carry_0 0)) ; native 80
(assert (< mul_carry_s6_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 81
(assert (>= z_6_0 0)) ; native 82
(assert (< z_6_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 83
(assert (>= mul_carry_s6_out_0 0)) ; native 84
(assert (< mul_carry_s6_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 85
(assert (>= z_5_0 0)) ; native 86
(assert (< z_5_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 87
(assert (>= mul_carry_s5_out_0 0)) ; native 88
(assert (< mul_carry_s5_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 89
(assert (>= z_4_0 0)) ; native 90
(assert (< z_4_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 91
(assert (>= mul_carry_s4_out_0 0)) ; native 92
(assert (< mul_carry_s4_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 93
(assert (>= z_3_0 0)) ; native 94
(assert (< z_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 95
(assert (>= mul_carry_s3_out_0 0)) ; native 96
(assert (< mul_carry_s3_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 97
(assert (>= z_2_0 0)) ; native 98
(assert (< z_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 99
(assert (>= mul_carry_s2_out_0 0)) ; native 100
(assert (< mul_carry_s2_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 101
(assert (>= z_1_0 0)) ; native 102
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 103
(assert (>= mul_carry_s1_out_0 0)) ; native 104
(assert (< mul_carry_s1_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 105
(assert (>= mul_carry_s0_out_0 0)) ; native 106
(assert (< mul_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 107
(assert (>= mul_carry_s5_carry_0 0)) ; native 108
(assert (< mul_carry_s5_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 109
(assert (>= mul_carry_s4_carry_0 0)) ; native 110
(assert (< mul_carry_s4_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 111
(assert (>= mul_carry_s3_carry_0 0)) ; native 112
(assert (< mul_carry_s3_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 113
(assert (>= mul_carry_s2_carry_0 0)) ; native 114
(assert (< mul_carry_s2_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 115
(assert (>= mul_carry_s1_carry_0 0)) ; native 116
(assert (< mul_carry_s1_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 117
(assert (>= mul_carry_s0_carry_0 0)) ; native 118
(assert (< mul_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 119
(assert (< x_0_0 4294967296)) ; native 120
(assert (>= x_0_0 0)) ; native 121
(assert (< x_1_0 4294967296)) ; native 122
(assert (>= x_1_0 0)) ; native 123
(assert (< x_2_0 4294967296)) ; native 124
(assert (>= x_2_0 0)) ; native 125
(assert (< x_3_0 4294967296)) ; native 126
(assert (>= x_3_0 0)) ; native 127
(assert (< y_0_0 4294967296)) ; native 128
(assert (>= y_0_0 0)) ; native 129
(assert (< y_1_0 4294967296)) ; native 130
(assert (>= y_1_0 0)) ; native 131
(assert (< y_2_0 4294967296)) ; native 132
(assert (>= y_2_0 0)) ; native 133
(assert (< y_3_0 4294967296)) ; native 134
(assert (>= y_3_0 0)) ; native 135
(assert (< mul_carry_s0_out_0 4294967296)) ; native 136
(assert (>= mul_carry_s0_out_0 0)) ; native 137
(assert (< mul_carry_s0_carry_0 4294967296)) ; native 138
(assert (>= mul_carry_s0_carry_0 0)) ; native 139
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_0 4294967296) mul_carry_s0_out_0) (+ 0 (* x_0_0 y_0_0) 0 0 0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 140
(assert (< mul_carry_s1_out_0 4294967296)) ; native 141
(assert (>= mul_carry_s1_out_0 0)) ; native 142
(assert (< mul_carry_s1_carry_0 8589934592)) ; native 143
(assert (>= mul_carry_s1_carry_0 0)) ; native 144
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_0 4294967296) mul_carry_s1_out_0) (+ 0 (* x_1_0 y_0_0) (* x_0_0 y_1_0) 0 0 mul_carry_s0_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 145
(assert (< mul_carry_s2_out_0 4294967296)) ; native 146
(assert (>= mul_carry_s2_out_0 0)) ; native 147
(assert (< mul_carry_s2_carry_0 17179869184)) ; native 148
(assert (>= mul_carry_s2_carry_0 0)) ; native 149
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_0 4294967296) mul_carry_s2_out_0) (+ 0 (* x_2_0 y_0_0) (* x_1_0 y_1_0) (* x_0_0 y_2_0) 0 mul_carry_s1_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 150
(assert (< mul_carry_s3_out_0 4294967296)) ; native 151
(assert (>= mul_carry_s3_out_0 0)) ; native 152
(assert (< mul_carry_s3_carry_0 17179869184)) ; native 153
(assert (>= mul_carry_s3_carry_0 0)) ; native 154
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry_0 4294967296) mul_carry_s3_out_0) (+ 0 (* x_3_0 y_0_0) (* x_2_0 y_1_0) (* x_1_0 y_2_0) (* x_0_0 y_3_0) mul_carry_s2_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 155
(assert (< mul_carry_s4_out_0 4294967296)) ; native 156
(assert (>= mul_carry_s4_out_0 0)) ; native 157
(assert (< mul_carry_s4_carry_0 17179869184)) ; native 158
(assert (>= mul_carry_s4_carry_0 0)) ; native 159
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry_0 4294967296) mul_carry_s4_out_0) (+ 0 (* x_3_0 y_1_0) (* x_2_0 y_2_0) (* x_1_0 y_3_0) mul_carry_s3_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 160
(assert (< mul_carry_s5_out_0 4294967296)) ; native 161
(assert (>= mul_carry_s5_out_0 0)) ; native 162
(assert (< mul_carry_s5_carry_0 8589934592)) ; native 163
(assert (>= mul_carry_s5_carry_0 0)) ; native 164
(assert (let ((a!1 (mod (- (+ (* mul_carry_s5_carry_0 4294967296) mul_carry_s5_out_0) (+ 0 (* x_3_0 y_2_0) (* x_2_0 y_3_0) mul_carry_s4_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 165
(assert (< mul_carry_s6_out_0 4294967296)) ; native 166
(assert (>= mul_carry_s6_out_0 0)) ; native 167
(assert (< mul_carry_s6_carry_0 4294967296)) ; native 168
(assert (>= mul_carry_s6_carry_0 0)) ; native 169
(assert (let ((a!1 (mod (- (+ (* mul_carry_s6_carry_0 4294967296) mul_carry_s6_out_0) (+ 0 (* x_3_0 y_3_0) mul_carry_s5_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 170
(assert (= (mod (- mul_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 171
(assert (= (mod (- mul_carry_s1_out_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 172
(assert (= (mod (- mul_carry_s2_out_0 z_2_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 173
(assert (= (mod (- mul_carry_s3_out_0 z_3_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 174
(assert (= (mod (- mul_carry_s4_out_0 z_4_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 175
(assert (= (mod (- mul_carry_s5_out_0 z_5_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 176
(assert (= (mod (- mul_carry_s6_out_0 z_6_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 177
(assert (= (mod (- mul_carry_s6_carry_0 z_7_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 178
(assert (< x_0_1 4294967296)) ; native 179
(assert (>= x_0_1 0)) ; native 180
(assert (< x_1_1 4294967296)) ; native 181
(assert (>= x_1_1 0)) ; native 182
(assert (< x_2_1 4294967296)) ; native 183
(assert (>= x_2_1 0)) ; native 184
(assert (< x_3_1 4294967296)) ; native 185
(assert (>= x_3_1 0)) ; native 186
(assert (< y_0_1 4294967296)) ; native 187
(assert (>= y_0_1 0)) ; native 188
(assert (< y_1_1 4294967296)) ; native 189
(assert (>= y_1_1 0)) ; native 190
(assert (< y_2_1 4294967296)) ; native 191
(assert (>= y_2_1 0)) ; native 192
(assert (< y_3_1 4294967296)) ; native 193
(assert (>= y_3_1 0)) ; native 194
(assert (< mul_carry_s0_out_1 4294967296)) ; native 195
(assert (>= mul_carry_s0_out_1 0)) ; native 196
(assert (< mul_carry_s0_carry_1 4294967296)) ; native 197
(assert (>= mul_carry_s0_carry_1 0)) ; native 198
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_1 4294967296) mul_carry_s0_out_1) (+ 0 (* x_0_1 y_0_1) 0 0 0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 199
(assert (< mul_carry_s1_out_1 4294967296)) ; native 200
(assert (>= mul_carry_s1_out_1 0)) ; native 201
(assert (< mul_carry_s1_carry_1 8589934592)) ; native 202
(assert (>= mul_carry_s1_carry_1 0)) ; native 203
(assert (let ((a!1 (mod (- (+ (* mul_carry_s1_carry_1 4294967296) mul_carry_s1_out_1) (+ 0 (* x_1_1 y_0_1) (* x_0_1 y_1_1) 0 0 mul_carry_s0_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 204
(assert (< mul_carry_s2_out_1 4294967296)) ; native 205
(assert (>= mul_carry_s2_out_1 0)) ; native 206
(assert (< mul_carry_s2_carry_1 17179869184)) ; native 207
(assert (>= mul_carry_s2_carry_1 0)) ; native 208
(assert (let ((a!1 (mod (- (+ (* mul_carry_s2_carry_1 4294967296) mul_carry_s2_out_1) (+ 0 (* x_2_1 y_0_1) (* x_1_1 y_1_1) (* x_0_1 y_2_1) 0 mul_carry_s1_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 209
(assert (< mul_carry_s3_out_1 4294967296)) ; native 210
(assert (>= mul_carry_s3_out_1 0)) ; native 211
(assert (< mul_carry_s3_carry_1 17179869184)) ; native 212
(assert (>= mul_carry_s3_carry_1 0)) ; native 213
(assert (let ((a!1 (mod (- (+ (* mul_carry_s3_carry_1 4294967296) mul_carry_s3_out_1) (+ 0 (* x_3_1 y_0_1) (* x_2_1 y_1_1) (* x_1_1 y_2_1) (* x_0_1 y_3_1) mul_carry_s2_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 214
(assert (< mul_carry_s4_out_1 4294967296)) ; native 215
(assert (>= mul_carry_s4_out_1 0)) ; native 216
(assert (< mul_carry_s4_carry_1 17179869184)) ; native 217
(assert (>= mul_carry_s4_carry_1 0)) ; native 218
(assert (let ((a!1 (mod (- (+ (* mul_carry_s4_carry_1 4294967296) mul_carry_s4_out_1) (+ 0 (* x_3_1 y_1_1) (* x_2_1 y_2_1) (* x_1_1 y_3_1) mul_carry_s3_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 219
(assert (< mul_carry_s5_out_1 4294967296)) ; native 220
(assert (>= mul_carry_s5_out_1 0)) ; native 221
(assert (< mul_carry_s5_carry_1 8589934592)) ; native 222
(assert (>= mul_carry_s5_carry_1 0)) ; native 223
(assert (let ((a!1 (mod (- (+ (* mul_carry_s5_carry_1 4294967296) mul_carry_s5_out_1) (+ 0 (* x_3_1 y_2_1) (* x_2_1 y_3_1) mul_carry_s4_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 224
(assert (< mul_carry_s6_out_1 4294967296)) ; native 225
(assert (>= mul_carry_s6_out_1 0)) ; native 226
(assert (< mul_carry_s6_carry_1 4294967296)) ; native 227
(assert (>= mul_carry_s6_carry_1 0)) ; native 228
(assert (let ((a!1 (mod (- (+ (* mul_carry_s6_carry_1 4294967296) mul_carry_s6_out_1) (+ 0 (* x_3_1 y_3_1) mul_carry_s5_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 229
(assert (= (mod (- mul_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 230
(assert (= (mod (- mul_carry_s1_out_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 231
(assert (= (mod (- mul_carry_s2_out_1 z_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 232
(assert (= (mod (- mul_carry_s3_out_1 z_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 233
(assert (= (mod (- mul_carry_s4_out_1 z_4_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 234
(assert (= (mod (- mul_carry_s5_out_1 z_5_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 235
(assert (= (mod (- mul_carry_s6_out_1 z_6_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 236
(assert (= (mod (- mul_carry_s6_carry_1 z_7_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 237
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 238
(assert (= (mod (- x_1_0 x_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 239
(assert (= (mod (- x_2_0 x_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 240
(assert (= (mod (- x_3_0 x_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 241
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 242
(assert (= (mod (- y_1_0 y_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 243
(assert (= (mod (- y_2_0 y_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 244
(assert (= (mod (- y_3_0 y_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 245
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 246
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_0_0) (PConst y_0_0))) (PConst 0)))) (let ((a!2 (PAdd (PAdd (PAdd a!1 (PConst 0)) (PConst 0)) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_0) (PConst 4294967296)) (PConst mul_carry_s0_out_0)) a!2 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 140
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_1_0) (PConst y_0_0))) (PMul (PConst x_0_0) (PConst y_1_0))))) (let ((a!2 (PAdd (PAdd (PAdd a!1 (PConst 0)) (PConst 0)) (PConst mul_carry_s0_carry_0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_0) (PConst 4294967296)) (PConst mul_carry_s1_out_0)) a!2 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 145
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_2_0) (PConst y_0_0))) (PMul (PConst x_1_0) (PConst y_1_0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst x_0_0) (PConst y_2_0))) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_0) (PConst 4294967296)) (PConst mul_carry_s2_out_0)) (PAdd a!2 (PConst mul_carry_s1_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 150
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_0) (PConst y_0_0))) (PMul (PConst x_2_0) (PConst y_1_0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst x_1_0) (PConst y_2_0))) (PMul (PConst x_0_0) (PConst y_3_0))))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry_0) (PConst 4294967296)) (PConst mul_carry_s3_out_0)) (PAdd a!2 (PConst mul_carry_s2_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 155
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_0) (PConst y_1_0))) (PMul (PConst x_2_0) (PConst y_2_0))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst x_1_0) (PConst y_3_0))) (PConst mul_carry_s3_carry_0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry_0) (PConst 4294967296)) (PConst mul_carry_s4_out_0)) a!2 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 160
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_0) (PConst y_2_0))) (PMul (PConst x_2_0) (PConst y_3_0))))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s5_carry_0) (PConst 4294967296)) (PConst mul_carry_s5_out_0)) (PAdd a!1 (PConst mul_carry_s4_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 165
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_0) (PConst y_3_0))) (PConst mul_carry_s5_carry_0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s6_carry_0) (PConst 4294967296)) (PConst mul_carry_s6_out_0)) a!1 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 170
(assert (eqmodP1 (PConst mul_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 171
(assert (eqmodP1 (PConst mul_carry_s1_out_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 172
(assert (eqmodP1 (PConst mul_carry_s2_out_0) (PConst z_2_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 173
(assert (eqmodP1 (PConst mul_carry_s3_out_0) (PConst z_3_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 174
(assert (eqmodP1 (PConst mul_carry_s4_out_0) (PConst z_4_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 175
(assert (eqmodP1 (PConst mul_carry_s5_out_0) (PConst z_5_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 176
(assert (eqmodP1 (PConst mul_carry_s6_out_0) (PConst z_6_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 177
(assert (eqmodP1 (PConst mul_carry_s6_carry_0) (PConst z_7_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 178
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_0_1) (PConst y_0_1))) (PConst 0)))) (let ((a!2 (PAdd (PAdd (PAdd a!1 (PConst 0)) (PConst 0)) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_1) (PConst 4294967296)) (PConst mul_carry_s0_out_1)) a!2 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 199
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_1_1) (PConst y_0_1))) (PMul (PConst x_0_1) (PConst y_1_1))))) (let ((a!2 (PAdd (PAdd (PAdd a!1 (PConst 0)) (PConst 0)) (PConst mul_carry_s0_carry_1)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s1_carry_1) (PConst 4294967296)) (PConst mul_carry_s1_out_1)) a!2 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 204
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_2_1) (PConst y_0_1))) (PMul (PConst x_1_1) (PConst y_1_1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst x_0_1) (PConst y_2_1))) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s2_carry_1) (PConst 4294967296)) (PConst mul_carry_s2_out_1)) (PAdd a!2 (PConst mul_carry_s1_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 209
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_1) (PConst y_0_1))) (PMul (PConst x_2_1) (PConst y_1_1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst x_1_1) (PConst y_2_1))) (PMul (PConst x_0_1) (PConst y_3_1))))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s3_carry_1) (PConst 4294967296)) (PConst mul_carry_s3_out_1)) (PAdd a!2 (PConst mul_carry_s2_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 214
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_1) (PConst y_1_1))) (PMul (PConst x_2_1) (PConst y_2_1))))) (let ((a!2 (PAdd (PAdd a!1 (PMul (PConst x_1_1) (PConst y_3_1))) (PConst mul_carry_s3_carry_1)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s4_carry_1) (PConst 4294967296)) (PConst mul_carry_s4_out_1)) a!2 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))))) ; poly 219
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_1) (PConst y_2_1))) (PMul (PConst x_2_1) (PConst y_3_1))))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s5_carry_1) (PConst 4294967296)) (PConst mul_carry_s5_out_1)) (PAdd a!1 (PConst mul_carry_s4_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 224
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_3_1) (PConst y_3_1))) (PConst mul_carry_s5_carry_1)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s6_carry_1) (PConst 4294967296)) (PConst mul_carry_s6_out_1)) a!1 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 229
(assert (eqmodP1 (PConst mul_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 230
(assert (eqmodP1 (PConst mul_carry_s1_out_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 231
(assert (eqmodP1 (PConst mul_carry_s2_out_1) (PConst z_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 232
(assert (eqmodP1 (PConst mul_carry_s3_out_1) (PConst z_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 233
(assert (eqmodP1 (PConst mul_carry_s4_out_1) (PConst z_4_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 234
(assert (eqmodP1 (PConst mul_carry_s5_out_1) (PConst z_5_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 235
(assert (eqmodP1 (PConst mul_carry_s6_out_1) (PConst z_6_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 236
(assert (eqmodP1 (PConst mul_carry_s6_carry_1) (PConst z_7_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 237
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 238
(assert (eqmodP1 (PConst x_1_0) (PConst x_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 239
(assert (eqmodP1 (PConst x_2_0) (PConst x_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 240
(assert (eqmodP1 (PConst x_3_0) (PConst x_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 241
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 242
(assert (eqmodP1 (PConst y_1_0) (PConst y_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 243
(assert (eqmodP1 (PConst y_2_0) (PConst y_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 244
(assert (eqmodP1 (PConst y_3_0) (PConst y_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 245
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 246
(check-sat)
(exit)
