; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/add_det_32b_4l_4l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 26/26/26/26 disj 0/0/0/0 neg 1/1/1/1 other 148/0/148/0; selectors 0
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
(declare-fun z_4_1 () Int)
(declare-fun add_carry_s3_carry_1 () Int)
(declare-fun z_3_1 () Int)
(declare-fun add_carry_s3_out_1 () Int)
(declare-fun z_2_1 () Int)
(declare-fun add_carry_s2_out_1 () Int)
(declare-fun z_1_1 () Int)
(declare-fun add_carry_s1_out_1 () Int)
(declare-fun add_carry_s0_out_1 () Int)
(declare-fun add_carry_s2_carry_1 () Int)
(declare-fun add_carry_s1_carry_1 () Int)
(declare-fun add_carry_s0_carry_1 () Int)
(declare-fun z_4_0 () Int)
(declare-fun add_carry_s3_carry_0 () Int)
(declare-fun z_3_0 () Int)
(declare-fun add_carry_s3_out_0 () Int)
(declare-fun z_2_0 () Int)
(declare-fun add_carry_s2_out_0 () Int)
(declare-fun z_1_0 () Int)
(declare-fun add_carry_s1_out_0 () Int)
(declare-fun add_carry_s0_out_0 () Int)
(declare-fun add_carry_s2_carry_0 () Int)
(declare-fun add_carry_s1_carry_0 () Int)
(declare-fun add_carry_s0_carry_0 () Int)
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
(assert (>= z_4_1 0)) ; native 36
(assert (< z_4_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 37
(assert (>= add_carry_s3_carry_1 0)) ; native 38
(assert (< add_carry_s3_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 39
(assert (>= z_3_1 0)) ; native 40
(assert (< z_3_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 41
(assert (>= add_carry_s3_out_1 0)) ; native 42
(assert (< add_carry_s3_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 43
(assert (>= z_2_1 0)) ; native 44
(assert (< z_2_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 45
(assert (>= add_carry_s2_out_1 0)) ; native 46
(assert (< add_carry_s2_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 47
(assert (>= z_1_1 0)) ; native 48
(assert (< z_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 49
(assert (>= add_carry_s1_out_1 0)) ; native 50
(assert (< add_carry_s1_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 51
(assert (>= add_carry_s0_out_1 0)) ; native 52
(assert (< add_carry_s0_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 53
(assert (>= add_carry_s2_carry_1 0)) ; native 54
(assert (< add_carry_s2_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 55
(assert (>= add_carry_s1_carry_1 0)) ; native 56
(assert (< add_carry_s1_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 57
(assert (>= add_carry_s0_carry_1 0)) ; native 58
(assert (< add_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 59
(assert (>= z_4_0 0)) ; native 60
(assert (< z_4_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 61
(assert (>= add_carry_s3_carry_0 0)) ; native 62
(assert (< add_carry_s3_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 63
(assert (>= z_3_0 0)) ; native 64
(assert (< z_3_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 65
(assert (>= add_carry_s3_out_0 0)) ; native 66
(assert (< add_carry_s3_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 67
(assert (>= z_2_0 0)) ; native 68
(assert (< z_2_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 69
(assert (>= add_carry_s2_out_0 0)) ; native 70
(assert (< add_carry_s2_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 71
(assert (>= z_1_0 0)) ; native 72
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 73
(assert (>= add_carry_s1_out_0 0)) ; native 74
(assert (< add_carry_s1_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 75
(assert (>= add_carry_s0_out_0 0)) ; native 76
(assert (< add_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 77
(assert (>= add_carry_s2_carry_0 0)) ; native 78
(assert (< add_carry_s2_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 79
(assert (>= add_carry_s1_carry_0 0)) ; native 80
(assert (< add_carry_s1_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 81
(assert (>= add_carry_s0_carry_0 0)) ; native 82
(assert (< add_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 83
(assert (< x_0_0 4294967296)) ; native 84
(assert (>= x_0_0 0)) ; native 85
(assert (< x_1_0 4294967296)) ; native 86
(assert (>= x_1_0 0)) ; native 87
(assert (< x_2_0 4294967296)) ; native 88
(assert (>= x_2_0 0)) ; native 89
(assert (< x_3_0 4294967296)) ; native 90
(assert (>= x_3_0 0)) ; native 91
(assert (< y_0_0 4294967296)) ; native 92
(assert (>= y_0_0 0)) ; native 93
(assert (< y_1_0 4294967296)) ; native 94
(assert (>= y_1_0 0)) ; native 95
(assert (< y_2_0 4294967296)) ; native 96
(assert (>= y_2_0 0)) ; native 97
(assert (< y_3_0 4294967296)) ; native 98
(assert (>= y_3_0 0)) ; native 99
(assert (< add_carry_s0_out_0 4294967296)) ; native 100
(assert (>= add_carry_s0_out_0 0)) ; native 101
(assert (< add_carry_s0_carry_0 2)) ; native 102
(assert (>= add_carry_s0_carry_0 0)) ; native 103
(assert (let ((a!1 (mod (- (+ (* add_carry_s0_carry_0 4294967296) add_carry_s0_out_0) (+ x_0_0 y_0_0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 104
(assert (< add_carry_s1_out_0 4294967296)) ; native 105
(assert (>= add_carry_s1_out_0 0)) ; native 106
(assert (< add_carry_s1_carry_0 2)) ; native 107
(assert (>= add_carry_s1_carry_0 0)) ; native 108
(assert (let ((a!1 (mod (- (+ (* add_carry_s1_carry_0 4294967296) add_carry_s1_out_0) (+ x_1_0 y_1_0 add_carry_s0_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 109
(assert (< add_carry_s2_out_0 4294967296)) ; native 110
(assert (>= add_carry_s2_out_0 0)) ; native 111
(assert (< add_carry_s2_carry_0 2)) ; native 112
(assert (>= add_carry_s2_carry_0 0)) ; native 113
(assert (let ((a!1 (mod (- (+ (* add_carry_s2_carry_0 4294967296) add_carry_s2_out_0) (+ x_2_0 y_2_0 add_carry_s1_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 114
(assert (< add_carry_s3_out_0 4294967296)) ; native 115
(assert (>= add_carry_s3_out_0 0)) ; native 116
(assert (< add_carry_s3_carry_0 2)) ; native 117
(assert (>= add_carry_s3_carry_0 0)) ; native 118
(assert (let ((a!1 (mod (- (+ (* add_carry_s3_carry_0 4294967296) add_carry_s3_out_0) (+ x_3_0 y_3_0 add_carry_s2_carry_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 119
(assert (= (mod (- add_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 120
(assert (= (mod (- add_carry_s1_out_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 121
(assert (= (mod (- add_carry_s2_out_0 z_2_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 122
(assert (= (mod (- add_carry_s3_out_0 z_3_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 123
(assert (= (mod (- add_carry_s3_carry_0 z_4_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 124
(assert (< x_0_1 4294967296)) ; native 125
(assert (>= x_0_1 0)) ; native 126
(assert (< x_1_1 4294967296)) ; native 127
(assert (>= x_1_1 0)) ; native 128
(assert (< x_2_1 4294967296)) ; native 129
(assert (>= x_2_1 0)) ; native 130
(assert (< x_3_1 4294967296)) ; native 131
(assert (>= x_3_1 0)) ; native 132
(assert (< y_0_1 4294967296)) ; native 133
(assert (>= y_0_1 0)) ; native 134
(assert (< y_1_1 4294967296)) ; native 135
(assert (>= y_1_1 0)) ; native 136
(assert (< y_2_1 4294967296)) ; native 137
(assert (>= y_2_1 0)) ; native 138
(assert (< y_3_1 4294967296)) ; native 139
(assert (>= y_3_1 0)) ; native 140
(assert (< add_carry_s0_out_1 4294967296)) ; native 141
(assert (>= add_carry_s0_out_1 0)) ; native 142
(assert (< add_carry_s0_carry_1 2)) ; native 143
(assert (>= add_carry_s0_carry_1 0)) ; native 144
(assert (let ((a!1 (mod (- (+ (* add_carry_s0_carry_1 4294967296) add_carry_s0_out_1) (+ x_0_1 y_0_1 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 145
(assert (< add_carry_s1_out_1 4294967296)) ; native 146
(assert (>= add_carry_s1_out_1 0)) ; native 147
(assert (< add_carry_s1_carry_1 2)) ; native 148
(assert (>= add_carry_s1_carry_1 0)) ; native 149
(assert (let ((a!1 (mod (- (+ (* add_carry_s1_carry_1 4294967296) add_carry_s1_out_1) (+ x_1_1 y_1_1 add_carry_s0_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 150
(assert (< add_carry_s2_out_1 4294967296)) ; native 151
(assert (>= add_carry_s2_out_1 0)) ; native 152
(assert (< add_carry_s2_carry_1 2)) ; native 153
(assert (>= add_carry_s2_carry_1 0)) ; native 154
(assert (let ((a!1 (mod (- (+ (* add_carry_s2_carry_1 4294967296) add_carry_s2_out_1) (+ x_2_1 y_2_1 add_carry_s1_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 155
(assert (< add_carry_s3_out_1 4294967296)) ; native 156
(assert (>= add_carry_s3_out_1 0)) ; native 157
(assert (< add_carry_s3_carry_1 2)) ; native 158
(assert (>= add_carry_s3_carry_1 0)) ; native 159
(assert (let ((a!1 (mod (- (+ (* add_carry_s3_carry_1 4294967296) add_carry_s3_out_1) (+ x_3_1 y_3_1 add_carry_s2_carry_1)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 160
(assert (= (mod (- add_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 161
(assert (= (mod (- add_carry_s1_out_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 162
(assert (= (mod (- add_carry_s2_out_1 z_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 163
(assert (= (mod (- add_carry_s3_out_1 z_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 164
(assert (= (mod (- add_carry_s3_carry_1 z_4_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 165
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 166
(assert (= (mod (- x_1_0 x_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 167
(assert (= (mod (- x_2_0 x_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 168
(assert (= (mod (- x_3_0 x_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 169
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 170
(assert (= (mod (- y_1_0 y_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 171
(assert (= (mod (- y_2_0 y_2_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 172
(assert (= (mod (- y_3_0 y_3_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 173
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 174
; algebraic part
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s0_carry_0) (PConst 4294967296)) (PConst add_carry_s0_out_0)) (PAdd (PAdd (PConst x_0_0) (PConst y_0_0)) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 104
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s1_carry_0) (PConst 4294967296)) (PConst add_carry_s1_out_0)) (PAdd (PAdd (PConst x_1_0) (PConst y_1_0)) (PConst add_carry_s0_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 109
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s2_carry_0) (PConst 4294967296)) (PConst add_carry_s2_out_0)) (PAdd (PAdd (PConst x_2_0) (PConst y_2_0)) (PConst add_carry_s1_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 114
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s3_carry_0) (PConst 4294967296)) (PConst add_carry_s3_out_0)) (PAdd (PAdd (PConst x_3_0) (PConst y_3_0)) (PConst add_carry_s2_carry_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 119
(assert (eqmodP1 (PConst add_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 120
(assert (eqmodP1 (PConst add_carry_s1_out_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 121
(assert (eqmodP1 (PConst add_carry_s2_out_0) (PConst z_2_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 122
(assert (eqmodP1 (PConst add_carry_s3_out_0) (PConst z_3_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 123
(assert (eqmodP1 (PConst add_carry_s3_carry_0) (PConst z_4_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 124
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s0_carry_1) (PConst 4294967296)) (PConst add_carry_s0_out_1)) (PAdd (PAdd (PConst x_0_1) (PConst y_0_1)) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 145
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s1_carry_1) (PConst 4294967296)) (PConst add_carry_s1_out_1)) (PAdd (PAdd (PConst x_1_1) (PConst y_1_1)) (PConst add_carry_s0_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 150
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s2_carry_1) (PConst 4294967296)) (PConst add_carry_s2_out_1)) (PAdd (PAdd (PConst x_2_1) (PConst y_2_1)) (PConst add_carry_s1_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 155
(assert (eqmodP1 (PAdd (PMul (PConst add_carry_s3_carry_1) (PConst 4294967296)) (PConst add_carry_s3_out_1)) (PAdd (PAdd (PConst x_3_1) (PConst y_3_1)) (PConst add_carry_s2_carry_1)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 160
(assert (eqmodP1 (PConst add_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 161
(assert (eqmodP1 (PConst add_carry_s1_out_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 162
(assert (eqmodP1 (PConst add_carry_s2_out_1) (PConst z_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 163
(assert (eqmodP1 (PConst add_carry_s3_out_1) (PConst z_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 164
(assert (eqmodP1 (PConst add_carry_s3_carry_1) (PConst z_4_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 165
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 166
(assert (eqmodP1 (PConst x_1_0) (PConst x_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 167
(assert (eqmodP1 (PConst x_2_0) (PConst x_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 168
(assert (eqmodP1 (PConst x_3_0) (PConst x_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 169
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 170
(assert (eqmodP1 (PConst y_1_0) (PConst y_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 171
(assert (eqmodP1 (PConst y_2_0) (PConst y_2_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 172
(assert (eqmodP1 (PConst y_3_0) (PConst y_3_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 173
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 174
(check-sat)
(exit)
