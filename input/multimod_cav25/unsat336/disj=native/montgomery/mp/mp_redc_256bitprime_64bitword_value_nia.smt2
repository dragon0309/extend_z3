; smt2-translate --mode disj=native (eq=both,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/mp/mp_redc_256bitprime_64bitword_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 71/71/71/71 mod 60/60/60/60 disj 0/0/0/0 neg 1/1/1/1 other 148/0/148/0; selectors 0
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
(declare-fun redc_t2_3 () Int)
(declare-fun redc_m3 () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun redc_t2_4 () Int)
(declare-fun nia_q_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun redc_t2_5 () Int)
(declare-fun nia_q_2 () Int)
(declare-fun nia_r_3 () Int)
(declare-fun redc_t2_6 () Int)
(declare-fun nia_q_3 () Int)
(declare-fun nia_r_4 () Int)
(declare-fun redc_t2_7 () Int)
(declare-fun nia_q_4 () Int)
(declare-fun nia_r_5 () Int)
(declare-fun redc_t2_8 () Int)
(declare-fun nia_r_6 () Int)
(declare-fun nia_r_7 () Int)
(declare-fun nia_r_8 () Int)
(declare-fun nia_r_9 () Int)
(declare-fun nia_r_10 () Int)
(declare-fun nia_r_11 () Int)
(declare-fun nia_r_12 () Int)
(declare-fun redc_t1_2 () Int)
(declare-fun redc_m2 () Int)
(declare-fun nia_q_12 () Int)
(declare-fun nia_r_13 () Int)
(declare-fun redc_t1_3 () Int)
(declare-fun nia_q_13 () Int)
(declare-fun nia_r_14 () Int)
(declare-fun redc_t1_4 () Int)
(declare-fun nia_q_14 () Int)
(declare-fun nia_r_15 () Int)
(declare-fun redc_t1_5 () Int)
(declare-fun nia_q_15 () Int)
(declare-fun nia_r_16 () Int)
(declare-fun redc_t1_6 () Int)
(declare-fun nia_q_16 () Int)
(declare-fun nia_r_17 () Int)
(declare-fun redc_t1_7 () Int)
(declare-fun nia_q_17 () Int)
(declare-fun nia_r_18 () Int)
(declare-fun redc_t1_8 () Int)
(declare-fun nia_r_19 () Int)
(declare-fun nia_r_20 () Int)
(declare-fun nia_r_21 () Int)
(declare-fun nia_r_22 () Int)
(declare-fun nia_r_23 () Int)
(declare-fun nia_r_24 () Int)
(declare-fun nia_r_25 () Int)
(declare-fun nia_r_26 () Int)
(declare-fun redc_t0_1 () Int)
(declare-fun redc_m1 () Int)
(declare-fun nia_q_26 () Int)
(declare-fun nia_r_27 () Int)
(declare-fun redc_t0_2 () Int)
(declare-fun nia_q_27 () Int)
(declare-fun nia_r_28 () Int)
(declare-fun redc_t0_3 () Int)
(declare-fun nia_q_28 () Int)
(declare-fun nia_r_29 () Int)
(declare-fun redc_t0_4 () Int)
(declare-fun nia_q_29 () Int)
(declare-fun nia_r_30 () Int)
(declare-fun redc_t0_5 () Int)
(declare-fun nia_q_30 () Int)
(declare-fun nia_r_31 () Int)
(declare-fun redc_t0_6 () Int)
(declare-fun nia_q_31 () Int)
(declare-fun nia_r_32 () Int)
(declare-fun redc_t0_7 () Int)
(declare-fun nia_q_32 () Int)
(declare-fun nia_r_33 () Int)
(declare-fun redc_t0_8 () Int)
(declare-fun nia_r_34 () Int)
(declare-fun nia_r_35 () Int)
(declare-fun nia_r_36 () Int)
(declare-fun nia_r_37 () Int)
(declare-fun nia_r_38 () Int)
(declare-fun nia_r_39 () Int)
(declare-fun nia_r_40 () Int)
(declare-fun nia_r_41 () Int)
(declare-fun nia_r_42 () Int)
(declare-fun in0 () Int)
(declare-fun redc_m0 () Int)
(declare-fun nia_q_42 () Int)
(declare-fun nia_r_43 () Int)
(declare-fun in1 () Int)
(declare-fun nia_q_43 () Int)
(declare-fun nia_r_44 () Int)
(declare-fun in2 () Int)
(declare-fun nia_q_44 () Int)
(declare-fun nia_r_45 () Int)
(declare-fun in3 () Int)
(declare-fun nia_q_45 () Int)
(declare-fun nia_r_46 () Int)
(declare-fun in4 () Int)
(declare-fun nia_q_46 () Int)
(declare-fun nia_r_47 () Int)
(declare-fun in5 () Int)
(declare-fun nia_q_47 () Int)
(declare-fun nia_r_48 () Int)
(declare-fun in6 () Int)
(declare-fun nia_q_48 () Int)
(declare-fun nia_r_49 () Int)
(declare-fun in7 () Int)
(declare-fun nia_q_49 () Int)
(declare-fun nia_r_50 () Int)
(declare-fun nia_r_51 () Int)
(declare-fun nia_r_52 () Int)
(declare-fun nia_r_53 () Int)
(declare-fun nia_r_54 () Int)
(declare-fun nia_r_55 () Int)
(declare-fun nia_r_56 () Int)
(declare-fun nia_r_57 () Int)
(declare-fun nia_r_58 () Int)
(declare-fun nia_r_59 () Int)
(declare-fun redc_t0_0 () Int)
(declare-fun redc_t1_1 () Int)
(declare-fun redc_t2_2 () Int)
(declare-fun redc_t3_3 () Int)
(declare-fun redc_t3_4 () Int)
(declare-fun redc_t3_5 () Int)
(declare-fun redc_t3_6 () Int)
(declare-fun redc_t3_7 () Int)
(declare-fun redc_t3_8 () Int)
(declare-fun redc_s0 () Int)
(declare-fun redc_s1 () Int)
(declare-fun redc_s2 () Int)
(declare-fun redc_s3 () Int)
(declare-fun redc_s4 () Int)
(declare-fun redc_subn_subfull () Int)
(declare-fun redc_subn_intodigits_digit0 () Int)
(declare-fun redc_subn_intodigits_digit1 () Int)
(declare-fun redc_subn_intodigits_digit2 () Int)
(declare-fun redc_subn_intodigits_digit3 () Int)
(declare-fun redc_subn_intodigits_digit4 () Int)
(declare-fun out0 () Int)
(declare-fun out1 () Int)
(declare-fun out2 () Int)
(declare-fun out3 () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 18446744073709551616)) ; native 1
(assert (let ((a!1 (mod (- (+ redc_t2_3 (* redc_m3 13351440302762641523) 0) nia_r_0) 18446744073709551616))) (= a!1 0))) ; native 2
(assert (= (- (+ redc_t2_3 (* redc_m3 13351440302762641523) 0) nia_r_0) (* nia_q_0 18446744073709551616))) ; native 3
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 18446744073709551616)) ; native 5
(assert (let ((a!1 (mod (- (+ redc_t2_4 (* redc_m3 15290510043012690575) nia_q_0) nia_r_1) 18446744073709551616))) (= a!1 0))) ; native 6
(assert (= (- (+ redc_t2_4 (* redc_m3 15290510043012690575) nia_q_0) nia_r_1) (* nia_q_1 18446744073709551616))) ; native 7
(assert (>= nia_r_2 0)) ; native 8
(assert (< nia_r_2 18446744073709551616)) ; native 9
(assert (let ((a!1 (mod (- (+ redc_t2_5 (* redc_m3 8682261973540473872) nia_q_1) nia_r_2) 18446744073709551616))) (= a!1 0))) ; native 10
(assert (= (- (+ redc_t2_5 (* redc_m3 8682261973540473872) nia_q_1) nia_r_2) (* nia_q_2 18446744073709551616))) ; native 11
(assert (>= nia_r_3 0)) ; native 12
(assert (< nia_r_3 18446744073709551616)) ; native 13
(assert (let ((a!1 (mod (- (+ redc_t2_6 (* redc_m3 16692115194744187561) nia_q_2) nia_r_3) 18446744073709551616))) (= a!1 0))) ; native 14
(assert (= (- (+ redc_t2_6 (* redc_m3 16692115194744187561) nia_q_2) nia_r_3) (* nia_q_3 18446744073709551616))) ; native 15
(assert (>= nia_r_4 0)) ; native 16
(assert (< nia_r_4 18446744073709551616)) ; native 17
(assert (= (mod (- (+ redc_t2_7 nia_q_3) nia_r_4) 18446744073709551616) 0)) ; native 18
(assert (= (- (+ redc_t2_7 nia_q_3) nia_r_4) (* nia_q_4 18446744073709551616))) ; native 19
(assert (>= nia_r_5 0)) ; native 20
(assert (< nia_r_5 18446744073709551616)) ; native 21
(assert (= (mod (- (+ redc_t2_8 nia_q_4) nia_r_5) 18446744073709551616) 0)) ; native 22
(assert (>= nia_r_6 0)) ; native 23
(assert (< nia_r_6 18446744073709551616)) ; native 24
(assert (= (mod (- (+ redc_t2_7 nia_q_3) nia_r_6) 18446744073709551616) 0)) ; native 25
(assert (>= nia_r_7 0)) ; native 26
(assert (< nia_r_7 18446744073709551616)) ; native 27
(assert (let ((a!1 (mod (- (+ redc_t2_6 (* redc_m3 16692115194744187561) nia_q_2) nia_r_7) 18446744073709551616))) (= a!1 0))) ; native 28
(assert (>= nia_r_8 0)) ; native 29
(assert (< nia_r_8 18446744073709551616)) ; native 30
(assert (let ((a!1 (mod (- (+ redc_t2_5 (* redc_m3 8682261973540473872) nia_q_1) nia_r_8) 18446744073709551616))) (= a!1 0))) ; native 31
(assert (>= nia_r_9 0)) ; native 32
(assert (< nia_r_9 18446744073709551616)) ; native 33
(assert (let ((a!1 (mod (- (+ redc_t2_4 (* redc_m3 15290510043012690575) nia_q_0) nia_r_9) 18446744073709551616))) (= a!1 0))) ; native 34
(assert (>= nia_r_10 0)) ; native 35
(assert (< nia_r_10 18446744073709551616)) ; native 36
(assert (let ((a!1 (mod (- (+ redc_t2_3 (* redc_m3 13351440302762641523) 0) nia_r_10) 18446744073709551616))) (= a!1 0))) ; native 37
(assert (>= nia_r_11 0)) ; native 38
(assert (< nia_r_11 18446744073709551616)) ; native 39
(assert (= (mod (- (* redc_t2_3 9195910500498039621) nia_r_11) 18446744073709551616) 0)) ; native 40
(assert (>= nia_r_12 0)) ; native 41
(assert (< nia_r_12 18446744073709551616)) ; native 42
(assert (let ((a!1 (mod (- (+ redc_t1_2 (* redc_m2 13351440302762641523) 0) nia_r_12) 18446744073709551616))) (= a!1 0))) ; native 43
(assert (= (- (+ redc_t1_2 (* redc_m2 13351440302762641523) 0) nia_r_12) (* nia_q_12 18446744073709551616))) ; native 44
(assert (>= nia_r_13 0)) ; native 45
(assert (< nia_r_13 18446744073709551616)) ; native 46
(assert (let ((a!1 (mod (- (+ redc_t1_3 (* redc_m2 15290510043012690575) nia_q_12) nia_r_13) 18446744073709551616))) (= a!1 0))) ; native 47
(assert (= (- (+ redc_t1_3 (* redc_m2 15290510043012690575) nia_q_12) nia_r_13) (* nia_q_13 18446744073709551616))) ; native 48
(assert (>= nia_r_14 0)) ; native 49
(assert (< nia_r_14 18446744073709551616)) ; native 50
(assert (let ((a!1 (mod (- (+ redc_t1_4 (* redc_m2 8682261973540473872) nia_q_13) nia_r_14) 18446744073709551616))) (= a!1 0))) ; native 51
(assert (= (- (+ redc_t1_4 (* redc_m2 8682261973540473872) nia_q_13) nia_r_14) (* nia_q_14 18446744073709551616))) ; native 52
(assert (>= nia_r_15 0)) ; native 53
(assert (< nia_r_15 18446744073709551616)) ; native 54
(assert (let ((a!1 (mod (- (+ redc_t1_5 (* redc_m2 16692115194744187561) nia_q_14) nia_r_15) 18446744073709551616))) (= a!1 0))) ; native 55
(assert (= (- (+ redc_t1_5 (* redc_m2 16692115194744187561) nia_q_14) nia_r_15) (* nia_q_15 18446744073709551616))) ; native 56
(assert (>= nia_r_16 0)) ; native 57
(assert (< nia_r_16 18446744073709551616)) ; native 58
(assert (= (mod (- (+ redc_t1_6 nia_q_15) nia_r_16) 18446744073709551616) 0)) ; native 59
(assert (= (- (+ redc_t1_6 nia_q_15) nia_r_16) (* nia_q_16 18446744073709551616))) ; native 60
(assert (>= nia_r_17 0)) ; native 61
(assert (< nia_r_17 18446744073709551616)) ; native 62
(assert (= (mod (- (+ redc_t1_7 nia_q_16) nia_r_17) 18446744073709551616) 0)) ; native 63
(assert (= (- (+ redc_t1_7 nia_q_16) nia_r_17) (* nia_q_17 18446744073709551616))) ; native 64
(assert (>= nia_r_18 0)) ; native 65
(assert (< nia_r_18 18446744073709551616)) ; native 66
(assert (= (mod (- (+ redc_t1_8 nia_q_17) nia_r_18) 18446744073709551616) 0)) ; native 67
(assert (>= nia_r_19 0)) ; native 68
(assert (< nia_r_19 18446744073709551616)) ; native 69
(assert (= (mod (- (+ redc_t1_7 nia_q_16) nia_r_19) 18446744073709551616) 0)) ; native 70
(assert (>= nia_r_20 0)) ; native 71
(assert (< nia_r_20 18446744073709551616)) ; native 72
(assert (= (mod (- (+ redc_t1_6 nia_q_15) nia_r_20) 18446744073709551616) 0)) ; native 73
(assert (>= nia_r_21 0)) ; native 74
(assert (< nia_r_21 18446744073709551616)) ; native 75
(assert (let ((a!1 (mod (- (+ redc_t1_5 (* redc_m2 16692115194744187561) nia_q_14) nia_r_21) 18446744073709551616))) (= a!1 0))) ; native 76
(assert (>= nia_r_22 0)) ; native 77
(assert (< nia_r_22 18446744073709551616)) ; native 78
(assert (let ((a!1 (mod (- (+ redc_t1_4 (* redc_m2 8682261973540473872) nia_q_13) nia_r_22) 18446744073709551616))) (= a!1 0))) ; native 79
(assert (>= nia_r_23 0)) ; native 80
(assert (< nia_r_23 18446744073709551616)) ; native 81
(assert (let ((a!1 (mod (- (+ redc_t1_3 (* redc_m2 15290510043012690575) nia_q_12) nia_r_23) 18446744073709551616))) (= a!1 0))) ; native 82
(assert (>= nia_r_24 0)) ; native 83
(assert (< nia_r_24 18446744073709551616)) ; native 84
(assert (let ((a!1 (mod (- (+ redc_t1_2 (* redc_m2 13351440302762641523) 0) nia_r_24) 18446744073709551616))) (= a!1 0))) ; native 85
(assert (>= nia_r_25 0)) ; native 86
(assert (< nia_r_25 18446744073709551616)) ; native 87
(assert (= (mod (- (* redc_t1_2 9195910500498039621) nia_r_25) 18446744073709551616) 0)) ; native 88
(assert (>= nia_r_26 0)) ; native 89
(assert (< nia_r_26 18446744073709551616)) ; native 90
(assert (let ((a!1 (mod (- (+ redc_t0_1 (* redc_m1 13351440302762641523) 0) nia_r_26) 18446744073709551616))) (= a!1 0))) ; native 91
(assert (= (- (+ redc_t0_1 (* redc_m1 13351440302762641523) 0) nia_r_26) (* nia_q_26 18446744073709551616))) ; native 92
(assert (>= nia_r_27 0)) ; native 93
(assert (< nia_r_27 18446744073709551616)) ; native 94
(assert (let ((a!1 (mod (- (+ redc_t0_2 (* redc_m1 15290510043012690575) nia_q_26) nia_r_27) 18446744073709551616))) (= a!1 0))) ; native 95
(assert (= (- (+ redc_t0_2 (* redc_m1 15290510043012690575) nia_q_26) nia_r_27) (* nia_q_27 18446744073709551616))) ; native 96
(assert (>= nia_r_28 0)) ; native 97
(assert (< nia_r_28 18446744073709551616)) ; native 98
(assert (let ((a!1 (mod (- (+ redc_t0_3 (* redc_m1 8682261973540473872) nia_q_27) nia_r_28) 18446744073709551616))) (= a!1 0))) ; native 99
(assert (= (- (+ redc_t0_3 (* redc_m1 8682261973540473872) nia_q_27) nia_r_28) (* nia_q_28 18446744073709551616))) ; native 100
(assert (>= nia_r_29 0)) ; native 101
(assert (< nia_r_29 18446744073709551616)) ; native 102
(assert (let ((a!1 (mod (- (+ redc_t0_4 (* redc_m1 16692115194744187561) nia_q_28) nia_r_29) 18446744073709551616))) (= a!1 0))) ; native 103
(assert (= (- (+ redc_t0_4 (* redc_m1 16692115194744187561) nia_q_28) nia_r_29) (* nia_q_29 18446744073709551616))) ; native 104
(assert (>= nia_r_30 0)) ; native 105
(assert (< nia_r_30 18446744073709551616)) ; native 106
(assert (= (mod (- (+ redc_t0_5 nia_q_29) nia_r_30) 18446744073709551616) 0)) ; native 107
(assert (= (- (+ redc_t0_5 nia_q_29) nia_r_30) (* nia_q_30 18446744073709551616))) ; native 108
(assert (>= nia_r_31 0)) ; native 109
(assert (< nia_r_31 18446744073709551616)) ; native 110
(assert (= (mod (- (+ redc_t0_6 nia_q_30) nia_r_31) 18446744073709551616) 0)) ; native 111
(assert (= (- (+ redc_t0_6 nia_q_30) nia_r_31) (* nia_q_31 18446744073709551616))) ; native 112
(assert (>= nia_r_32 0)) ; native 113
(assert (< nia_r_32 18446744073709551616)) ; native 114
(assert (= (mod (- (+ redc_t0_7 nia_q_31) nia_r_32) 18446744073709551616) 0)) ; native 115
(assert (= (- (+ redc_t0_7 nia_q_31) nia_r_32) (* nia_q_32 18446744073709551616))) ; native 116
(assert (>= nia_r_33 0)) ; native 117
(assert (< nia_r_33 18446744073709551616)) ; native 118
(assert (= (mod (- (+ redc_t0_8 nia_q_32) nia_r_33) 18446744073709551616) 0)) ; native 119
(assert (>= nia_r_34 0)) ; native 120
(assert (< nia_r_34 18446744073709551616)) ; native 121
(assert (= (mod (- (+ redc_t0_7 nia_q_31) nia_r_34) 18446744073709551616) 0)) ; native 122
(assert (>= nia_r_35 0)) ; native 123
(assert (< nia_r_35 18446744073709551616)) ; native 124
(assert (= (mod (- (+ redc_t0_6 nia_q_30) nia_r_35) 18446744073709551616) 0)) ; native 125
(assert (>= nia_r_36 0)) ; native 126
(assert (< nia_r_36 18446744073709551616)) ; native 127
(assert (= (mod (- (+ redc_t0_5 nia_q_29) nia_r_36) 18446744073709551616) 0)) ; native 128
(assert (>= nia_r_37 0)) ; native 129
(assert (< nia_r_37 18446744073709551616)) ; native 130
(assert (let ((a!1 (mod (- (+ redc_t0_4 (* redc_m1 16692115194744187561) nia_q_28) nia_r_37) 18446744073709551616))) (= a!1 0))) ; native 131
(assert (>= nia_r_38 0)) ; native 132
(assert (< nia_r_38 18446744073709551616)) ; native 133
(assert (let ((a!1 (mod (- (+ redc_t0_3 (* redc_m1 8682261973540473872) nia_q_27) nia_r_38) 18446744073709551616))) (= a!1 0))) ; native 134
(assert (>= nia_r_39 0)) ; native 135
(assert (< nia_r_39 18446744073709551616)) ; native 136
(assert (let ((a!1 (mod (- (+ redc_t0_2 (* redc_m1 15290510043012690575) nia_q_26) nia_r_39) 18446744073709551616))) (= a!1 0))) ; native 137
(assert (>= nia_r_40 0)) ; native 138
(assert (< nia_r_40 18446744073709551616)) ; native 139
(assert (let ((a!1 (mod (- (+ redc_t0_1 (* redc_m1 13351440302762641523) 0) nia_r_40) 18446744073709551616))) (= a!1 0))) ; native 140
(assert (>= nia_r_41 0)) ; native 141
(assert (< nia_r_41 18446744073709551616)) ; native 142
(assert (= (mod (- (* redc_t0_1 9195910500498039621) nia_r_41) 18446744073709551616) 0)) ; native 143
(assert (>= nia_r_42 0)) ; native 144
(assert (< nia_r_42 18446744073709551616)) ; native 145
(assert (let ((a!1 (mod (- (+ in0 (* redc_m0 13351440302762641523) 0) nia_r_42) 18446744073709551616))) (= a!1 0))) ; native 146
(assert (= (- (+ in0 (* redc_m0 13351440302762641523) 0) nia_r_42) (* nia_q_42 18446744073709551616))) ; native 147
(assert (>= nia_r_43 0)) ; native 148
(assert (< nia_r_43 18446744073709551616)) ; native 149
(assert (let ((a!1 (mod (- (+ in1 (* redc_m0 15290510043012690575) nia_q_42) nia_r_43) 18446744073709551616))) (= a!1 0))) ; native 150
(assert (= (- (+ in1 (* redc_m0 15290510043012690575) nia_q_42) nia_r_43) (* nia_q_43 18446744073709551616))) ; native 151
(assert (>= nia_r_44 0)) ; native 152
(assert (< nia_r_44 18446744073709551616)) ; native 153
(assert (let ((a!1 (mod (- (+ in2 (* redc_m0 8682261973540473872) nia_q_43) nia_r_44) 18446744073709551616))) (= a!1 0))) ; native 154
(assert (= (- (+ in2 (* redc_m0 8682261973540473872) nia_q_43) nia_r_44) (* nia_q_44 18446744073709551616))) ; native 155
(assert (>= nia_r_45 0)) ; native 156
(assert (< nia_r_45 18446744073709551616)) ; native 157
(assert (let ((a!1 (mod (- (+ in3 (* redc_m0 16692115194744187561) nia_q_44) nia_r_45) 18446744073709551616))) (= a!1 0))) ; native 158
(assert (= (- (+ in3 (* redc_m0 16692115194744187561) nia_q_44) nia_r_45) (* nia_q_45 18446744073709551616))) ; native 159
(assert (>= nia_r_46 0)) ; native 160
(assert (< nia_r_46 18446744073709551616)) ; native 161
(assert (= (mod (- (+ in4 nia_q_45) nia_r_46) 18446744073709551616) 0)) ; native 162
(assert (= (- (+ in4 nia_q_45) nia_r_46) (* nia_q_46 18446744073709551616))) ; native 163
(assert (>= nia_r_47 0)) ; native 164
(assert (< nia_r_47 18446744073709551616)) ; native 165
(assert (= (mod (- (+ in5 nia_q_46) nia_r_47) 18446744073709551616) 0)) ; native 166
(assert (= (- (+ in5 nia_q_46) nia_r_47) (* nia_q_47 18446744073709551616))) ; native 167
(assert (>= nia_r_48 0)) ; native 168
(assert (< nia_r_48 18446744073709551616)) ; native 169
(assert (= (mod (- (+ in6 nia_q_47) nia_r_48) 18446744073709551616) 0)) ; native 170
(assert (= (- (+ in6 nia_q_47) nia_r_48) (* nia_q_48 18446744073709551616))) ; native 171
(assert (>= nia_r_49 0)) ; native 172
(assert (< nia_r_49 18446744073709551616)) ; native 173
(assert (= (mod (- (+ in7 nia_q_48) nia_r_49) 18446744073709551616) 0)) ; native 174
(assert (= (- (+ in7 nia_q_48) nia_r_49) (* nia_q_49 18446744073709551616))) ; native 175
(assert (>= nia_r_50 0)) ; native 176
(assert (< nia_r_50 18446744073709551616)) ; native 177
(assert (= (mod (- (+ 0 nia_q_49) nia_r_50) 18446744073709551616) 0)) ; native 178
(assert (>= nia_r_51 0)) ; native 179
(assert (< nia_r_51 18446744073709551616)) ; native 180
(assert (= (mod (- (+ in7 nia_q_48) nia_r_51) 18446744073709551616) 0)) ; native 181
(assert (>= nia_r_52 0)) ; native 182
(assert (< nia_r_52 18446744073709551616)) ; native 183
(assert (= (mod (- (+ in6 nia_q_47) nia_r_52) 18446744073709551616) 0)) ; native 184
(assert (>= nia_r_53 0)) ; native 185
(assert (< nia_r_53 18446744073709551616)) ; native 186
(assert (= (mod (- (+ in5 nia_q_46) nia_r_53) 18446744073709551616) 0)) ; native 187
(assert (>= nia_r_54 0)) ; native 188
(assert (< nia_r_54 18446744073709551616)) ; native 189
(assert (= (mod (- (+ in4 nia_q_45) nia_r_54) 18446744073709551616) 0)) ; native 190
(assert (>= nia_r_55 0)) ; native 191
(assert (< nia_r_55 18446744073709551616)) ; native 192
(assert (let ((a!1 (mod (- (+ in3 (* redc_m0 16692115194744187561) nia_q_44) nia_r_55) 18446744073709551616))) (= a!1 0))) ; native 193
(assert (>= nia_r_56 0)) ; native 194
(assert (< nia_r_56 18446744073709551616)) ; native 195
(assert (let ((a!1 (mod (- (+ in2 (* redc_m0 8682261973540473872) nia_q_43) nia_r_56) 18446744073709551616))) (= a!1 0))) ; native 196
(assert (>= nia_r_57 0)) ; native 197
(assert (< nia_r_57 18446744073709551616)) ; native 198
(assert (let ((a!1 (mod (- (+ in1 (* redc_m0 15290510043012690575) nia_q_42) nia_r_57) 18446744073709551616))) (= a!1 0))) ; native 199
(assert (>= nia_r_58 0)) ; native 200
(assert (< nia_r_58 18446744073709551616)) ; native 201
(assert (let ((a!1 (mod (- (+ in0 (* redc_m0 13351440302762641523) 0) nia_r_58) 18446744073709551616))) (= a!1 0))) ; native 202
(assert (>= nia_r_59 0)) ; native 203
(assert (< nia_r_59 18446744073709551616)) ; native 204
(assert (= (mod (- (* in0 9195910500498039621) nia_r_59) 18446744073709551616) 0)) ; native 205
(assert (let ((a!1 (* 18446744073709551616 (+ in6 (* 18446744073709551616 (+ in7 0)))))) (let ((a!2 (* 18446744073709551616 (+ in4 (* 18446744073709551616 (+ in5 a!1)))))) (let ((a!3 (* 18446744073709551616 (+ in2 (* 18446744073709551616 (+ in3 a!2)))))) (>= (+ in0 (* 18446744073709551616 (+ in1 a!3))) 0))))) ; native 206
(assert (let ((a!1 (* 18446744073709551616 (+ in6 (* 18446744073709551616 (+ in7 0)))))) (let ((a!2 (* 18446744073709551616 (+ in4 (* 18446744073709551616 (+ in5 a!1)))))) (let ((a!3 (* 18446744073709551616 (+ in2 (* 18446744073709551616 (+ in3 a!2)))))) (< (+ in0 (* 18446744073709551616 (+ in1 a!3))) 12132475713943181063005460615046154684474821533903389709813681932889231199713399347579407329848054318174751340082023192467410455093574730132941466339639296))))) ; native 207
(assert (>= in0 0)) ; native 208
(assert (< in0 18446744073709551616)) ; native 209
(assert (>= in1 0)) ; native 210
(assert (< in1 18446744073709551616)) ; native 211
(assert (>= in2 0)) ; native 212
(assert (< in2 18446744073709551616)) ; native 213
(assert (>= in3 0)) ; native 214
(assert (< in3 18446744073709551616)) ; native 215
(assert (>= in4 0)) ; native 216
(assert (< in4 18446744073709551616)) ; native 217
(assert (>= in5 0)) ; native 218
(assert (< in5 18446744073709551616)) ; native 219
(assert (>= in6 0)) ; native 220
(assert (< in6 18446744073709551616)) ; native 221
(assert (>= in7 0)) ; native 222
(assert (< in7 18446744073709551616)) ; native 223
(assert (= redc_m0 nia_r_59)) ; native 224
(assert (= redc_t0_0 nia_r_58)) ; native 225
(assert (= redc_t0_1 nia_r_57)) ; native 226
(assert (= redc_t0_2 nia_r_56)) ; native 227
(assert (= redc_t0_3 nia_r_55)) ; native 228
(assert (= redc_t0_4 nia_r_54)) ; native 229
(assert (= redc_t0_5 nia_r_53)) ; native 230
(assert (= redc_t0_6 nia_r_52)) ; native 231
(assert (= redc_t0_7 nia_r_51)) ; native 232
(assert (= redc_t0_8 nia_r_50)) ; native 233
(assert (= redc_m1 nia_r_41)) ; native 234
(assert (= redc_t1_1 nia_r_40)) ; native 235
(assert (= redc_t1_2 nia_r_39)) ; native 236
(assert (= redc_t1_3 nia_r_38)) ; native 237
(assert (= redc_t1_4 nia_r_37)) ; native 238
(assert (= redc_t1_5 nia_r_36)) ; native 239
(assert (= redc_t1_6 nia_r_35)) ; native 240
(assert (= redc_t1_7 nia_r_34)) ; native 241
(assert (= redc_t1_8 nia_r_33)) ; native 242
(assert (= redc_m2 nia_r_25)) ; native 243
(assert (= redc_t2_2 nia_r_24)) ; native 244
(assert (= redc_t2_3 nia_r_23)) ; native 245
(assert (= redc_t2_4 nia_r_22)) ; native 246
(assert (= redc_t2_5 nia_r_21)) ; native 247
(assert (= redc_t2_6 nia_r_20)) ; native 248
(assert (= redc_t2_7 nia_r_19)) ; native 249
(assert (= redc_t2_8 nia_r_18)) ; native 250
(assert (= redc_m3 nia_r_11)) ; native 251
(assert (= redc_t3_3 nia_r_10)) ; native 252
(assert (= redc_t3_4 nia_r_9)) ; native 253
(assert (= redc_t3_5 nia_r_8)) ; native 254
(assert (= redc_t3_6 nia_r_7)) ; native 255
(assert (= redc_t3_7 nia_r_6)) ; native 256
(assert (= redc_t3_8 nia_r_5)) ; native 257
(assert (= redc_s0 redc_t3_4)) ; native 258
(assert (= redc_s1 redc_t3_5)) ; native 259
(assert (= redc_s2 redc_t3_6)) ; native 260
(assert (= redc_s3 redc_t3_7)) ; native 261
(assert (= redc_s4 redc_t3_8)) ; native 262
(assert (let ((a!1 (* 18446744073709551616 (+ redc_s3 (* 18446744073709551616 (+ redc_s4 0)))))) (let ((a!2 (* 18446744073709551616 (+ redc_s1 (* 18446744073709551616 (+ redc_s2 a!1)))))) (= redc_subn_subfull (- (+ redc_s0 a!2) 104778105256203122476811608356217768784378415327527922373614250378319798225011))))) ; native 263
(assert (>= redc_subn_intodigits_digit0 0)) ; native 264
(assert (< redc_subn_intodigits_digit0 18446744073709551616)) ; native 265
(assert (>= redc_subn_intodigits_digit1 0)) ; native 266
(assert (< redc_subn_intodigits_digit1 18446744073709551616)) ; native 267
(assert (>= redc_subn_intodigits_digit2 0)) ; native 268
(assert (< redc_subn_intodigits_digit2 18446744073709551616)) ; native 269
(assert (>= redc_subn_intodigits_digit3 0)) ; native 270
(assert (< redc_subn_intodigits_digit3 18446744073709551616)) ; native 271
(assert (>= redc_subn_intodigits_digit4 0)) ; native 272
(assert (< redc_subn_intodigits_digit4 18446744073709551616)) ; native 273
(assert (let ((a!1 (* 18446744073709551616 (+ redc_subn_intodigits_digit3 (* 18446744073709551616 (+ redc_subn_intodigits_digit4 0)))))) (let ((a!2 (* 18446744073709551616 (+ redc_subn_intodigits_digit1 (* 18446744073709551616 (+ redc_subn_intodigits_digit2 a!1)))))) (= (+ redc_subn_intodigits_digit0 a!2) redc_subn_subfull)))) ; native 274
(assert (= out0 redc_subn_intodigits_digit0)) ; native 275
(assert (= out1 redc_subn_intodigits_digit1)) ; native 276
(assert (= out2 redc_subn_intodigits_digit2)) ; native 277
(assert (= out3 redc_subn_intodigits_digit3)) ; native 278
(assert (let ((a!1 (* 18446744073709551616 (+ out2 (* 18446744073709551616 (+ out3 0))))) (a!2 (* 18446744073709551616 (+ in6 (* 18446744073709551616 (+ in7 0)))))) (let ((a!3 (* 18446744073709551616 (+ in4 (* 18446744073709551616 (+ in5 a!2)))))) (let ((a!4 (* 18446744073709551616 (+ in2 (* 18446744073709551616 (+ in3 a!3)))))) (let ((a!5 (* (+ in0 (* 18446744073709551616 (+ in1 a!4))) 83234269598773950106014588724403805476263708192231729699013207990468273687512))) (let ((a!6 (- (+ out0 (* 18446744073709551616 (+ out1 a!1))) a!5))) (not (= (mod a!6 104778105256203122476811608356217768784378415327527922373614250378319798225011) 0)))))))) ; native 279
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_3) (PMul (PConst redc_m3) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_0) (PConst 18446744073709551616)))) ; poly 2
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_3) (PMul (PConst redc_m3) (PConst 13351440302762641523))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_0)) (PMul (PConst nia_q_0) (PConst 18446744073709551616))))) ; poly 3
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_4) (PMul (PConst redc_m3) (PConst 15290510043012690575))) (PConst nia_q_0)))) (eqmodP1 a!1 (PConst nia_r_1) (PConst 18446744073709551616)))) ; poly 6
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_4) (PMul (PConst redc_m3) (PConst 15290510043012690575))) (PConst nia_q_0)))) (eqP (PSub a!1 (PConst nia_r_1)) (PMul (PConst nia_q_1) (PConst 18446744073709551616))))) ; poly 7
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_5) (PMul (PConst redc_m3) (PConst 8682261973540473872))) (PConst nia_q_1)))) (eqmodP1 a!1 (PConst nia_r_2) (PConst 18446744073709551616)))) ; poly 10
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_5) (PMul (PConst redc_m3) (PConst 8682261973540473872))) (PConst nia_q_1)))) (eqP (PSub a!1 (PConst nia_r_2)) (PMul (PConst nia_q_2) (PConst 18446744073709551616))))) ; poly 11
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_6) (PMul (PConst redc_m3) (PConst 16692115194744187561))) (PConst nia_q_2)))) (eqmodP1 a!1 (PConst nia_r_3) (PConst 18446744073709551616)))) ; poly 14
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_6) (PMul (PConst redc_m3) (PConst 16692115194744187561))) (PConst nia_q_2)))) (eqP (PSub a!1 (PConst nia_r_3)) (PMul (PConst nia_q_3) (PConst 18446744073709551616))))) ; poly 15
(assert (eqmodP1 (PAdd (PConst redc_t2_7) (PConst nia_q_3)) (PConst nia_r_4) (PConst 18446744073709551616))) ; poly 18
(assert (eqP (PSub (PAdd (PConst redc_t2_7) (PConst nia_q_3)) (PConst nia_r_4)) (PMul (PConst nia_q_4) (PConst 18446744073709551616)))) ; poly 19
(assert (eqmodP1 (PAdd (PConst redc_t2_8) (PConst nia_q_4)) (PConst nia_r_5) (PConst 18446744073709551616))) ; poly 22
(assert (eqmodP1 (PAdd (PConst redc_t2_7) (PConst nia_q_3)) (PConst nia_r_6) (PConst 18446744073709551616))) ; poly 25
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_6) (PMul (PConst redc_m3) (PConst 16692115194744187561))) (PConst nia_q_2)))) (eqmodP1 a!1 (PConst nia_r_7) (PConst 18446744073709551616)))) ; poly 28
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_5) (PMul (PConst redc_m3) (PConst 8682261973540473872))) (PConst nia_q_1)))) (eqmodP1 a!1 (PConst nia_r_8) (PConst 18446744073709551616)))) ; poly 31
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_4) (PMul (PConst redc_m3) (PConst 15290510043012690575))) (PConst nia_q_0)))) (eqmodP1 a!1 (PConst nia_r_9) (PConst 18446744073709551616)))) ; poly 34
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_3) (PMul (PConst redc_m3) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_10) (PConst 18446744073709551616)))) ; poly 37
(assert (eqmodP1 (PMul (PConst redc_t2_3) (PConst 9195910500498039621)) (PConst nia_r_11) (PConst 18446744073709551616))) ; poly 40
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_2) (PMul (PConst redc_m2) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_12) (PConst 18446744073709551616)))) ; poly 43
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_2) (PMul (PConst redc_m2) (PConst 13351440302762641523))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_12)) (PMul (PConst nia_q_12) (PConst 18446744073709551616))))) ; poly 44
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_3) (PMul (PConst redc_m2) (PConst 15290510043012690575))) (PConst nia_q_12)))) (eqmodP1 a!1 (PConst nia_r_13) (PConst 18446744073709551616)))) ; poly 47
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_3) (PMul (PConst redc_m2) (PConst 15290510043012690575))) (PConst nia_q_12)))) (eqP (PSub a!1 (PConst nia_r_13)) (PMul (PConst nia_q_13) (PConst 18446744073709551616))))) ; poly 48
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_4) (PMul (PConst redc_m2) (PConst 8682261973540473872))) (PConst nia_q_13)))) (eqmodP1 a!1 (PConst nia_r_14) (PConst 18446744073709551616)))) ; poly 51
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_4) (PMul (PConst redc_m2) (PConst 8682261973540473872))) (PConst nia_q_13)))) (eqP (PSub a!1 (PConst nia_r_14)) (PMul (PConst nia_q_14) (PConst 18446744073709551616))))) ; poly 52
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_5) (PMul (PConst redc_m2) (PConst 16692115194744187561))) (PConst nia_q_14)))) (eqmodP1 a!1 (PConst nia_r_15) (PConst 18446744073709551616)))) ; poly 55
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_5) (PMul (PConst redc_m2) (PConst 16692115194744187561))) (PConst nia_q_14)))) (eqP (PSub a!1 (PConst nia_r_15)) (PMul (PConst nia_q_15) (PConst 18446744073709551616))))) ; poly 56
(assert (eqmodP1 (PAdd (PConst redc_t1_6) (PConst nia_q_15)) (PConst nia_r_16) (PConst 18446744073709551616))) ; poly 59
(assert (eqP (PSub (PAdd (PConst redc_t1_6) (PConst nia_q_15)) (PConst nia_r_16)) (PMul (PConst nia_q_16) (PConst 18446744073709551616)))) ; poly 60
(assert (eqmodP1 (PAdd (PConst redc_t1_7) (PConst nia_q_16)) (PConst nia_r_17) (PConst 18446744073709551616))) ; poly 63
(assert (eqP (PSub (PAdd (PConst redc_t1_7) (PConst nia_q_16)) (PConst nia_r_17)) (PMul (PConst nia_q_17) (PConst 18446744073709551616)))) ; poly 64
(assert (eqmodP1 (PAdd (PConst redc_t1_8) (PConst nia_q_17)) (PConst nia_r_18) (PConst 18446744073709551616))) ; poly 67
(assert (eqmodP1 (PAdd (PConst redc_t1_7) (PConst nia_q_16)) (PConst nia_r_19) (PConst 18446744073709551616))) ; poly 70
(assert (eqmodP1 (PAdd (PConst redc_t1_6) (PConst nia_q_15)) (PConst nia_r_20) (PConst 18446744073709551616))) ; poly 73
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_5) (PMul (PConst redc_m2) (PConst 16692115194744187561))) (PConst nia_q_14)))) (eqmodP1 a!1 (PConst nia_r_21) (PConst 18446744073709551616)))) ; poly 76
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_4) (PMul (PConst redc_m2) (PConst 8682261973540473872))) (PConst nia_q_13)))) (eqmodP1 a!1 (PConst nia_r_22) (PConst 18446744073709551616)))) ; poly 79
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_3) (PMul (PConst redc_m2) (PConst 15290510043012690575))) (PConst nia_q_12)))) (eqmodP1 a!1 (PConst nia_r_23) (PConst 18446744073709551616)))) ; poly 82
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_2) (PMul (PConst redc_m2) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_24) (PConst 18446744073709551616)))) ; poly 85
(assert (eqmodP1 (PMul (PConst redc_t1_2) (PConst 9195910500498039621)) (PConst nia_r_25) (PConst 18446744073709551616))) ; poly 88
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_26) (PConst 18446744073709551616)))) ; poly 91
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 13351440302762641523))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_26)) (PMul (PConst nia_q_26) (PConst 18446744073709551616))))) ; poly 92
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 15290510043012690575))) (PConst nia_q_26)))) (eqmodP1 a!1 (PConst nia_r_27) (PConst 18446744073709551616)))) ; poly 95
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 15290510043012690575))) (PConst nia_q_26)))) (eqP (PSub a!1 (PConst nia_r_27)) (PMul (PConst nia_q_27) (PConst 18446744073709551616))))) ; poly 96
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_3) (PMul (PConst redc_m1) (PConst 8682261973540473872))) (PConst nia_q_27)))) (eqmodP1 a!1 (PConst nia_r_28) (PConst 18446744073709551616)))) ; poly 99
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_3) (PMul (PConst redc_m1) (PConst 8682261973540473872))) (PConst nia_q_27)))) (eqP (PSub a!1 (PConst nia_r_28)) (PMul (PConst nia_q_28) (PConst 18446744073709551616))))) ; poly 100
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_4) (PMul (PConst redc_m1) (PConst 16692115194744187561))) (PConst nia_q_28)))) (eqmodP1 a!1 (PConst nia_r_29) (PConst 18446744073709551616)))) ; poly 103
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_4) (PMul (PConst redc_m1) (PConst 16692115194744187561))) (PConst nia_q_28)))) (eqP (PSub a!1 (PConst nia_r_29)) (PMul (PConst nia_q_29) (PConst 18446744073709551616))))) ; poly 104
(assert (eqmodP1 (PAdd (PConst redc_t0_5) (PConst nia_q_29)) (PConst nia_r_30) (PConst 18446744073709551616))) ; poly 107
(assert (eqP (PSub (PAdd (PConst redc_t0_5) (PConst nia_q_29)) (PConst nia_r_30)) (PMul (PConst nia_q_30) (PConst 18446744073709551616)))) ; poly 108
(assert (eqmodP1 (PAdd (PConst redc_t0_6) (PConst nia_q_30)) (PConst nia_r_31) (PConst 18446744073709551616))) ; poly 111
(assert (eqP (PSub (PAdd (PConst redc_t0_6) (PConst nia_q_30)) (PConst nia_r_31)) (PMul (PConst nia_q_31) (PConst 18446744073709551616)))) ; poly 112
(assert (eqmodP1 (PAdd (PConst redc_t0_7) (PConst nia_q_31)) (PConst nia_r_32) (PConst 18446744073709551616))) ; poly 115
(assert (eqP (PSub (PAdd (PConst redc_t0_7) (PConst nia_q_31)) (PConst nia_r_32)) (PMul (PConst nia_q_32) (PConst 18446744073709551616)))) ; poly 116
(assert (eqmodP1 (PAdd (PConst redc_t0_8) (PConst nia_q_32)) (PConst nia_r_33) (PConst 18446744073709551616))) ; poly 119
(assert (eqmodP1 (PAdd (PConst redc_t0_7) (PConst nia_q_31)) (PConst nia_r_34) (PConst 18446744073709551616))) ; poly 122
(assert (eqmodP1 (PAdd (PConst redc_t0_6) (PConst nia_q_30)) (PConst nia_r_35) (PConst 18446744073709551616))) ; poly 125
(assert (eqmodP1 (PAdd (PConst redc_t0_5) (PConst nia_q_29)) (PConst nia_r_36) (PConst 18446744073709551616))) ; poly 128
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_4) (PMul (PConst redc_m1) (PConst 16692115194744187561))) (PConst nia_q_28)))) (eqmodP1 a!1 (PConst nia_r_37) (PConst 18446744073709551616)))) ; poly 131
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_3) (PMul (PConst redc_m1) (PConst 8682261973540473872))) (PConst nia_q_27)))) (eqmodP1 a!1 (PConst nia_r_38) (PConst 18446744073709551616)))) ; poly 134
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 15290510043012690575))) (PConst nia_q_26)))) (eqmodP1 a!1 (PConst nia_r_39) (PConst 18446744073709551616)))) ; poly 137
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_40) (PConst 18446744073709551616)))) ; poly 140
(assert (eqmodP1 (PMul (PConst redc_t0_1) (PConst 9195910500498039621)) (PConst nia_r_41) (PConst 18446744073709551616))) ; poly 143
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_42) (PConst 18446744073709551616)))) ; poly 146
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 13351440302762641523))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_42)) (PMul (PConst nia_q_42) (PConst 18446744073709551616))))) ; poly 147
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 15290510043012690575))) (PConst nia_q_42)))) (eqmodP1 a!1 (PConst nia_r_43) (PConst 18446744073709551616)))) ; poly 150
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 15290510043012690575))) (PConst nia_q_42)))) (eqP (PSub a!1 (PConst nia_r_43)) (PMul (PConst nia_q_43) (PConst 18446744073709551616))))) ; poly 151
(assert (let ((a!1 (PAdd (PAdd (PConst in2) (PMul (PConst redc_m0) (PConst 8682261973540473872))) (PConst nia_q_43)))) (eqmodP1 a!1 (PConst nia_r_44) (PConst 18446744073709551616)))) ; poly 154
(assert (let ((a!1 (PAdd (PAdd (PConst in2) (PMul (PConst redc_m0) (PConst 8682261973540473872))) (PConst nia_q_43)))) (eqP (PSub a!1 (PConst nia_r_44)) (PMul (PConst nia_q_44) (PConst 18446744073709551616))))) ; poly 155
(assert (let ((a!1 (PAdd (PAdd (PConst in3) (PMul (PConst redc_m0) (PConst 16692115194744187561))) (PConst nia_q_44)))) (eqmodP1 a!1 (PConst nia_r_45) (PConst 18446744073709551616)))) ; poly 158
(assert (let ((a!1 (PAdd (PAdd (PConst in3) (PMul (PConst redc_m0) (PConst 16692115194744187561))) (PConst nia_q_44)))) (eqP (PSub a!1 (PConst nia_r_45)) (PMul (PConst nia_q_45) (PConst 18446744073709551616))))) ; poly 159
(assert (eqmodP1 (PAdd (PConst in4) (PConst nia_q_45)) (PConst nia_r_46) (PConst 18446744073709551616))) ; poly 162
(assert (eqP (PSub (PAdd (PConst in4) (PConst nia_q_45)) (PConst nia_r_46)) (PMul (PConst nia_q_46) (PConst 18446744073709551616)))) ; poly 163
(assert (eqmodP1 (PAdd (PConst in5) (PConst nia_q_46)) (PConst nia_r_47) (PConst 18446744073709551616))) ; poly 166
(assert (eqP (PSub (PAdd (PConst in5) (PConst nia_q_46)) (PConst nia_r_47)) (PMul (PConst nia_q_47) (PConst 18446744073709551616)))) ; poly 167
(assert (eqmodP1 (PAdd (PConst in6) (PConst nia_q_47)) (PConst nia_r_48) (PConst 18446744073709551616))) ; poly 170
(assert (eqP (PSub (PAdd (PConst in6) (PConst nia_q_47)) (PConst nia_r_48)) (PMul (PConst nia_q_48) (PConst 18446744073709551616)))) ; poly 171
(assert (eqmodP1 (PAdd (PConst in7) (PConst nia_q_48)) (PConst nia_r_49) (PConst 18446744073709551616))) ; poly 174
(assert (eqP (PSub (PAdd (PConst in7) (PConst nia_q_48)) (PConst nia_r_49)) (PMul (PConst nia_q_49) (PConst 18446744073709551616)))) ; poly 175
(assert (eqmodP1 (PAdd (PConst 0) (PConst nia_q_49)) (PConst nia_r_50) (PConst 18446744073709551616))) ; poly 178
(assert (eqmodP1 (PAdd (PConst in7) (PConst nia_q_48)) (PConst nia_r_51) (PConst 18446744073709551616))) ; poly 181
(assert (eqmodP1 (PAdd (PConst in6) (PConst nia_q_47)) (PConst nia_r_52) (PConst 18446744073709551616))) ; poly 184
(assert (eqmodP1 (PAdd (PConst in5) (PConst nia_q_46)) (PConst nia_r_53) (PConst 18446744073709551616))) ; poly 187
(assert (eqmodP1 (PAdd (PConst in4) (PConst nia_q_45)) (PConst nia_r_54) (PConst 18446744073709551616))) ; poly 190
(assert (let ((a!1 (PAdd (PAdd (PConst in3) (PMul (PConst redc_m0) (PConst 16692115194744187561))) (PConst nia_q_44)))) (eqmodP1 a!1 (PConst nia_r_55) (PConst 18446744073709551616)))) ; poly 193
(assert (let ((a!1 (PAdd (PAdd (PConst in2) (PMul (PConst redc_m0) (PConst 8682261973540473872))) (PConst nia_q_43)))) (eqmodP1 a!1 (PConst nia_r_56) (PConst 18446744073709551616)))) ; poly 196
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 15290510043012690575))) (PConst nia_q_42)))) (eqmodP1 a!1 (PConst nia_r_57) (PConst 18446744073709551616)))) ; poly 199
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 13351440302762641523))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_58) (PConst 18446744073709551616)))) ; poly 202
(assert (eqmodP1 (PMul (PConst in0) (PConst 9195910500498039621)) (PConst nia_r_59) (PConst 18446744073709551616))) ; poly 205
(assert (eqP (PConst redc_m0) (PConst nia_r_59))) ; poly 224
(assert (eqP (PConst redc_t0_0) (PConst nia_r_58))) ; poly 225
(assert (eqP (PConst redc_t0_1) (PConst nia_r_57))) ; poly 226
(assert (eqP (PConst redc_t0_2) (PConst nia_r_56))) ; poly 227
(assert (eqP (PConst redc_t0_3) (PConst nia_r_55))) ; poly 228
(assert (eqP (PConst redc_t0_4) (PConst nia_r_54))) ; poly 229
(assert (eqP (PConst redc_t0_5) (PConst nia_r_53))) ; poly 230
(assert (eqP (PConst redc_t0_6) (PConst nia_r_52))) ; poly 231
(assert (eqP (PConst redc_t0_7) (PConst nia_r_51))) ; poly 232
(assert (eqP (PConst redc_t0_8) (PConst nia_r_50))) ; poly 233
(assert (eqP (PConst redc_m1) (PConst nia_r_41))) ; poly 234
(assert (eqP (PConst redc_t1_1) (PConst nia_r_40))) ; poly 235
(assert (eqP (PConst redc_t1_2) (PConst nia_r_39))) ; poly 236
(assert (eqP (PConst redc_t1_3) (PConst nia_r_38))) ; poly 237
(assert (eqP (PConst redc_t1_4) (PConst nia_r_37))) ; poly 238
(assert (eqP (PConst redc_t1_5) (PConst nia_r_36))) ; poly 239
(assert (eqP (PConst redc_t1_6) (PConst nia_r_35))) ; poly 240
(assert (eqP (PConst redc_t1_7) (PConst nia_r_34))) ; poly 241
(assert (eqP (PConst redc_t1_8) (PConst nia_r_33))) ; poly 242
(assert (eqP (PConst redc_m2) (PConst nia_r_25))) ; poly 243
(assert (eqP (PConst redc_t2_2) (PConst nia_r_24))) ; poly 244
(assert (eqP (PConst redc_t2_3) (PConst nia_r_23))) ; poly 245
(assert (eqP (PConst redc_t2_4) (PConst nia_r_22))) ; poly 246
(assert (eqP (PConst redc_t2_5) (PConst nia_r_21))) ; poly 247
(assert (eqP (PConst redc_t2_6) (PConst nia_r_20))) ; poly 248
(assert (eqP (PConst redc_t2_7) (PConst nia_r_19))) ; poly 249
(assert (eqP (PConst redc_t2_8) (PConst nia_r_18))) ; poly 250
(assert (eqP (PConst redc_m3) (PConst nia_r_11))) ; poly 251
(assert (eqP (PConst redc_t3_3) (PConst nia_r_10))) ; poly 252
(assert (eqP (PConst redc_t3_4) (PConst nia_r_9))) ; poly 253
(assert (eqP (PConst redc_t3_5) (PConst nia_r_8))) ; poly 254
(assert (eqP (PConst redc_t3_6) (PConst nia_r_7))) ; poly 255
(assert (eqP (PConst redc_t3_7) (PConst nia_r_6))) ; poly 256
(assert (eqP (PConst redc_t3_8) (PConst nia_r_5))) ; poly 257
(assert (eqP (PConst redc_s0) (PConst redc_t3_4))) ; poly 258
(assert (eqP (PConst redc_s1) (PConst redc_t3_5))) ; poly 259
(assert (eqP (PConst redc_s2) (PConst redc_t3_6))) ; poly 260
(assert (eqP (PConst redc_s3) (PConst redc_t3_7))) ; poly 261
(assert (eqP (PConst redc_s4) (PConst redc_t3_8))) ; poly 262
(assert (let ((a!1 (PAdd (PConst redc_s3) (PMul (PConst 18446744073709551616) (PAdd (PConst redc_s4) (PConst 0)))))) (let ((a!2 (PMul (PConst 18446744073709551616) (PAdd (PConst redc_s2) (PMul (PConst 18446744073709551616) a!1))))) (let ((a!3 (PAdd (PConst redc_s0) (PMul (PConst 18446744073709551616) (PAdd (PConst redc_s1) a!2))))) (eqP (PConst redc_subn_subfull) (PSub a!3 (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))))))) ; poly 263
(assert (let ((a!1 (PAdd (PConst redc_subn_intodigits_digit3) (PMul (PConst 18446744073709551616) (PAdd (PConst redc_subn_intodigits_digit4) (PConst 0)))))) (let ((a!2 (PMul (PConst 18446744073709551616) (PAdd (PConst redc_subn_intodigits_digit2) (PMul (PConst 18446744073709551616) a!1))))) (let ((a!3 (PAdd (PConst redc_subn_intodigits_digit0) (PMul (PConst 18446744073709551616) (PAdd (PConst redc_subn_intodigits_digit1) a!2))))) (eqP a!3 (PConst redc_subn_subfull)))))) ; poly 274
(assert (eqP (PConst out0) (PConst redc_subn_intodigits_digit0))) ; poly 275
(assert (eqP (PConst out1) (PConst redc_subn_intodigits_digit1))) ; poly 276
(assert (eqP (PConst out2) (PConst redc_subn_intodigits_digit2))) ; poly 277
(assert (eqP (PConst out3) (PConst redc_subn_intodigits_digit3))) ; poly 278
(assert (let ((a!1 (PAdd (PConst out2) (PMul (PConst 18446744073709551616) (PAdd (PConst out3) (PConst 0))))) (a!3 (PAdd (PConst in6) (PMul (PConst 18446744073709551616) (PAdd (PConst in7) (PConst 0)))))) (let ((a!2 (PMul (PConst 18446744073709551616) (PAdd (PConst out1) (PMul (PConst 18446744073709551616) a!1)))) (a!4 (PMul (PConst 18446744073709551616) (PAdd (PConst in5) (PMul (PConst 18446744073709551616) a!3))))) (let ((a!5 (PAdd (PConst in3) (PMul (PConst 18446744073709551616) (PAdd (PConst in4) a!4))))) (let ((a!6 (PMul (PConst 18446744073709551616) (PAdd (PConst in2) (PMul (PConst 18446744073709551616) a!5))))) (let ((a!7 (PAdd (PConst in0) (PMul (PConst 18446744073709551616) (PAdd (PConst in1) a!6))))) (not (eqmodP1 (PAdd (PConst out0) a!2) (PMul a!7 (PConst 83234269598773950106014588724403805476263708192231729699013207990468273687512)) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011))))))))) ; poly 279
(check-sat)
(exit)
