; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_16_8_system22.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 0/0/0/0 other 32/0/32/0; selectors 0
; field elements are Int constants in [0, p) with p = 211
(set-info :smt-lib-version 2.6)
(set-logic ALL)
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
(declare-fun x0 () Int)
(declare-fun x1 () Int)
(declare-fun x2 () Int)
(declare-fun x3 () Int)
(declare-fun x4 () Int)
(declare-fun x5 () Int)
(declare-fun x6 () Int)
(declare-fun x7 () Int)
(declare-fun x8 () Int)
(declare-fun x9 () Int)
(declare-fun x10 () Int)
(declare-fun x11 () Int)
(declare-fun x12 () Int)
(declare-fun x13 () Int)
(declare-fun x14 () Int)
(declare-fun x15 () Int)
; native part
(assert (>= x0 0)) ; native 0
(assert (< x0 211)) ; native 1
(assert (>= x1 0)) ; native 2
(assert (< x1 211)) ; native 3
(assert (>= x2 0)) ; native 4
(assert (< x2 211)) ; native 5
(assert (>= x3 0)) ; native 6
(assert (< x3 211)) ; native 7
(assert (>= x4 0)) ; native 8
(assert (< x4 211)) ; native 9
(assert (>= x5 0)) ; native 10
(assert (< x5 211)) ; native 11
(assert (>= x6 0)) ; native 12
(assert (< x6 211)) ; native 13
(assert (>= x7 0)) ; native 14
(assert (< x7 211)) ; native 15
(assert (>= x8 0)) ; native 16
(assert (< x8 211)) ; native 17
(assert (>= x9 0)) ; native 18
(assert (< x9 211)) ; native 19
(assert (>= x10 0)) ; native 20
(assert (< x10 211)) ; native 21
(assert (>= x11 0)) ; native 22
(assert (< x11 211)) ; native 23
(assert (>= x12 0)) ; native 24
(assert (< x12 211)) ; native 25
(assert (>= x13 0)) ; native 26
(assert (< x13 211)) ; native 27
(assert (>= x14 0)) ; native 28
(assert (< x14 211)) ; native 29
(assert (>= x15 0)) ; native 30
(assert (< x15 211)) ; native 31
(assert (= (mod (- (+ (* x4 x4 x10 x15) (* 143 x4 x4 x10) (* 190 x4 x4 x15) (* 19 x4 x10 x15) (* 162 x4 x4) (* 185 x4 x10) (* 23 x4 x15) (* 142 x10 x15) (* 124 x4) (* 50 x10) (* 183 x15) 5) 0) 211) 0)) ; native 32
(assert (= (mod (- (+ (* x2 x2 x6 x6) (* 125 x2 x2 x6) (* 109 x2 x6 x6) (* 74 x2 x2) (* 121 x2 x6) (* 3 x6 x6) (* 48 x2) (* 164 x6) 11) 0) 211) 0)) ; native 33
(assert (= (mod (- (+ (* x1 x1 x4) (* 183 x1 x1) (* 97 x1 x4) (* 27 x1) (* 59 x4) 36) 0) 211) 0)) ; native 34
(assert (= (mod (- (+ (* x10 x10 x11 x11) (* 124 x10 x10 x11) (* 143 x10 x11 x11) (* 53 x10 x10) (* 8 x10 x11) (* 55 x11 x11) (* 194 x10) (* 68 x11) 172) 0) 211) 0)) ; native 35
(assert (= (mod (- (+ (* x1 x5 x5) (* 79 x1 x5) (* 153 x5 x5) (* 72 x1) (* 60 x5) 44) 0) 211) 0)) ; native 36
(assert (= (mod (- (+ (* x2 x2 x9 x9 x9 x13 x13 x13) (* 101 x2 x2 x9 x9 x9 x13 x13) (* 187 x2 x2 x9 x9 x13 x13 x13) (* 23 x2 x9 x9 x9 x13 x13 x13) (* 185 x2 x2 x9 x9 x9 x13) (* 108 x2 x2 x9 x9 x13 x13) (* 2 x2 x9 x9 x9 x13 x13) (* 123 x2 x2 x9 x13 x13 x13) (* 81 x2 x9 x9 x13 x13 x13) (* 63 x9 x9 x9 x13 x13 x13) (* 134 x2 x2 x9 x9 x9) (* 202 x2 x2 x9 x9 x13) (* 35 x2 x9 x9 x9 x13) (* 185 x2 x2 x9 x13 x13) (* 163 x2 x9 x9 x13 x13) (* 33 x9 x9 x9 x13 x13) (* 51 x2 x2 x13 x13 x13) (* 86 x2 x9 x13 x13 x13) (* 176 x9 x9 x13 x13 x13) (* 160 x2 x2 x9 x9) (* 128 x2 x9 x9 x9) (* 178 x2 x2 x9 x13) (* 4 x2 x9 x9 x13) (* 50 x9 x9 x9 x13) (* 87 x2 x2 x13 x13) (* 35 x2 x9 x13 x13) (* 52 x9 x9 x13 x13) (* 118 x2 x13 x13 x13) (* 153 x9 x13 x13 x13) (* 24 x2 x2 x9) (* 93 x2 x9 x9) (* 2 x9 x9 x9) (* 151 x2 x2 x13) (* 85 x2 x9 x13) (* 66 x9 x9 x13) (* 102 x2 x13 x13) (* 50 x9 x13 x13) (* 48 x13 x13 x13) (* 82 x2 x2) (* 130 x2 x9) (* 163 x9 x9) (* 97 x2 x13) (* 31 x9 x13) (* 206 x13 x13) (* 198 x2) (* 35 x9) (* 18 x13) 102) 0) 211) 0)) ; native 37
(assert (= (mod (- (+ (* x0 x10 x10 x15 x15 x15) (* 111 x0 x10 x10 x15 x15) (* 197 x0 x10 x15 x15 x15) (* 89 x10 x10 x15 x15 x15) (* 72 x0 x10 x10 x15) (* 134 x0 x10 x15 x15) (* 173 x10 x10 x15 x15) (* 13 x0 x15 x15 x15) (* 20 x10 x15 x15 x15) (* 44 x0 x10 x10) (* 47 x0 x10 x15) (* 78 x10 x10 x15) (* 177 x0 x15 x15) (* 110 x10 x15 x15) (* 102 x15 x15 x15) (* 17 x0 x10) (* 118 x10 x10) (* 92 x0 x15) (* 174 x10 x15) (* 139 x15 x15) (* 150 x0) (* 36 x10) (* 170 x15) 57) 0) 211) 0)) ; native 38
(assert (= (mod (- (+ (* x5 x5 x15 x15 x15) (* 32 x5 x5 x15 x15) (* 71 x5 x15 x15 x15) (* 11 x5 x5 x15) (* 162 x5 x15 x15) (* 82 x15 x15 x15) (* 112 x5 x5) (* 148 x5 x15) (* 92 x15 x15) (* 145 x5) (* 58 x15) 111) 0) 211) 0)) ; native 39
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x10)) (PConst x15)) (PMul (PMul (PMul (PConst 143) (PConst x4)) (PConst x4)) (PConst x10))) (PMul (PMul (PMul (PConst 190) (PConst x4)) (PConst x4)) (PConst x15))) (PMul (PMul (PMul (PConst 19) (PConst x4)) (PConst x10)) (PConst x15))) (PMul (PMul (PConst 162) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 185) (PConst x4)) (PConst x10))) (PMul (PMul (PConst 23) (PConst x4)) (PConst x15))) (PMul (PMul (PConst 142) (PConst x10)) (PConst x15))) (PMul (PConst 124) (PConst x4))) (PMul (PConst 50) (PConst x10))) (PMul (PConst 183) (PConst x15))) (PConst 5)) (PConst 0) (PConst 211))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x6)) (PConst x6)) (PMul (PMul (PMul (PConst 125) (PConst x2)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 109) (PConst x2)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 74) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 121) (PConst x2)) (PConst x6))) (PMul (PMul (PConst 3) (PConst x6)) (PConst x6))) (PMul (PConst 48) (PConst x2))) (PMul (PConst 164) (PConst x6))) (PConst 11)) (PConst 0) (PConst 211))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x1)) (PConst x4)) (PMul (PMul (PConst 183) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 97) (PConst x1)) (PConst x4))) (PMul (PConst 27) (PConst x1))) (PMul (PConst 59) (PConst x4))) (PConst 36)) (PConst 0) (PConst 211))) ; poly 34
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x10) (PConst x10)) (PConst x11)) (PConst x11)) (PMul (PMul (PMul (PConst 124) (PConst x10)) (PConst x10)) (PConst x11))) (PMul (PMul (PMul (PConst 143) (PConst x10)) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 53) (PConst x10)) (PConst x10))) (PMul (PMul (PConst 8) (PConst x10)) (PConst x11))) (PMul (PMul (PConst 55) (PConst x11)) (PConst x11))) (PMul (PConst 194) (PConst x10))) (PMul (PConst 68) (PConst x11))) (PConst 172)) (PConst 0) (PConst 211))) ; poly 35
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x5)) (PConst x5)) (PMul (PMul (PConst 79) (PConst x1)) (PConst x5))) (PMul (PMul (PConst 153) (PConst x5)) (PConst x5))) (PMul (PConst 72) (PConst x1))) (PMul (PConst 60) (PConst x5))) (PConst 44)) (PConst 0) (PConst 211))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 101) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 187) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 23) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 185) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 108) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 123) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 81) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 63) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 134) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 202) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 35) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 185) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 163) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 33) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 51) (PConst x2)) (PConst x2)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 86) (PConst x2)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 176) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 160) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 128) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 178) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 50) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 87) (PConst x2)) (PConst x2)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 35) (PConst x2)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 52) (PConst x9)) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 118) (PConst x2)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 153) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PConst 24) (PConst x2)) (PConst x2)) (PConst x9))) (PMul (PMul (PMul (PConst 93) (PConst x2)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 151) (PConst x2)) (PConst x2)) (PConst x13))) (PMul (PMul (PMul (PConst 85) (PConst x2)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PConst 66) (PConst x9)) (PConst x9)) (PConst x13))) (PMul (PMul (PMul (PConst 102) (PConst x2)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PConst 50) (PConst x9)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PConst 48) (PConst x13)) (PConst x13)) (PConst x13))) (PMul (PMul (PConst 82) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 130) (PConst x2)) (PConst x9))) (PMul (PMul (PConst 163) (PConst x9)) (PConst x9))) (PMul (PMul (PConst 97) (PConst x2)) (PConst x13))) (PMul (PMul (PConst 31) (PConst x9)) (PConst x13))) (PMul (PMul (PConst 206) (PConst x13)) (PConst x13))) (PMul (PConst 198) (PConst x2))) (PMul (PConst 35) (PConst x9))) (PMul (PConst 18) (PConst x13))) (PConst 102)) (PConst 0) (PConst 211))) ; poly 37
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x10)) (PConst x10)) (PConst x15)) (PConst x15)) (PConst x15)) (PMul (PMul (PMul (PMul (PMul (PConst 111) (PConst x0)) (PConst x10)) (PConst x10)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PMul (PConst 197) (PConst x0)) (PConst x10)) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PMul (PConst 89) (PConst x10)) (PConst x10)) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 72) (PConst x0)) (PConst x10)) (PConst x10)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 134) (PConst x0)) (PConst x10)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 173) (PConst x10)) (PConst x10)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 13) (PConst x0)) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 20) (PConst x10)) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 44) (PConst x0)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 47) (PConst x0)) (PConst x10)) (PConst x15))) (PMul (PMul (PMul (PConst 78) (PConst x10)) (PConst x10)) (PConst x15))) (PMul (PMul (PMul (PConst 177) (PConst x0)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 110) (PConst x10)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 102) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PConst 17) (PConst x0)) (PConst x10))) (PMul (PMul (PConst 118) (PConst x10)) (PConst x10))) (PMul (PMul (PConst 92) (PConst x0)) (PConst x15))) (PMul (PMul (PConst 174) (PConst x10)) (PConst x15))) (PMul (PMul (PConst 139) (PConst x15)) (PConst x15))) (PMul (PConst 150) (PConst x0))) (PMul (PConst 36) (PConst x10))) (PMul (PConst 170) (PConst x15))) (PConst 57)) (PConst 0) (PConst 211))) ; poly 38
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x15)) (PConst x15)) (PConst x15)) (PMul (PMul (PMul (PMul (PConst 32) (PConst x5)) (PConst x5)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 71) (PConst x5)) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 11) (PConst x5)) (PConst x5)) (PConst x15))) (PMul (PMul (PMul (PConst 162) (PConst x5)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 82) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PConst 112) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 148) (PConst x5)) (PConst x15))) (PMul (PMul (PConst 92) (PConst x15)) (PConst x15))) (PMul (PConst 145) (PConst x5))) (PMul (PConst 58) (PConst x15))) (PConst 111)) (PConst 0) (PConst 211))) ; poly 39
(check-sat)
(exit)
