; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_16_8_system09.smt2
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
(assert (= (mod (- (+ (* x0 x0 x15 x15 x15) (* 128 x0 x0 x15 x15) (* 83 x0 x15 x15 x15) (* 14 x0 x0 x15) (* 74 x0 x15 x15) (* 173 x15 x15 x15) (* 48 x0 x0) (* 107 x0 x15) (* 200 x15 x15) (* 186 x0) (* 101 x15) 75) 0) 211) 0)) ; native 32
(assert (= (mod (- (+ (* x2 x8 x12 x12 x12) (* 126 x2 x8 x12 x12) (* 87 x2 x12 x12 x12) (* 35 x8 x12 x12 x12) (* 82 x2 x8 x12) (* 201 x2 x12 x12) (* 190 x8 x12 x12) (* 91 x12 x12 x12) (* 198 x2 x8) (* 171 x2 x12) (* 127 x8 x12) (* 72 x12 x12) (* 135 x2) (* 178 x8) (* 77 x12) 83) 0) 211) 0)) ; native 33
(assert (= (mod (- (+ (* x4 x4 x7 x7 x7) (* 181 x4 x4 x7 x7) (* 140 x4 x7 x7 x7) (* 167 x4 x4 x7) (* 20 x4 x7 x7) (* 155 x7 x7 x7) (* 73 x4 x4) (* 170 x4 x7) (* 203 x7 x7) (* 92 x4) (* 143 x7) 132) 0) 211) 0)) ; native 34
(assert (= (mod (- (+ (* x5 x7 x7 x7 x10 x10) (* 63 x5 x7 x7 x7 x10) (* 183 x5 x7 x7 x10 x10) (* 38 x7 x7 x7 x10 x10) (* 47 x5 x7 x7 x7) (* 135 x5 x7 x7 x10) (* 73 x7 x7 x7 x10) (* 81 x5 x7 x10 x10) (* 202 x7 x7 x10 x10) (* 161 x5 x7 x7) (* 98 x7 x7 x7) (* 39 x5 x7 x10) (* 66 x7 x7 x10) (* 111 x5 x10 x10) (* 124 x7 x10 x10) (* 9 x5 x7) (* 210 x7 x7) (* 30 x5 x10) (* 5 x7 x10) (* 209 x10 x10) (* 153 x5) (* 131 x7) (* 85 x10) 117) 0) 211) 0)) ; native 35
(assert (= (mod (- (+ (* x2 x2 x9 x9 x15 x15) (* 208 x2 x2 x9 x9 x15) (* 33 x2 x2 x9 x15 x15) (* 62 x2 x9 x9 x15 x15) (* 184 x2 x2 x9 x9) (* 112 x2 x2 x9 x15) (* 25 x2 x9 x9 x15) (* 103 x2 x2 x15 x15) (* 147 x2 x9 x15 x15) (* 206 x9 x9 x15 x15) (* 164 x2 x2 x9) (* 14 x2 x9 x9) (* 113 x2 x2 x15) (* 192 x2 x9 x15) (* 15 x9 x9 x15) (* 56 x2 x15 x15) (* 46 x9 x15 x15) (* 173 x2 x2) (* 40 x2 x9) (* 135 x9 x9) (* 43 x2 x15) (* 73 x9 x15) (* 118 x15 x15) (* 176 x2) (* 24 x9) (* 68 x15) 190) 0) 211) 0)) ; native 36
(assert (= (mod (- (+ (* x10 x10) (* 101 x10) 175) 0) 211) 0)) ; native 37
(assert (= (mod (- (+ (* x0 x0 x0 x7 x7) (* 201 x0 x0 x0 x7) (* 49 x0 x0 x7 x7) (* 119 x0 x0 x0) (* 143 x0 x0 x7) (* 98 x0 x7 x7) (* 134 x0 x0) (* 75 x0 x7) (* 203 x7 x7) (* 57 x0) (* 80 x7) 103) 0) 211) 0)) ; native 38
(assert (= (mod (- (+ (* x4 x4 x7 x7 x14 x14) (* 197 x4 x4 x7 x7 x14) (* 85 x4 x4 x7 x14 x14) (* 7 x4 x7 x7 x14 x14) (* 4 x4 x4 x7 x7) (* 76 x4 x4 x7 x14) (* 113 x4 x7 x7 x14) (* 141 x4 x4 x14 x14) (* 173 x4 x7 x14 x14) (* 13 x7 x7 x14 x14) (* 129 x4 x4 x7) (* 28 x4 x7 x7) (* 136 x4 x4 x14) (* 110 x4 x7 x14) (* 29 x7 x7 x14) (* 143 x4 x14 x14) (* 50 x7 x14 x14) (* 142 x4 x4) (* 59 x4 x7) (* 52 x7 x7) (* 108 x4 x14) (* 144 x7 x14) (* 145 x14 x14) (* 150 x4) (* 200 x7) (* 80 x14) 158) 0) 211) 0)) ; native 39
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x15)) (PConst x15)) (PConst x15)) (PMul (PMul (PMul (PMul (PConst 128) (PConst x0)) (PConst x0)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 83) (PConst x0)) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 14) (PConst x0)) (PConst x0)) (PConst x15))) (PMul (PMul (PMul (PConst 74) (PConst x0)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 173) (PConst x15)) (PConst x15)) (PConst x15))) (PMul (PMul (PConst 48) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 107) (PConst x0)) (PConst x15))) (PMul (PMul (PConst 200) (PConst x15)) (PConst x15))) (PMul (PConst 186) (PConst x0))) (PMul (PConst 101) (PConst x15))) (PConst 75)) (PConst 0) (PConst 211))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x2) (PConst x8)) (PConst x12)) (PConst x12)) (PConst x12)) (PMul (PMul (PMul (PMul (PConst 126) (PConst x2)) (PConst x8)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 87) (PConst x2)) (PConst x12)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 35) (PConst x8)) (PConst x12)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 82) (PConst x2)) (PConst x8)) (PConst x12))) (PMul (PMul (PMul (PConst 201) (PConst x2)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 190) (PConst x8)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 91) (PConst x12)) (PConst x12)) (PConst x12))) (PMul (PMul (PConst 198) (PConst x2)) (PConst x8))) (PMul (PMul (PConst 171) (PConst x2)) (PConst x12))) (PMul (PMul (PConst 127) (PConst x8)) (PConst x12))) (PMul (PMul (PConst 72) (PConst x12)) (PConst x12))) (PMul (PConst 135) (PConst x2))) (PMul (PConst 178) (PConst x8))) (PMul (PConst 77) (PConst x12))) (PConst 83)) (PConst 0) (PConst 211))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7)) (PMul (PMul (PMul (PMul (PConst 181) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 140) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 167) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 20) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 155) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 73) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 170) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 203) (PConst x7)) (PConst x7))) (PMul (PConst 92) (PConst x4))) (PMul (PConst 143) (PConst x7))) (PConst 132)) (PConst 0) (PConst 211))) ; poly 34
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x5) (PConst x7)) (PConst x7)) (PConst x7)) (PConst x10)) (PConst x10)) (PMul (PMul (PMul (PMul (PMul (PConst 63) (PConst x5)) (PConst x7)) (PConst x7)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 183) (PConst x5)) (PConst x7)) (PConst x7)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 38) (PConst x7)) (PConst x7)) (PConst x7)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 47) (PConst x5)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 135) (PConst x5)) (PConst x7)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 73) (PConst x7)) (PConst x7)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 81) (PConst x5)) (PConst x7)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 202) (PConst x7)) (PConst x7)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 161) (PConst x5)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 98) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 39) (PConst x5)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PConst 66) (PConst x7)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PConst 111) (PConst x5)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 124) (PConst x7)) (PConst x10)) (PConst x10))) (PMul (PMul (PConst 9) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 210) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 30) (PConst x5)) (PConst x10))) (PMul (PMul (PConst 5) (PConst x7)) (PConst x10))) (PMul (PMul (PConst 209) (PConst x10)) (PConst x10))) (PMul (PConst 153) (PConst x5))) (PMul (PConst 131) (PConst x7))) (PMul (PConst 85) (PConst x10))) (PConst 117)) (PConst 0) (PConst 211))) ; poly 35
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x15)) (PConst x15)) (PMul (PMul (PMul (PMul (PMul (PConst 208) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x15))) (PMul (PMul (PMul (PMul (PMul (PConst 33) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PMul (PConst 62) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 184) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 112) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 25) (PConst x2)) (PConst x9)) (PConst x9)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 103) (PConst x2)) (PConst x2)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 147) (PConst x2)) (PConst x9)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PMul (PConst 206) (PConst x9)) (PConst x9)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 164) (PConst x2)) (PConst x2)) (PConst x9))) (PMul (PMul (PMul (PConst 14) (PConst x2)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 113) (PConst x2)) (PConst x2)) (PConst x15))) (PMul (PMul (PMul (PConst 192) (PConst x2)) (PConst x9)) (PConst x15))) (PMul (PMul (PMul (PConst 15) (PConst x9)) (PConst x9)) (PConst x15))) (PMul (PMul (PMul (PConst 56) (PConst x2)) (PConst x15)) (PConst x15))) (PMul (PMul (PMul (PConst 46) (PConst x9)) (PConst x15)) (PConst x15))) (PMul (PMul (PConst 173) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 40) (PConst x2)) (PConst x9))) (PMul (PMul (PConst 135) (PConst x9)) (PConst x9))) (PMul (PMul (PConst 43) (PConst x2)) (PConst x15))) (PMul (PMul (PConst 73) (PConst x9)) (PConst x15))) (PMul (PMul (PConst 118) (PConst x15)) (PConst x15))) (PMul (PConst 176) (PConst x2))) (PMul (PConst 24) (PConst x9))) (PMul (PConst 68) (PConst x15))) (PConst 190)) (PConst 0) (PConst 211))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x10) (PConst x10)) (PMul (PConst 101) (PConst x10))) (PConst 175)) (PConst 0) (PConst 211))) ; poly 37
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x0)) (PConst x7)) (PConst x7)) (PMul (PMul (PMul (PMul (PConst 201) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 49) (PConst x0)) (PConst x0)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 119) (PConst x0)) (PConst x0)) (PConst x0))) (PMul (PMul (PMul (PConst 143) (PConst x0)) (PConst x0)) (PConst x7))) (PMul (PMul (PMul (PConst 98) (PConst x0)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 134) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 75) (PConst x0)) (PConst x7))) (PMul (PMul (PConst 203) (PConst x7)) (PConst x7))) (PMul (PConst 57) (PConst x0))) (PMul (PConst 80) (PConst x7))) (PConst 103)) (PConst 0) (PConst 211))) ; poly 38
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x14)) (PConst x14)) (PMul (PMul (PMul (PMul (PMul (PConst 197) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 85) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 76) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 113) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 141) (PConst x4)) (PConst x4)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 173) (PConst x4)) (PConst x7)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 13) (PConst x7)) (PConst x7)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 129) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 28) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 136) (PConst x4)) (PConst x4)) (PConst x14))) (PMul (PMul (PMul (PConst 110) (PConst x4)) (PConst x7)) (PConst x14))) (PMul (PMul (PMul (PConst 29) (PConst x7)) (PConst x7)) (PConst x14))) (PMul (PMul (PMul (PConst 143) (PConst x4)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 50) (PConst x7)) (PConst x14)) (PConst x14))) (PMul (PMul (PConst 142) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 59) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 52) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 108) (PConst x4)) (PConst x14))) (PMul (PMul (PConst 144) (PConst x7)) (PConst x14))) (PMul (PMul (PConst 145) (PConst x14)) (PConst x14))) (PMul (PConst 150) (PConst x4))) (PMul (PConst 200) (PConst x7))) (PMul (PConst 80) (PConst x14))) (PConst 158)) (PConst 0) (PConst 211))) ; poly 39
(check-sat)
(exit)
