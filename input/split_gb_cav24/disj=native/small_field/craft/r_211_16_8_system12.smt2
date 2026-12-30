; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_16_8_system12.smt2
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
(assert (= (mod (- (+ x12 62) 0) 211) 0)) ; native 32
(assert (= (mod (- (+ (* x1 x3 x7) (* 193 x1 x3) (* 2 x1 x7) (* 2 x3 x7) (* 175 x1) (* 175 x3) (* 4 x7) 139) 0) 211) 0)) ; native 33
(assert (= (mod (- (+ (* x2 x12 x12 x12) (* 83 x2 x12 x12) (* 187 x12 x12 x12) (* 28 x2 x12) (* 118 x12 x12) (* 185 x2) (* 172 x12) 202) 0) 211) 0)) ; native 34
(assert (= (mod (- (+ (* x4 x4 x4 x9 x9 x9) (* 35 x4 x4 x4 x9 x9) (* 185 x4 x4 x9 x9 x9) (* 65 x4 x4 x4 x9) (* 145 x4 x4 x9 x9) (* 185 x4 x9 x9 x9) (* 130 x4 x4 x4) (* 209 x4 x4 x9) (* 145 x4 x9 x9) (* 180 x9 x9 x9) (* 207 x4 x4) (* 209 x4 x9) (* 181 x9 x9) (* 207 x4) (* 95 x9) 190) 0) 211) 0)) ; native 35
(assert (= (mod (- (+ (* x2 x6) (* 30 x2) (* 124 x6) 133) 0) 211) 0)) ; native 36
(assert (= (mod (- (+ (* x1 x1 x1) (* 120 x1 x1) (* 31 x1) 32) 0) 211) 0)) ; native 37
(assert (= (mod (- (+ (* x1 x1 x5 x5 x6 x6 x6) (* 203 x1 x1 x5 x5 x6 x6) (* 124 x1 x1 x5 x6 x6 x6) (* 195 x1 x5 x5 x6 x6 x6) (* 2 x1 x1 x5 x5 x6) (* 63 x1 x1 x5 x6 x6) (* 128 x1 x5 x5 x6 x6) (* 134 x1 x1 x6 x6 x6) (* 126 x1 x5 x6 x6 x6) (* 141 x5 x5 x6 x6 x6) (* 149 x1 x1 x5 x5) (* 37 x1 x1 x5 x6) (* 179 x1 x5 x5 x6) (* 194 x1 x1 x6 x6) (* 47 x1 x5 x6 x6) (* 138 x5 x5 x6 x6) (* 177 x1 x6 x6 x6) (* 182 x5 x6 x6 x6) (* 119 x1 x1 x5) (* 148 x1 x5 x5) (* 57 x1 x1 x6) (* 41 x1 x5 x6) (* 71 x5 x5 x6) (* 61 x1 x6 x6) (* 21 x5 x6 x6) (* 115 x6 x6 x6) (* 132 x1 x1) (* 206 x1 x5) (* 120 x5 x5) (* 143 x1 x6) (* 153 x5 x6) (* 135 x6 x6) (* 209 x1) (* 110 x5) (* 19 x6) 44) 0) 211) 0)) ; native 38
(assert (= (mod (- (+ x9 36) 0) 211) 0)) ; native 39
; algebraic part
(assert (eqmodP1 (PAdd (PConst x12) (PConst 62)) (PConst 0) (PConst 211))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x3)) (PConst x7)) (PMul (PMul (PConst 193) (PConst x1)) (PConst x3))) (PMul (PMul (PConst 2) (PConst x1)) (PConst x7))) (PMul (PMul (PConst 2) (PConst x3)) (PConst x7))) (PMul (PConst 175) (PConst x1))) (PMul (PConst 175) (PConst x3))) (PMul (PConst 4) (PConst x7))) (PConst 139)) (PConst 0) (PConst 211))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x2) (PConst x12)) (PConst x12)) (PConst x12)) (PMul (PMul (PMul (PConst 83) (PConst x2)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 187) (PConst x12)) (PConst x12)) (PConst x12))) (PMul (PMul (PConst 28) (PConst x2)) (PConst x12))) (PMul (PMul (PConst 118) (PConst x12)) (PConst x12))) (PMul (PConst 185) (PConst x2))) (PMul (PConst 172) (PConst x12))) (PConst 202)) (PConst 0) (PConst 211))) ; poly 34
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x4)) (PConst x9)) (PConst x9)) (PConst x9)) (PMul (PMul (PMul (PMul (PMul (PConst 35) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 185) (PConst x4)) (PConst x4)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 65) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 145) (PConst x4)) (PConst x4)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 185) (PConst x4)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 130) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 209) (PConst x4)) (PConst x4)) (PConst x9))) (PMul (PMul (PMul (PConst 145) (PConst x4)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 180) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PConst 207) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 209) (PConst x4)) (PConst x9))) (PMul (PMul (PConst 181) (PConst x9)) (PConst x9))) (PMul (PConst 207) (PConst x4))) (PMul (PConst 95) (PConst x9))) (PConst 190)) (PConst 0) (PConst 211))) ; poly 35
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x2) (PConst x6)) (PMul (PConst 30) (PConst x2))) (PMul (PConst 124) (PConst x6))) (PConst 133)) (PConst 0) (PConst 211))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x1)) (PConst x1)) (PMul (PMul (PConst 120) (PConst x1)) (PConst x1))) (PMul (PConst 31) (PConst x1))) (PConst 32)) (PConst 0) (PConst 211))) ; poly 37
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x6)) (PConst x6)) (PConst x6)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 203) (PConst x1)) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 124) (PConst x1)) (PConst x1)) (PConst x5)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 195) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 63) (PConst x1)) (PConst x1)) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 128) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 134) (PConst x1)) (PConst x1)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 126) (PConst x1)) (PConst x5)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 141) (PConst x5)) (PConst x5)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 149) (PConst x1)) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst 37) (PConst x1)) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 179) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 194) (PConst x1)) (PConst x1)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 47) (PConst x1)) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 138) (PConst x5)) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 177) (PConst x1)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 182) (PConst x5)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 119) (PConst x1)) (PConst x1)) (PConst x5))) (PMul (PMul (PMul (PConst 148) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 57) (PConst x1)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 41) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 71) (PConst x5)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 61) (PConst x1)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 21) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 115) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 132) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 206) (PConst x1)) (PConst x5))) (PMul (PMul (PConst 120) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 143) (PConst x1)) (PConst x6))) (PMul (PMul (PConst 153) (PConst x5)) (PConst x6))) (PMul (PMul (PConst 135) (PConst x6)) (PConst x6))) (PMul (PConst 209) (PConst x1))) (PMul (PConst 110) (PConst x5))) (PMul (PConst 19) (PConst x6))) (PConst 44)) (PConst 0) (PConst 211))) ; poly 38
(assert (eqmodP1 (PAdd (PConst x9) (PConst 36)) (PConst 0) (PConst 211))) ; poly 39
(check-sat)
(exit)
