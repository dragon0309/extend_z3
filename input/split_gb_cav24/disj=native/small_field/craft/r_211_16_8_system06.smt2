; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_16_8_system06.smt2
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
(assert (= (mod (- (+ (* x6 x6 x6 x7 x9 x9 x9) (* 195 x6 x6 x6 x7 x9 x9) (* x6 x6 x6 x9 x9 x9) (* 4 x6 x6 x7 x9 x9 x9) (* 178 x6 x6 x6 x7 x9) (* 195 x6 x6 x6 x9 x9) (* 147 x6 x6 x7 x9 x9) (* 4 x6 x6 x9 x9 x9) (* 106 x6 x7 x9 x9 x9) (* 87 x6 x6 x6 x7) (* 178 x6 x6 x6 x9) (* 79 x6 x6 x7 x9) (* 147 x6 x6 x9 x9) (* 203 x6 x7 x9 x9) (* 106 x6 x9 x9 x9) (* 188 x7 x9 x9 x9) (* 87 x6 x6 x6) (* 137 x6 x6 x7) (* 79 x6 x6 x9) (* 89 x6 x7 x9) (* 203 x6 x9 x9) (* 157 x7 x9 x9) (* 188 x9 x9 x9) (* 137 x6 x6) (* 149 x6 x7) (* 89 x6 x9) (* 126 x7 x9) (* 157 x9 x9) (* 149 x6) (* 109 x7) (* 126 x9) 109) 0) 211) 0)) ; native 32
(assert (= (mod (- (+ (* x1 x1 x11 x11 x11) (* 34 x1 x1 x11 x11) (* 119 x1 x11 x11 x11) (* 87 x1 x1 x11) (* 37 x1 x11 x11) (* 28 x11 x11 x11) (* 130 x1 x1) (* 14 x1 x11) (* 108 x11 x11) (* 67 x1) (* 115 x11) 53) 0) 211) 0)) ; native 33
(assert (= (mod (- (+ (* x0 x0 x0 x11 x11 x11) (* 7 x0 x0 x0 x11 x11) (* 180 x0 x0 x11 x11 x11) (* 146 x0 x0 x0 x11) (* 205 x0 x0 x11 x11) (* 208 x0 x11 x11 x11) (* 52 x0 x0 x0) (* 116 x0 x0 x11) (* 190 x0 x11 x11) (* 127 x11 x11 x11) (* 76 x0 x0) (* 195 x0 x11) (* 45 x11 x11) (* 55 x0) (* 185 x11) 63) 0) 211) 0)) ; native 34
(assert (= (mod (- (+ (* x0 x0) (* 88 x0) 64) 0) 211) 0)) ; native 35
(assert (= (mod (- (+ (* x4 x4 x4 x12 x13) (* 9 x4 x4 x4 x12) (* 190 x4 x4 x4 x13) (* 174 x4 x4 x12 x13) (* 22 x4 x4 x4) (* 89 x4 x4 x12) (* 144 x4 x4 x13) (* 201 x4 x12 x13) (* 30 x4 x4) (* 121 x4 x12) (* 210 x4 x13) (* 50 x12 x13) (* 202 x4) (* 28 x12) (* 5 x13) 45) 0) 211) 0)) ; native 36
(assert (= (mod (- (+ (* x14 x14) (* 25 x14) 196) 0) 211) 0)) ; native 37
(assert (= (mod (- (+ (* x9 x13) (* 73 x9) (* 179 x13) 196) 0) 211) 0)) ; native 38
(assert (= (mod (- x9 0) 211) 0)) ; native 39
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x6) (PConst x6)) (PConst x6)) (PConst x7)) (PConst x9)) (PConst x9)) (PConst x9)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 195) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst x6) (PConst x6)) (PConst x6)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 4) (PConst x6)) (PConst x6)) (PConst x7)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 178) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 195) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 147) (PConst x6)) (PConst x6)) (PConst x7)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 4) (PConst x6)) (PConst x6)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 106) (PConst x6)) (PConst x7)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 87) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 178) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 79) (PConst x6)) (PConst x6)) (PConst x7)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 147) (PConst x6)) (PConst x6)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 203) (PConst x6)) (PConst x7)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 106) (PConst x6)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 188) (PConst x7)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 87) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 137) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 79) (PConst x6)) (PConst x6)) (PConst x9))) (PMul (PMul (PMul (PConst 89) (PConst x6)) (PConst x7)) (PConst x9))) (PMul (PMul (PMul (PConst 203) (PConst x6)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 157) (PConst x7)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 188) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PConst 137) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 149) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 89) (PConst x6)) (PConst x9))) (PMul (PMul (PConst 126) (PConst x7)) (PConst x9))) (PMul (PMul (PConst 157) (PConst x9)) (PConst x9))) (PMul (PConst 149) (PConst x6))) (PMul (PConst 109) (PConst x7))) (PMul (PConst 126) (PConst x9))) (PConst 109)) (PConst 0) (PConst 211))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x11)) (PConst x11)) (PConst x11)) (PMul (PMul (PMul (PMul (PConst 34) (PConst x1)) (PConst x1)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PMul (PConst 119) (PConst x1)) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 87) (PConst x1)) (PConst x1)) (PConst x11))) (PMul (PMul (PMul (PConst 37) (PConst x1)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 28) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 130) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 14) (PConst x1)) (PConst x11))) (PMul (PMul (PConst 108) (PConst x11)) (PConst x11))) (PMul (PConst 67) (PConst x1))) (PMul (PConst 115) (PConst x11))) (PConst 53)) (PConst 0) (PConst 211))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x0)) (PConst x11)) (PConst x11)) (PConst x11)) (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PMul (PMul (PConst 180) (PConst x0)) (PConst x0)) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PMul (PConst 146) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x11))) (PMul (PMul (PMul (PMul (PConst 205) (PConst x0)) (PConst x0)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PMul (PConst 208) (PConst x0)) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 52) (PConst x0)) (PConst x0)) (PConst x0))) (PMul (PMul (PMul (PConst 116) (PConst x0)) (PConst x0)) (PConst x11))) (PMul (PMul (PMul (PConst 190) (PConst x0)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 127) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 76) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 195) (PConst x0)) (PConst x11))) (PMul (PMul (PConst 45) (PConst x11)) (PConst x11))) (PMul (PConst 55) (PConst x0))) (PMul (PConst 185) (PConst x11))) (PConst 63)) (PConst 0) (PConst 211))) ; poly 34
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x0) (PConst x0)) (PMul (PConst 88) (PConst x0))) (PConst 64)) (PConst 0) (PConst 211))) ; poly 35
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x4)) (PConst x12)) (PConst x13)) (PMul (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 190) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 174) (PConst x4)) (PConst x4)) (PConst x12)) (PConst x13))) (PMul (PMul (PMul (PConst 22) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 89) (PConst x4)) (PConst x4)) (PConst x12))) (PMul (PMul (PMul (PConst 144) (PConst x4)) (PConst x4)) (PConst x13))) (PMul (PMul (PMul (PConst 201) (PConst x4)) (PConst x12)) (PConst x13))) (PMul (PMul (PConst 30) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 121) (PConst x4)) (PConst x12))) (PMul (PMul (PConst 210) (PConst x4)) (PConst x13))) (PMul (PMul (PConst 50) (PConst x12)) (PConst x13))) (PMul (PConst 202) (PConst x4))) (PMul (PConst 28) (PConst x12))) (PMul (PConst 5) (PConst x13))) (PConst 45)) (PConst 0) (PConst 211))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x14) (PConst x14)) (PMul (PConst 25) (PConst x14))) (PConst 196)) (PConst 0) (PConst 211))) ; poly 37
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x9) (PConst x13)) (PMul (PConst 73) (PConst x9))) (PMul (PConst 179) (PConst x13))) (PConst 196)) (PConst 0) (PConst 211))) ; poly 38
(assert (eqmodP1 (PConst x9) (PConst 0) (PConst 211))) ; poly 39
(check-sat)
(exit)
