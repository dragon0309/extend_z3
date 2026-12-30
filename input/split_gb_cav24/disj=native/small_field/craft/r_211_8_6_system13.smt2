; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system13.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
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
(assert (= (mod (- (+ (* x0 x0 x0 x1 x1 x1) (* 2 x0 x0 x0 x1 x1) (* 58 x0 x0 x1 x1 x1) (* 180 x0 x0 x0 x1) (* 116 x0 x0 x1 x1) (* 204 x0 x1 x1 x1) (* 94 x0 x0 x0) (* 101 x0 x0 x1) (* 197 x0 x1 x1) (* 111 x1 x1 x1) (* 177 x0 x0) (* 6 x0 x1) (* 11 x1 x1) (* 186 x0) (* 146 x1) 95) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ x4 39) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* x3 x3 x3 x6 x6 x6 x7) (* 37 x3 x3 x3 x6 x6 x6) (* 135 x3 x3 x3 x6 x6 x7) (* 115 x3 x3 x6 x6 x6 x7) (* 142 x3 x3 x3 x6 x6) (* 35 x3 x3 x6 x6 x6) (* 149 x3 x3 x3 x6 x7) (* 122 x3 x3 x6 x6 x7) (* 83 x3 x6 x6 x6 x7) (* 27 x3 x3 x3 x6) (* 83 x3 x3 x6 x6) (* 117 x3 x6 x6 x6) (* 179 x3 x3 x3 x7) (* 44 x3 x3 x6 x7) (* 22 x3 x6 x6 x7) (* 85 x6 x6 x6 x7) (* 82 x3 x3 x3) (* 151 x3 x3 x6) (* 181 x3 x6 x6) (* 191 x6 x6 x6) (* 118 x3 x3 x7) (* 129 x3 x6 x7) (* 81 x6 x6 x7) (* 146 x3 x3) (* 131 x3 x6) (* 43 x6 x6) (* 87 x3 x7) (* 5 x6 x7) (* 54 x3) (* 185 x6) (* 23 x7) 7) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* x0 x0 x3) (* 133 x0 x0) (* 87 x0 x3) (* 177 x0) (* 9 x3) 142) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* x4 x4 x4 x6 x6 x6) (* 55 x4 x4 x4 x6 x6) (* 143 x4 x4 x6 x6 x6) (* 16 x4 x4 x4 x6) (* 58 x4 x4 x6 x6) (* 183 x4 x6 x6 x6) (* 29 x4 x4 x4) (* 178 x4 x4 x6) (* 148 x4 x6 x6) (* 36 x6 x6 x6) (* 138 x4 x4) (* 185 x4 x6) (* 81 x6 x6) (* 32 x4) (* 154 x6) 200) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x0 x6) (* 40 x0) (* 74 x6) 6) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PMul (PMul (PConst 58) (PConst x0)) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PMul (PConst 180) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x1))) (PMul (PMul (PMul (PMul (PConst 116) (PConst x0)) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PMul (PConst 204) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PConst 94) (PConst x0)) (PConst x0)) (PConst x0))) (PMul (PMul (PMul (PConst 101) (PConst x0)) (PConst x0)) (PConst x1))) (PMul (PMul (PMul (PConst 197) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PConst 111) (PConst x1)) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 177) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 6) (PConst x0)) (PConst x1))) (PMul (PMul (PConst 11) (PConst x1)) (PConst x1))) (PMul (PConst 186) (PConst x0))) (PMul (PConst 146) (PConst x1))) (PConst 95)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PConst x4) (PConst 39)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 37) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 135) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 115) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 142) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 35) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 149) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 122) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 83) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 27) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 83) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 117) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 179) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 44) (PConst x3)) (PConst x3)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 22) (PConst x3)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 85) (PConst x6)) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 82) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 151) (PConst x3)) (PConst x3)) (PConst x6))) (PMul (PMul (PMul (PConst 181) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 191) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 118) (PConst x3)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 129) (PConst x3)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 81) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 146) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 131) (PConst x3)) (PConst x6))) (PMul (PMul (PConst 43) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 87) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 5) (PConst x6)) (PConst x7))) (PMul (PConst 54) (PConst x3))) (PMul (PConst 185) (PConst x6))) (PMul (PConst 23) (PConst x7))) (PConst 7)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x0)) (PConst x3)) (PMul (PMul (PConst 133) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 87) (PConst x0)) (PConst x3))) (PMul (PConst 177) (PConst x0))) (PMul (PConst 9) (PConst x3))) (PConst 142)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x4)) (PConst x6)) (PConst x6)) (PConst x6)) (PMul (PMul (PMul (PMul (PMul (PConst 55) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PMul (PConst 143) (PConst x4)) (PConst x4)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 16) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 58) (PConst x4)) (PConst x4)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 183) (PConst x4)) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 29) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 178) (PConst x4)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 148) (PConst x4)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 36) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 138) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 185) (PConst x4)) (PConst x6))) (PMul (PMul (PConst 81) (PConst x6)) (PConst x6))) (PMul (PConst 32) (PConst x4))) (PMul (PConst 154) (PConst x6))) (PConst 200)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x0) (PConst x6)) (PMul (PConst 40) (PConst x0))) (PMul (PConst 74) (PConst x6))) (PConst 6)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
