; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_16_8_system03.smt2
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
(assert (= (mod (- (+ x4 179) 0) 211) 0)) ; native 32
(assert (= (mod (- (+ (* x12 x12) (* 46 x12) 167) 0) 211) 0)) ; native 33
(assert (= (mod (- (+ (* x7 x7) (* 142 x7) 109) 0) 211) 0)) ; native 34
(assert (= (mod (- (+ (* x2 x2 x10 x11) (* 186 x2 x2 x10) (* 66 x2 x2 x11) (* 18 x2 x10 x11) (* 38 x2 x2) (* 183 x2 x10) (* 133 x2 x11) (* 210 x10 x11) (* 51 x2) (* 25 x10) (* 145 x11) 173) 0) 211) 0)) ; native 35
(assert (= (mod (- (+ (* x14 x14) (* 66 x14) 76) 0) 211) 0)) ; native 36
(assert (= (mod (- (+ (* x3 x3 x3 x9 x9 x9 x10 x10) (* 39 x3 x3 x3 x9 x9 x9 x10) (* 105 x3 x3 x3 x9 x9 x10 x10) (* 7 x3 x3 x9 x9 x9 x10 x10) (* 109 x3 x3 x3 x9 x9 x9) (* 86 x3 x3 x3 x9 x9 x10) (* 62 x3 x3 x9 x9 x9 x10) (* 175 x3 x3 x3 x9 x10 x10) (* 102 x3 x3 x9 x9 x10 x10) (* 34 x3 x9 x9 x9 x10 x10) (* 51 x3 x3 x3 x9 x9) (* 130 x3 x3 x9 x9 x9) (* 73 x3 x3 x3 x9 x10) (* 180 x3 x3 x9 x9 x10) (* 60 x3 x9 x9 x9 x10) (* 135 x3 x3 x3 x10 x10) (* 170 x3 x3 x9 x10 x10) (* 194 x3 x9 x9 x10 x10) (* 125 x9 x9 x9 x10 x10) (* 85 x3 x3 x3 x9) (* 146 x3 x3 x9 x9) (* 119 x3 x9 x9 x9) (* 201 x3 x3 x3 x10) (* 89 x3 x3 x9 x10) (* 181 x3 x9 x9 x10) (* 22 x9 x9 x9 x10) (* 101 x3 x3 x10 x10) (* 42 x3 x9 x10 x10) (* 43 x9 x9 x10 x10) (* 156 x3 x3 x3) (* 173 x3 x3 x9) (* 46 x3 x9 x9) (* 121 x9 x9 x9) (* 141 x3 x3 x10) (* 161 x3 x9 x10) (* 200 x9 x9 x10) (* 159 x3 x10 x10) (* 142 x9 x10 x10) (* 37 x3 x3) (* 147 x3 x9) (* 45 x9 x9) (* 82 x3 x10) (* 52 x9 x10) (* 206 x10 x10) (* 29 x3) (* 75 x9) (* 16 x10) 88) 0) 211) 0)) ; native 37
(assert (= (mod (- (+ x7 179) 0) 211) 0)) ; native 38
(assert (= (mod (- (+ (* x2 x2) (* 4 x2) 19) 0) 211) 0)) ; native 39
; algebraic part
(assert (eqmodP1 (PAdd (PConst x4) (PConst 179)) (PConst 0) (PConst 211))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x12) (PConst x12)) (PMul (PConst 46) (PConst x12))) (PConst 167)) (PConst 0) (PConst 211))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x7) (PConst x7)) (PMul (PConst 142) (PConst x7))) (PConst 109)) (PConst 0) (PConst 211))) ; poly 34
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x10)) (PConst x11)) (PMul (PMul (PMul (PConst 186) (PConst x2)) (PConst x2)) (PConst x10))) (PMul (PMul (PMul (PConst 66) (PConst x2)) (PConst x2)) (PConst x11))) (PMul (PMul (PMul (PConst 18) (PConst x2)) (PConst x10)) (PConst x11))) (PMul (PMul (PConst 38) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 183) (PConst x2)) (PConst x10))) (PMul (PMul (PConst 133) (PConst x2)) (PConst x11))) (PMul (PMul (PConst 210) (PConst x10)) (PConst x11))) (PMul (PConst 51) (PConst x2))) (PMul (PConst 25) (PConst x10))) (PMul (PConst 145) (PConst x11))) (PConst 173)) (PConst 0) (PConst 211))) ; poly 35
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x14) (PConst x14)) (PMul (PConst 66) (PConst x14))) (PConst 76)) (PConst 0) (PConst 211))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 39) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 105) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 109) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 86) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 62) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 175) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 102) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 34) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 51) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 130) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 73) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 180) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 60) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 135) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 170) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 194) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PMul (PConst 125) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 85) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 146) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 119) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 201) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 89) (PConst x3)) (PConst x3)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 181) (PConst x3)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 22) (PConst x9)) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 101) (PConst x3)) (PConst x3)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 42) (PConst x3)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 43) (PConst x9)) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 156) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 173) (PConst x3)) (PConst x3)) (PConst x9))) (PMul (PMul (PMul (PConst 46) (PConst x3)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 121) (PConst x9)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 141) (PConst x3)) (PConst x3)) (PConst x10))) (PMul (PMul (PMul (PConst 161) (PConst x3)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PConst 200) (PConst x9)) (PConst x9)) (PConst x10))) (PMul (PMul (PMul (PConst 159) (PConst x3)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 142) (PConst x9)) (PConst x10)) (PConst x10))) (PMul (PMul (PConst 37) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 147) (PConst x3)) (PConst x9))) (PMul (PMul (PConst 45) (PConst x9)) (PConst x9))) (PMul (PMul (PConst 82) (PConst x3)) (PConst x10))) (PMul (PMul (PConst 52) (PConst x9)) (PConst x10))) (PMul (PMul (PConst 206) (PConst x10)) (PConst x10))) (PMul (PConst 29) (PConst x3))) (PMul (PConst 75) (PConst x9))) (PMul (PConst 16) (PConst x10))) (PConst 88)) (PConst 0) (PConst 211))) ; poly 37
(assert (eqmodP1 (PAdd (PConst x7) (PConst 179)) (PConst 0) (PConst 211))) ; poly 38
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x2) (PConst x2)) (PMul (PConst 4) (PConst x2))) (PConst 19)) (PConst 0) (PConst 211))) ; poly 39
(check-sat)
(exit)
