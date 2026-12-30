; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_16_system18.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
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
(assert (= (mod (- (+ (* 59 x2 x2 x7) (* 46 x0 x5 x7) (* 64 x1 x1) (* 84 x2 x5) (* 85 x7) 25) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 194 x1 x2 x3) (* 131 x0 x2 x6) (* 125 x5 x5 x7) (* 166 x6 x7 x7) (* 170 x0 x6) 74) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 174 x2 x2 x5) (* 108 x5 x5 x5) (* 195 x1 x3 x6) (* 86 x4 x6) (* 179 x1)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 44 x3 x3 x4) (* 104 x3 x5 x5) (* 94 x0 x1 x6) (* 82 x3 x6) (* 180 x3) 13) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* 184 x4 x4 x6) (* 112 x4 x4 x7) (* 181 x0 x1) (* 135 x4 x6) (* 204 x3 x7)) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* 31 x0 x2 x3) (* 95 x1 x3 x3) (* 190 x3 x4 x4) (* 35 x4 x5 x7) (* 125 x4 x7 x7)) 0) 211) 0)) ; native 21
(assert (= (mod (- (+ (* 134 x0 x1 x1) (* 192 x3 x5 x5) (* 61 x4 x4 x7) (* 209 x4) (* 22 x5) 12) 0) 211) 0)) ; native 22
(assert (= (mod (- (+ (* 33 x1 x2 x2) (* 143 x2 x2 x5) (* 27 x3 x6 x6) (* 74 x0 x7) (* 93 x2 x7)) 0) 211) 0)) ; native 23
(assert (= (mod (- (+ (* 59 x2 x5 x5) (* 163 x3 x6 x6) (* 56 x1 x1 x7) (* 78 x1 x7 x7) (* 29 x0 x6)) 0) 211) 0)) ; native 24
(assert (= (mod (- (+ (* 48 x3 x3 x3) (* 160 x0 x1 x5) (* 134 x1 x2 x6) (* 171 x6 x6 x7) (* 45 x2 x3) 87) 0) 211) 0)) ; native 25
(assert (= (mod (- (+ (* 139 x0 x0 x2) (* 181 x0 x2 x6) (* 24 x4 x5 x7) (* 40 x1 x6 x7) (* 165 x4)) 0) 211) 0)) ; native 26
(assert (= (mod (- (+ (* 46 x0 x0 x7) (* 33 x0 x1 x7) (* 18 x0 x6 x7) (* 17 x2 x7 x7) (* 91 x0 x0)) 0) 211) 0)) ; native 27
(assert (= (mod (- (+ (* 142 x3 x6 x6) (* 65 x4 x4 x7) (* 26 x5 x5 x7) (* 172 x0 x0) (* 169 x4 x6) 12) 0) 211) 0)) ; native 28
(assert (= (mod (- (+ (* 111 x1 x1 x2) (* 70 x1 x2 x4) (* 183 x0 x3 x4) (* 20 x1 x3 x4) (* 55 x5 x7 x7)) 0) 211) 0)) ; native 29
(assert (= (mod (- (+ (* 16 x2 x4 x7) (* 155 x2 x5 x7) (* 158 x0 x0) (* 205 x0 x6) (* 153 x1) 14) 0) 211) 0)) ; native 30
(assert (= (mod (- (+ (* 60 x0 x4 x4) (* 114 x0 x5 x5) (* 162 x0 x1 x6) (* 35 x3 x3 x7) (* 178 x2 x6) 87) 0) 211) 0)) ; native 31
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 59) (PConst x2)) (PConst x2)) (PConst x7)) (PMul (PMul (PMul (PConst 46) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 64) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 84) (PConst x2)) (PConst x5))) (PMul (PConst 85) (PConst x7))) (PConst 25)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 194) (PConst x1)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 131) (PConst x0)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 125) (PConst x5)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 166) (PConst x6)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 170) (PConst x0)) (PConst x6))) (PConst 74)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 174) (PConst x2)) (PConst x2)) (PConst x5)) (PMul (PMul (PMul (PConst 108) (PConst x5)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 195) (PConst x1)) (PConst x3)) (PConst x6))) (PMul (PMul (PConst 86) (PConst x4)) (PConst x6))) (PMul (PConst 179) (PConst x1))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 44) (PConst x3)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 104) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 94) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PConst 82) (PConst x3)) (PConst x6))) (PMul (PConst 180) (PConst x3))) (PConst 13)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 184) (PConst x4)) (PConst x4)) (PConst x6)) (PMul (PMul (PMul (PConst 112) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 181) (PConst x0)) (PConst x1))) (PMul (PMul (PConst 135) (PConst x4)) (PConst x6))) (PMul (PMul (PConst 204) (PConst x3)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 31) (PConst x0)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 95) (PConst x1)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 190) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 35) (PConst x4)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 125) (PConst x4)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 134) (PConst x0)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PConst 192) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 61) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PConst 209) (PConst x4))) (PMul (PConst 22) (PConst x5))) (PConst 12)) (PConst 0) (PConst 211))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 33) (PConst x1)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 143) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 27) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 74) (PConst x0)) (PConst x7))) (PMul (PMul (PConst 93) (PConst x2)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 23
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 59) (PConst x2)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PConst 163) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 56) (PConst x1)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 78) (PConst x1)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 29) (PConst x0)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 24
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 48) (PConst x3)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 160) (PConst x0)) (PConst x1)) (PConst x5))) (PMul (PMul (PMul (PConst 134) (PConst x1)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 171) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 45) (PConst x2)) (PConst x3))) (PConst 87)) (PConst 0) (PConst 211))) ; poly 25
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 139) (PConst x0)) (PConst x0)) (PConst x2)) (PMul (PMul (PMul (PConst 181) (PConst x0)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 24) (PConst x4)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 40) (PConst x1)) (PConst x6)) (PConst x7))) (PMul (PConst 165) (PConst x4))) (PConst 0) (PConst 211))) ; poly 26
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 46) (PConst x0)) (PConst x0)) (PConst x7)) (PMul (PMul (PMul (PConst 33) (PConst x0)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 18) (PConst x0)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 17) (PConst x2)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 91) (PConst x0)) (PConst x0))) (PConst 0) (PConst 211))) ; poly 27
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 142) (PConst x3)) (PConst x6)) (PConst x6)) (PMul (PMul (PMul (PConst 65) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 26) (PConst x5)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 172) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 169) (PConst x4)) (PConst x6))) (PConst 12)) (PConst 0) (PConst 211))) ; poly 28
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 111) (PConst x1)) (PConst x1)) (PConst x2)) (PMul (PMul (PMul (PConst 70) (PConst x1)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 183) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 20) (PConst x1)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 55) (PConst x5)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 29
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 16) (PConst x2)) (PConst x4)) (PConst x7)) (PMul (PMul (PMul (PConst 155) (PConst x2)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 158) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 205) (PConst x0)) (PConst x6))) (PMul (PConst 153) (PConst x1))) (PConst 14)) (PConst 0) (PConst 211))) ; poly 30
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 60) (PConst x0)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 114) (PConst x0)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 162) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 35) (PConst x3)) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 178) (PConst x2)) (PConst x6))) (PConst 87)) (PConst 0) (PConst 211))) ; poly 31
(check-sat)
(exit)
