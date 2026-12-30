; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system17.smt2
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
(assert (= (mod (- (+ x4 33) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* x3 x3 x4 x4 x4 x7 x7 x7) (* 57 x3 x3 x4 x4 x4 x7 x7) (* 91 x3 x3 x4 x4 x7 x7 x7) (* 94 x3 x4 x4 x4 x7 x7 x7) (* 113 x3 x3 x4 x4 x4 x7) (* 123 x3 x3 x4 x4 x7 x7) (* 83 x3 x4 x4 x4 x7 x7) (* 32 x3 x3 x4 x7 x7 x7) (* 114 x3 x4 x4 x7 x7 x7) (* 125 x4 x4 x4 x7 x7 x7) (* 28 x3 x3 x4 x4 x4) (* 155 x3 x3 x4 x4 x7) (* 72 x3 x4 x4 x4 x7) (* 136 x3 x3 x4 x7 x7) (* 168 x3 x4 x4 x7 x7) (* 162 x4 x4 x4 x7 x7) (* 126 x3 x3 x7 x7 x7) (* 54 x3 x4 x7 x7 x7) (* 192 x4 x4 x7 x7 x7) (* 16 x3 x3 x4 x4) (* 100 x3 x4 x4 x4) (* 29 x3 x3 x4 x7) (* 11 x3 x4 x4 x7) (* 199 x4 x4 x4 x7) (* 8 x3 x3 x7 x7) (* 124 x3 x4 x7 x7) (* 183 x4 x4 x7 x7) (* 28 x3 x7 x7 x7) (* 202 x4 x7 x7 x7) (* 52 x3 x3 x4) (* 27 x3 x4 x4) (* 124 x4 x4 x4) (* 101 x3 x3 x7) (* 194 x3 x4 x7) (* 174 x4 x4 x7) (* 119 x3 x7 x7) (* 120 x4 x7 x7) (* 136 x7 x7 x7) (* 152 x3 x3) (* 35 x3 x4) (* 101 x4 x4) (* 210 x3 x7) (* 38 x4 x7) (* 156 x7 x7) (* 151 x3) (* 170 x4) (* 176 x7) 10) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* x5 x5 x5) (* 210 x5 x5) (* 167 x5) 188) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* x3 x3 x3 x4) (* 124 x3 x3 x3) (* 115 x3 x3 x4) (* 123 x3 x3) (* 139 x3 x4) (* 145 x3) (* 19 x4) 35) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* x3 x3) (* 124 x3) 199) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x2 x2 x3 x5) (* 124 x2 x2 x3) (* 110 x2 x2 x5) (* 56 x2 x3 x5) (* 136 x2 x2) (* 192 x2 x3) (* 41 x2 x5) (* 127 x3 x5) (* 20 x2) (* 134 x3) (* 44 x5) 181) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PConst x4) (PConst 33)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 57) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 91) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 94) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 113) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 123) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 83) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 32) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 114) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 125) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 28) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 155) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 72) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 136) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 168) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 162) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 126) (PConst x3)) (PConst x3)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 54) (PConst x3)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PMul (PConst 192) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 16) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 100) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 29) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 199) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 8) (PConst x3)) (PConst x3)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 124) (PConst x3)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 183) (PConst x4)) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 28) (PConst x3)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 202) (PConst x4)) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 52) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 27) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 124) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 101) (PConst x3)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 194) (PConst x3)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 174) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 119) (PConst x3)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 120) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 136) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 152) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 35) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 101) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 210) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 38) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 156) (PConst x7)) (PConst x7))) (PMul (PConst 151) (PConst x3))) (PMul (PConst 170) (PConst x4))) (PMul (PConst 176) (PConst x7))) (PConst 10)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x5) (PConst x5)) (PConst x5)) (PMul (PMul (PConst 210) (PConst x5)) (PConst x5))) (PMul (PConst 167) (PConst x5))) (PConst 188)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 124) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 115) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 123) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 139) (PConst x3)) (PConst x4))) (PMul (PConst 145) (PConst x3))) (PMul (PConst 19) (PConst x4))) (PConst 35)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x3) (PConst x3)) (PMul (PConst 124) (PConst x3))) (PConst 199)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 124) (PConst x2)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 110) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 56) (PConst x2)) (PConst x3)) (PConst x5))) (PMul (PMul (PConst 136) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 192) (PConst x2)) (PConst x3))) (PMul (PMul (PConst 41) (PConst x2)) (PConst x5))) (PMul (PMul (PConst 127) (PConst x3)) (PConst x5))) (PMul (PConst 20) (PConst x2))) (PMul (PConst 134) (PConst x3))) (PMul (PConst 44) (PConst x5))) (PConst 181)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
