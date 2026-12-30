; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system10.smt2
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
(assert (= (mod (- (+ (* x6 x6 x7) (* 131 x6 x6) (* 66 x6 x7) (* 206 x6) (* 164 x7) 173) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* x6 x6) (* 71 x6) 165) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* x0 x4 x4 x4 x7) (* 114 x0 x4 x4 x4) (* 132 x0 x4 x4 x7) (* 140 x4 x4 x4 x7) (* 67 x0 x4 x4) (* 135 x4 x4 x4) (* 34 x0 x4 x7) (* 123 x4 x4 x7) (* 78 x0 x4) (* 96 x4 x4) (* 80 x0 x7) (* 118 x4 x7) (* 47 x0) (* 159 x4) (* 17 x7) 39) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ x5 143) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* x0 x0 x3 x3 x4 x4 x4) (* 96 x0 x0 x3 x3 x4 x4) (* 29 x0 x0 x3 x4 x4 x4) (* 205 x0 x3 x3 x4 x4 x4) (* 74 x0 x0 x3 x3 x4) (* 41 x0 x0 x3 x4 x4) (* 57 x0 x3 x3 x4 x4) (* 141 x0 x0 x4 x4 x4) (* 37 x0 x3 x4 x4 x4) (* 42 x3 x3 x4 x4 x4) (* 158 x0 x0 x3 x3) (* 36 x0 x0 x3 x4) (* 189 x0 x3 x3 x4) (* 32 x0 x0 x4 x4) (* 176 x0 x3 x4 x4) (* 23 x3 x3 x4 x4) (* 209 x0 x4 x4 x4) (* 163 x3 x4 x4 x4) (* 151 x0 x0 x3) (* 107 x0 x3 x3) (* 95 x0 x0 x4) (* 206 x0 x3 x4) (* 154 x3 x3 x4) (* 19 x0 x4 x4) (* 34 x3 x4 x4) (* 14 x4 x4 x4) (* 123 x0 x0) (* 149 x0 x3) (* 95 x3 x3) (* 63 x0 x4) (* 35 x3 x4) (* 78 x4 x4) (* 106 x0) (* 12 x3) (* 192 x4) 102) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x5 x5) (* 129 x5) 33) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x6) (PConst x6)) (PConst x7)) (PMul (PMul (PConst 131) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 66) (PConst x6)) (PConst x7))) (PMul (PConst 206) (PConst x6))) (PMul (PConst 164) (PConst x7))) (PConst 173)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x6) (PConst x6)) (PMul (PConst 71) (PConst x6))) (PConst 165)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7)) (PMul (PMul (PMul (PMul (PConst 114) (PConst x0)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 132) (PConst x0)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 140) (PConst x4)) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 67) (PConst x0)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 135) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 34) (PConst x0)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 123) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 78) (PConst x0)) (PConst x4))) (PMul (PMul (PConst 96) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 80) (PConst x0)) (PConst x7))) (PMul (PMul (PConst 118) (PConst x4)) (PConst x7))) (PMul (PConst 47) (PConst x0))) (PMul (PConst 159) (PConst x4))) (PMul (PConst 17) (PConst x7))) (PConst 39)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PConst x5) (PConst 143)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 96) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 29) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 205) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 74) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 41) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 57) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 141) (PConst x0)) (PConst x0)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 37) (PConst x0)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PMul (PConst 42) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 158) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PMul (PConst 36) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 189) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 32) (PConst x0)) (PConst x0)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 176) (PConst x0)) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 23) (PConst x3)) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 209) (PConst x0)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PMul (PConst 163) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 151) (PConst x0)) (PConst x0)) (PConst x3))) (PMul (PMul (PMul (PConst 107) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 95) (PConst x0)) (PConst x0)) (PConst x4))) (PMul (PMul (PMul (PConst 206) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 154) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 19) (PConst x0)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 34) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 14) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 123) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 149) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 95) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 63) (PConst x0)) (PConst x4))) (PMul (PMul (PConst 35) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 78) (PConst x4)) (PConst x4))) (PMul (PConst 106) (PConst x0))) (PMul (PConst 12) (PConst x3))) (PMul (PConst 192) (PConst x4))) (PConst 102)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x5) (PConst x5)) (PMul (PConst 129) (PConst x5))) (PConst 33)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
