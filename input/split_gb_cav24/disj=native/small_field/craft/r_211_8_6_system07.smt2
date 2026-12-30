; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system07.smt2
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
(assert (= (mod (- (+ (* x3 x3 x3 x5 x5) (* 196 x3 x3 x3 x5) (* 99 x3 x3 x5 x5) (* 135 x3 x3 x3) (* 203 x3 x3 x5) (* 49 x3 x5 x5) (* 72 x3 x3) (* 109 x3 x5) (* 176 x5 x5) (* 74 x3) (* 103 x5) 128) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* x0 x0 x0) (* 98 x0 x0) (* 197 x0) 188) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* x5 x5 x5) (* 3 x5 x5) (* 107 x5) 82) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* x1 x1 x2 x4) (* 165 x1 x1 x2) (* 116 x1 x1 x4) (* 50 x1 x2 x4) (* 150 x1 x1) (* 21 x1 x2) (* 103 x1 x4) (* 34 x2 x4) (* 115 x1) (* 124 x2) (* 146 x4) 36) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* x1 x1 x1) (* 139 x1 x1) (* 46 x1) 154) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x0 x0 x2 x3 x3) (* 128 x0 x0 x2 x3) (* 62 x0 x0 x3 x3) (* 192 x0 x2 x3 x3) (* 89 x0 x0 x2) (* 129 x0 x0 x3) (* 100 x0 x2 x3) (* 88 x0 x3 x3) (* 109 x2 x3 x3) (* 32 x0 x0) (* 208 x0 x2) (* 81 x0 x3) (* 26 x2 x3) (* 6 x3 x3) (* 25 x0) (* 206 x2) (* 135 x3) 112) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x3)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PMul (PConst 196) (PConst x3)) (PConst x3)) (PConst x3)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst 99) (PConst x3)) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 135) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 203) (PConst x3)) (PConst x3)) (PConst x5))) (PMul (PMul (PMul (PConst 49) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 72) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 109) (PConst x3)) (PConst x5))) (PMul (PMul (PConst 176) (PConst x5)) (PConst x5))) (PMul (PConst 74) (PConst x3))) (PMul (PConst 103) (PConst x5))) (PConst 128)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x0)) (PConst x0)) (PMul (PMul (PConst 98) (PConst x0)) (PConst x0))) (PMul (PConst 197) (PConst x0))) (PConst 188)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x5) (PConst x5)) (PConst x5)) (PMul (PMul (PConst 3) (PConst x5)) (PConst x5))) (PMul (PConst 107) (PConst x5))) (PConst 82)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x2)) (PConst x4)) (PMul (PMul (PMul (PConst 165) (PConst x1)) (PConst x1)) (PConst x2))) (PMul (PMul (PMul (PConst 116) (PConst x1)) (PConst x1)) (PConst x4))) (PMul (PMul (PMul (PConst 50) (PConst x1)) (PConst x2)) (PConst x4))) (PMul (PMul (PConst 150) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 21) (PConst x1)) (PConst x2))) (PMul (PMul (PConst 103) (PConst x1)) (PConst x4))) (PMul (PMul (PConst 34) (PConst x2)) (PConst x4))) (PMul (PConst 115) (PConst x1))) (PMul (PConst 124) (PConst x2))) (PMul (PConst 146) (PConst x4))) (PConst 36)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x1)) (PConst x1)) (PMul (PMul (PConst 139) (PConst x1)) (PConst x1))) (PMul (PConst 46) (PConst x1))) (PConst 154)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x2)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PMul (PConst 128) (PConst x0)) (PConst x0)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PMul (PConst 62) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PMul (PConst 192) (PConst x0)) (PConst x2)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 89) (PConst x0)) (PConst x0)) (PConst x2))) (PMul (PMul (PMul (PConst 129) (PConst x0)) (PConst x0)) (PConst x3))) (PMul (PMul (PMul (PConst 100) (PConst x0)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 88) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 109) (PConst x2)) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 32) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 208) (PConst x0)) (PConst x2))) (PMul (PMul (PConst 81) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 26) (PConst x2)) (PConst x3))) (PMul (PMul (PConst 6) (PConst x3)) (PConst x3))) (PMul (PConst 25) (PConst x0))) (PMul (PConst 206) (PConst x2))) (PMul (PConst 135) (PConst x3))) (PConst 112)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
