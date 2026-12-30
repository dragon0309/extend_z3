; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system04.smt2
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
(assert (= (mod (- (+ (* x3 x3 x3) (* 5 x3 x3) (* 184 x3) 146) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* x0 x4 x5 x5) (* 124 x0 x4 x5) (* 61 x0 x5 x5) (* 187 x4 x5 x5) (* 54 x0 x4) (* 179 x0 x5) (* 189 x4 x5) (* 13 x5 x5) (* 129 x0) (* 181 x4) (* 135 x5) 69) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* x1 x3) (* 165 x1) (* 71 x3) 110) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* x0 x1 x1 x5) (* 171 x0 x1 x1) (* 40 x0 x1 x5) (* 61 x1 x1 x5) (* 88 x0 x1) (* 92 x1 x1) (* 26 x0 x5) (* 119 x1 x5) (* 15 x0) (* 93 x1) (* 109 x5) 71) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ x1 133) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x0 x0 x0) (* 99 x0 x0) (* 139 x0) 113) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x3) (PConst x3)) (PConst x3)) (PMul (PMul (PConst 5) (PConst x3)) (PConst x3))) (PMul (PConst 184) (PConst x3))) (PConst 146)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x0) (PConst x4)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PConst 124) (PConst x0)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 61) (PConst x0)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 187) (PConst x4)) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 54) (PConst x0)) (PConst x4))) (PMul (PMul (PConst 179) (PConst x0)) (PConst x5))) (PMul (PMul (PConst 189) (PConst x4)) (PConst x5))) (PMul (PMul (PConst 13) (PConst x5)) (PConst x5))) (PMul (PConst 129) (PConst x0))) (PMul (PConst 181) (PConst x4))) (PMul (PConst 135) (PConst x5))) (PConst 69)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x1) (PConst x3)) (PMul (PConst 165) (PConst x1))) (PMul (PConst 71) (PConst x3))) (PConst 110)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x0) (PConst x1)) (PConst x1)) (PConst x5)) (PMul (PMul (PMul (PConst 171) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PConst 40) (PConst x0)) (PConst x1)) (PConst x5))) (PMul (PMul (PMul (PConst 61) (PConst x1)) (PConst x1)) (PConst x5))) (PMul (PMul (PConst 88) (PConst x0)) (PConst x1))) (PMul (PMul (PConst 92) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 26) (PConst x0)) (PConst x5))) (PMul (PMul (PConst 119) (PConst x1)) (PConst x5))) (PMul (PConst 15) (PConst x0))) (PMul (PConst 93) (PConst x1))) (PMul (PConst 109) (PConst x5))) (PConst 71)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PConst x1) (PConst 133)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x0)) (PConst x0)) (PMul (PMul (PConst 99) (PConst x0)) (PConst x0))) (PMul (PConst 139) (PConst x0))) (PConst 113)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
