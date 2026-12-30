; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_4_system13.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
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
(assert (= (mod (- (+ (* 178 x0 x3 x3) (* 95 x0 x3 x4) (* 153 x3 x3 x4) (* 28 x0 x5 x6) (* 88 x3 x5 x6)) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 159 x2 x2 x2) (* 134 x1 x5 x5) (* 9 x4 x4 x6) (* 111 x3 x6 x6) (* 143 x0) 133) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 144 x0 x2 x3) (* 43 x1 x3 x4) (* 25 x3 x4 x7) (* 203 x3 x3) (* 142 x1 x5)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 78 x3 x3 x6) (* 122 x1 x6 x7) (* 187 x0 x1) (* 138 x1 x6) (* 4 x4 x6)) 0) 211) 0)) ; native 19
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 178) (PConst x0)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 95) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 153) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 28) (PConst x0)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 88) (PConst x3)) (PConst x5)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 159) (PConst x2)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 134) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 111) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PConst 143) (PConst x0))) (PConst 133)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 144) (PConst x0)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 43) (PConst x1)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 25) (PConst x3)) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 203) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 142) (PConst x1)) (PConst x5))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 78) (PConst x3)) (PConst x3)) (PConst x6)) (PMul (PMul (PMul (PConst 122) (PConst x1)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 187) (PConst x0)) (PConst x1))) (PMul (PMul (PConst 138) (PConst x1)) (PConst x6))) (PMul (PMul (PConst 4) (PConst x4)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 19
(check-sat)
(exit)
