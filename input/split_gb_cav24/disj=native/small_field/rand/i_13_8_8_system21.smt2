; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_13_8_8_system21.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
; field elements are Int constants in [0, p) with p = 13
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
(assert (< x0 13)) ; native 1
(assert (>= x1 0)) ; native 2
(assert (< x1 13)) ; native 3
(assert (>= x2 0)) ; native 4
(assert (< x2 13)) ; native 5
(assert (>= x3 0)) ; native 6
(assert (< x3 13)) ; native 7
(assert (>= x4 0)) ; native 8
(assert (< x4 13)) ; native 9
(assert (>= x5 0)) ; native 10
(assert (< x5 13)) ; native 11
(assert (>= x6 0)) ; native 12
(assert (< x6 13)) ; native 13
(assert (>= x7 0)) ; native 14
(assert (< x7 13)) ; native 15
(assert (= (mod (- (+ (* 12 x2 x3 x6) (* 4 x3 x3 x6) (* 6 x0 x2) (* 11 x3 x3)) 0) 13) 0)) ; native 16
(assert (= (mod (- (+ (* 9 x3 x3 x4) (* 7 x1 x4 x4) (* 7 x0 x2 x7) (* 9 x1 x2 x7) (* 12 x0 x3) 1) 0) 13) 0)) ; native 17
(assert (= (mod (- (+ (* 3 x0 x2 x2) (* 9 x2 x2 x3) (* 3 x1 x4 x7) (* 9 x2 x7 x7) (* 9 x1 x4)) 0) 13) 0)) ; native 18
(assert (= (mod (- (+ (* 12 x2 x3 x4) (* 4 x6 x7) (* 8 x7) 1) 0) 13) 0)) ; native 19
(assert (= (mod (- (+ (* 2 x2 x2 x2) (* 3 x1 x2 x3) (* 3 x2 x3 x5) (* x6 x7 x7) (* x1 x1) 1) 0) 13) 0)) ; native 20
(assert (= (mod (- (+ (* x0 x0 x1) (* 5 x3 x6 x6) (* 11 x6 x7 x7) (* 7 x5 x6) (* 8 x6 x7)) 0) 13) 0)) ; native 21
(assert (= (mod (- (+ (* 12 x4 x4 x5) (* 6 x2 x5 x5) (* 3 x1 x2 x7) (* 11 x4) (* 6 x5) 1) 0) 13) 0)) ; native 22
(assert (= (mod (- (+ (* x3 x4 x5) (* 9 x2 x5 x6) (* 12 x5 x5 x6) (* 3 x4 x7 x7) (* 3 x4 x4)) 0) 13) 0)) ; native 23
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 12) (PConst x2)) (PConst x3)) (PConst x6)) (PMul (PMul (PMul (PConst 4) (PConst x3)) (PConst x3)) (PConst x6))) (PMul (PMul (PConst 6) (PConst x0)) (PConst x2))) (PMul (PMul (PConst 11) (PConst x3)) (PConst x3))) (PConst 0) (PConst 13))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 9) (PConst x3)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 7) (PConst x1)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 7) (PConst x0)) (PConst x2)) (PConst x7))) (PMul (PMul (PMul (PConst 9) (PConst x1)) (PConst x2)) (PConst x7))) (PMul (PMul (PConst 12) (PConst x0)) (PConst x3))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 3) (PConst x0)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 9) (PConst x2)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 3) (PConst x1)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 9) (PConst x2)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 9) (PConst x1)) (PConst x4))) (PConst 0) (PConst 13))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 12) (PConst x2)) (PConst x3)) (PConst x4)) (PMul (PMul (PConst 4) (PConst x6)) (PConst x7))) (PMul (PConst 8) (PConst x7))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 3) (PConst x1)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 3) (PConst x2)) (PConst x3)) (PConst x5))) (PMul (PMul (PConst x6) (PConst x7)) (PConst x7))) (PMul (PConst x1) (PConst x1))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x0)) (PConst x1)) (PMul (PMul (PMul (PConst 5) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 11) (PConst x6)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 7) (PConst x5)) (PConst x6))) (PMul (PMul (PConst 8) (PConst x6)) (PConst x7))) (PConst 0) (PConst 13))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 12) (PConst x4)) (PConst x4)) (PConst x5)) (PMul (PMul (PMul (PConst 6) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 3) (PConst x1)) (PConst x2)) (PConst x7))) (PMul (PConst 11) (PConst x4))) (PMul (PConst 6) (PConst x5))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x3) (PConst x4)) (PConst x5)) (PMul (PMul (PMul (PConst 9) (PConst x2)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 12) (PConst x5)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 3) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 3) (PConst x4)) (PConst x4))) (PConst 0) (PConst 13))) ; poly 23
(check-sat)
(exit)
