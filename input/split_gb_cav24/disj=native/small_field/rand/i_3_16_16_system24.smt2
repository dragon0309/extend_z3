; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_3_16_16_system24.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 0/0/0/0 other 32/0/32/0; selectors 0
; field elements are Int constants in [0, p) with p = 3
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
(assert (< x0 3)) ; native 1
(assert (>= x1 0)) ; native 2
(assert (< x1 3)) ; native 3
(assert (>= x2 0)) ; native 4
(assert (< x2 3)) ; native 5
(assert (>= x3 0)) ; native 6
(assert (< x3 3)) ; native 7
(assert (>= x4 0)) ; native 8
(assert (< x4 3)) ; native 9
(assert (>= x5 0)) ; native 10
(assert (< x5 3)) ; native 11
(assert (>= x6 0)) ; native 12
(assert (< x6 3)) ; native 13
(assert (>= x7 0)) ; native 14
(assert (< x7 3)) ; native 15
(assert (>= x8 0)) ; native 16
(assert (< x8 3)) ; native 17
(assert (>= x9 0)) ; native 18
(assert (< x9 3)) ; native 19
(assert (>= x10 0)) ; native 20
(assert (< x10 3)) ; native 21
(assert (>= x11 0)) ; native 22
(assert (< x11 3)) ; native 23
(assert (>= x12 0)) ; native 24
(assert (< x12 3)) ; native 25
(assert (>= x13 0)) ; native 26
(assert (< x13 3)) ; native 27
(assert (>= x14 0)) ; native 28
(assert (< x14 3)) ; native 29
(assert (>= x15 0)) ; native 30
(assert (< x15 3)) ; native 31
(assert (= (mod (- (+ (* 2 x10 x11 x11) (* x2 x10 x12) (* 2 x11 x12) (* 2 x11 x15)) 0) 3) 0)) ; native 32
(assert (= (mod (- (+ (* x0 x5 x9) (* x1 x8 x11) (* x0 x13 x14) (* x5 x13 x15) (* x0 x1)) 0) 3) 0)) ; native 33
(assert (= (mod (- (+ (* x8 x8 x8) (* 2 x9 x11 x11) (* 2 x10)) 0) 3) 0)) ; native 34
(assert (= (mod (- (* 2 x0 x2 x2) 0) 3) 0)) ; native 35
(assert (= (mod (- (+ (* 2 x1 x1 x13) (* x3 x7 x13)) 0) 3) 0)) ; native 36
(assert (= (mod (- (+ (* 2 x2 x4 x4) (* 2 x5 x6 x7) (* x9 x9 x14) (* x1 x10 x15)) 0) 3) 0)) ; native 37
(assert (= (mod (- (+ (* x4 x8 x9) (* x8 x9 x12) (* 2 x12 x12 x13)) 0) 3) 0)) ; native 38
(assert (= (mod (- (+ (* 2 x0 x3 x5) (* x0 x0 x9) (* 2 x12 x12 x15) (* x2 x15)) 0) 3) 0)) ; native 39
(assert (= (mod (- (+ (* 2 x1 x3 x7) (* 2 x7 x7 x10) (* 2 x5 x10 x10) (* 2 x8 x8 x15) (* 2 x6)) 0) 3) 0)) ; native 40
(assert (= (mod (- (+ (* 2 x1 x1 x3) (* x0 x3 x12) (* 2 x12 x13 x14) (* x4 x4 x15) (* x1 x2)) 0) 3) 0)) ; native 41
(assert (= (mod (- (+ (* x1 x7 x12) (* x9 x12 x12) (* x6 x12 x14) (* 2 x5 x8) x6) 0) 3) 0)) ; native 42
(assert (= (mod (- (+ (* 2 x0 x6 x9) (* x0 x3 x15) (* x0 x7 x15) (* x5 x9 x15) (* 2 x11 x14)) 0) 3) 0)) ; native 43
(assert (= (mod (- (+ (* x0 x0 x4) (* x3 x4 x4) (* x1 x6 x6) (* 2 x2 x2) 1) 0) 3) 0)) ; native 44
(assert (= (mod (- (+ (* x3 x5 x11) (* 2 x2 x5 x12) (* x7 x8 x13) (* x5 x9 x13) (* x10 x12)) 0) 3) 0)) ; native 45
(assert (= (mod (- (+ (* 2 x2 x2 x2) (* 2 x1 x7 x8) (* 2 x0 x9 x15) (* 2 x1 x10 x15) (* x0 x10) 2) 0) 3) 0)) ; native 46
(assert (= (mod (- (+ (* x2 x8 x10) (* 2 x3 x4 x12) (* 2 x3 x5 x14) (* x10 x15)) 0) 3) 0)) ; native 47
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x11)) (PConst x11)) (PMul (PMul (PConst x2) (PConst x10)) (PConst x12))) (PMul (PMul (PConst 2) (PConst x11)) (PConst x12))) (PMul (PMul (PConst 2) (PConst x11)) (PConst x15))) (PConst 0) (PConst 3))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x5)) (PConst x9)) (PMul (PMul (PConst x1) (PConst x8)) (PConst x11))) (PMul (PMul (PConst x0) (PConst x13)) (PConst x14))) (PMul (PMul (PConst x5) (PConst x13)) (PConst x15))) (PMul (PConst x0) (PConst x1))) (PConst 0) (PConst 3))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PMul (PMul (PConst x8) (PConst x8)) (PConst x8)) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x11)) (PConst x11))) (PMul (PConst 2) (PConst x10))) (PConst 0) (PConst 3))) ; poly 34
(assert (eqmodP1 (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x2)) (PConst x2)) (PConst 0) (PConst 3))) ; poly 35
(assert (eqmodP1 (PAdd (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x13)) (PMul (PMul (PConst x3) (PConst x7)) (PConst x13))) (PConst 0) (PConst 3))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst x9) (PConst x9)) (PConst x14))) (PMul (PMul (PConst x1) (PConst x10)) (PConst x15))) (PConst 0) (PConst 3))) ; poly 37
(assert (eqmodP1 (PAdd (PAdd (PMul (PMul (PConst x4) (PConst x8)) (PConst x9)) (PMul (PMul (PConst x8) (PConst x9)) (PConst x12))) (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x13))) (PConst 0) (PConst 3))) ; poly 38
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x3)) (PConst x5)) (PMul (PMul (PConst x0) (PConst x0)) (PConst x9))) (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x15))) (PMul (PConst x2) (PConst x15))) (PConst 0) (PConst 3))) ; poly 39
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x3)) (PConst x7)) (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x15))) (PMul (PConst 2) (PConst x6))) (PConst 0) (PConst 3))) ; poly 40
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x3)) (PMul (PMul (PConst x0) (PConst x3)) (PConst x12))) (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x13)) (PConst x14))) (PMul (PMul (PConst x4) (PConst x4)) (PConst x15))) (PMul (PConst x1) (PConst x2))) (PConst 0) (PConst 3))) ; poly 41
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x7)) (PConst x12)) (PMul (PMul (PConst x9) (PConst x12)) (PConst x12))) (PMul (PMul (PConst x6) (PConst x12)) (PConst x14))) (PMul (PMul (PConst 2) (PConst x5)) (PConst x8))) (PConst x6)) (PConst 0) (PConst 3))) ; poly 42
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x6)) (PConst x9)) (PMul (PMul (PConst x0) (PConst x3)) (PConst x15))) (PMul (PMul (PConst x0) (PConst x7)) (PConst x15))) (PMul (PMul (PConst x5) (PConst x9)) (PConst x15))) (PMul (PMul (PConst 2) (PConst x11)) (PConst x14))) (PConst 0) (PConst 3))) ; poly 43
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x0)) (PConst x4)) (PMul (PMul (PConst x3) (PConst x4)) (PConst x4))) (PMul (PMul (PConst x1) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 2) (PConst x2)) (PConst x2))) (PConst 1)) (PConst 0) (PConst 3))) ; poly 44
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x3) (PConst x5)) (PConst x11)) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x5)) (PConst x12))) (PMul (PMul (PConst x7) (PConst x8)) (PConst x13))) (PMul (PMul (PConst x5) (PConst x9)) (PConst x13))) (PMul (PConst x10) (PConst x12))) (PConst 0) (PConst 3))) ; poly 45
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x7)) (PConst x8))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x9)) (PConst x15))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x10)) (PConst x15))) (PMul (PConst x0) (PConst x10))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 46
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x2) (PConst x8)) (PConst x10)) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x4)) (PConst x12))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x5)) (PConst x14))) (PMul (PConst x10) (PConst x15))) (PConst 0) (PConst 3))) ; poly 47
(check-sat)
(exit)
