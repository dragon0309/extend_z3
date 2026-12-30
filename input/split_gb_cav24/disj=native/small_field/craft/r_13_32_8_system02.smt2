; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_13_32_8_system02.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 0/0/0/0 other 64/0/64/0; selectors 0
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
(declare-fun x8 () Int)
(declare-fun x9 () Int)
(declare-fun x10 () Int)
(declare-fun x11 () Int)
(declare-fun x12 () Int)
(declare-fun x13 () Int)
(declare-fun x14 () Int)
(declare-fun x15 () Int)
(declare-fun x16 () Int)
(declare-fun x17 () Int)
(declare-fun x18 () Int)
(declare-fun x19 () Int)
(declare-fun x20 () Int)
(declare-fun x21 () Int)
(declare-fun x22 () Int)
(declare-fun x23 () Int)
(declare-fun x24 () Int)
(declare-fun x25 () Int)
(declare-fun x26 () Int)
(declare-fun x27 () Int)
(declare-fun x28 () Int)
(declare-fun x29 () Int)
(declare-fun x30 () Int)
(declare-fun x31 () Int)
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
(assert (>= x8 0)) ; native 16
(assert (< x8 13)) ; native 17
(assert (>= x9 0)) ; native 18
(assert (< x9 13)) ; native 19
(assert (>= x10 0)) ; native 20
(assert (< x10 13)) ; native 21
(assert (>= x11 0)) ; native 22
(assert (< x11 13)) ; native 23
(assert (>= x12 0)) ; native 24
(assert (< x12 13)) ; native 25
(assert (>= x13 0)) ; native 26
(assert (< x13 13)) ; native 27
(assert (>= x14 0)) ; native 28
(assert (< x14 13)) ; native 29
(assert (>= x15 0)) ; native 30
(assert (< x15 13)) ; native 31
(assert (>= x16 0)) ; native 32
(assert (< x16 13)) ; native 33
(assert (>= x17 0)) ; native 34
(assert (< x17 13)) ; native 35
(assert (>= x18 0)) ; native 36
(assert (< x18 13)) ; native 37
(assert (>= x19 0)) ; native 38
(assert (< x19 13)) ; native 39
(assert (>= x20 0)) ; native 40
(assert (< x20 13)) ; native 41
(assert (>= x21 0)) ; native 42
(assert (< x21 13)) ; native 43
(assert (>= x22 0)) ; native 44
(assert (< x22 13)) ; native 45
(assert (>= x23 0)) ; native 46
(assert (< x23 13)) ; native 47
(assert (>= x24 0)) ; native 48
(assert (< x24 13)) ; native 49
(assert (>= x25 0)) ; native 50
(assert (< x25 13)) ; native 51
(assert (>= x26 0)) ; native 52
(assert (< x26 13)) ; native 53
(assert (>= x27 0)) ; native 54
(assert (< x27 13)) ; native 55
(assert (>= x28 0)) ; native 56
(assert (< x28 13)) ; native 57
(assert (>= x29 0)) ; native 58
(assert (< x29 13)) ; native 59
(assert (>= x30 0)) ; native 60
(assert (< x30 13)) ; native 61
(assert (>= x31 0)) ; native 62
(assert (< x31 13)) ; native 63
(assert (= (mod (- (+ x0 7) 0) 13) 0)) ; native 64
(assert (= (mod (- (+ (* x12 x25) (* 7 x25)) 0) 13) 0)) ; native 65
(assert (= (mod (- (+ (* x7 x7 x15) (* 3 x7 x7) (* 8 x7 x15) (* 11 x7)) 0) 13) 0)) ; native 66
(assert (= (mod (- (+ (* x1 x16 x16) (* 5 x1 x16) (* x16 x16) (* 7 x1) (* 5 x16) 7) 0) 13) 0)) ; native 67
(assert (= (mod (- (+ (* x15 x15 x17 x17 x26) (* 6 x15 x15 x17 x26) (* 6 x15 x17 x17 x26) (* 10 x15 x15 x26) (* 10 x15 x17 x26) (* 8 x15 x26)) 0) 13) 0)) ; native 68
(assert (= (mod (- (+ (* x28 x28) (* 6 x28)) 0) 13) 0)) ; native 69
(assert (= (mod (- (+ (* x11 x11 x11 x23 x23) (* 7 x11 x11 x11 x23) (* 4 x11 x11 x23 x23) (* 6 x11 x11 x11) (* 2 x11 x11 x23) (* 6 x11 x23 x23) (* 11 x11 x11) (* 3 x11 x23) (* 4 x23 x23) (* 10 x11) (* 2 x23) 11) 0) 13) 0)) ; native 70
(assert (= (mod (- (+ (* x4 x19 x19 x26 x26 x26) (* 9 x4 x19 x26 x26 x26) (* 3 x19 x19 x26 x26 x26) (* 5 x4 x26 x26 x26) (* x19 x26 x26 x26) (* 8 x4 x19 x19) (* 2 x26 x26 x26) (* 7 x4 x19) (* 11 x19 x19) x4 (* 8 x19) 3) 0) 13) 0)) ; native 71
; algebraic part
(assert (eqmodP1 (PAdd (PConst x0) (PConst 7)) (PConst 0) (PConst 13))) ; poly 64
(assert (eqmodP1 (PAdd (PMul (PConst x12) (PConst x25)) (PMul (PConst 7) (PConst x25))) (PConst 0) (PConst 13))) ; poly 65
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x7) (PConst x7)) (PConst x15)) (PMul (PMul (PConst 3) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 8) (PConst x7)) (PConst x15))) (PMul (PConst 11) (PConst x7))) (PConst 0) (PConst 13))) ; poly 66
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x16)) (PConst x16)) (PMul (PMul (PConst 5) (PConst x1)) (PConst x16))) (PMul (PConst x16) (PConst x16))) (PMul (PConst 7) (PConst x1))) (PMul (PConst 5) (PConst x16))) (PConst 7)) (PConst 0) (PConst 13))) ; poly 67
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x15) (PConst x15)) (PConst x17)) (PConst x17)) (PConst x26)) (PMul (PMul (PMul (PMul (PConst 6) (PConst x15)) (PConst x15)) (PConst x17)) (PConst x26))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x15)) (PConst x17)) (PConst x17)) (PConst x26))) (PMul (PMul (PMul (PConst 10) (PConst x15)) (PConst x15)) (PConst x26))) (PMul (PMul (PMul (PConst 10) (PConst x15)) (PConst x17)) (PConst x26))) (PMul (PMul (PConst 8) (PConst x15)) (PConst x26))) (PConst 0) (PConst 13))) ; poly 68
(assert (eqmodP1 (PAdd (PMul (PConst x28) (PConst x28)) (PMul (PConst 6) (PConst x28))) (PConst 0) (PConst 13))) ; poly 69
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x11)) (PConst x23)) (PConst x23)) (PMul (PMul (PMul (PMul (PConst 7) (PConst x11)) (PConst x11)) (PConst x11)) (PConst x23))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x11)) (PConst x11)) (PConst x23)) (PConst x23))) (PMul (PMul (PMul (PConst 6) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x23))) (PMul (PMul (PMul (PConst 6) (PConst x11)) (PConst x23)) (PConst x23))) (PMul (PMul (PConst 11) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 3) (PConst x11)) (PConst x23))) (PMul (PMul (PConst 4) (PConst x23)) (PConst x23))) (PMul (PConst 10) (PConst x11))) (PMul (PConst 2) (PConst x23))) (PConst 11)) (PConst 0) (PConst 13))) ; poly 70
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x4) (PConst x19)) (PConst x19)) (PConst x26)) (PConst x26)) (PConst x26)) (PMul (PMul (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x19)) (PConst x26)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PConst 3) (PConst x19)) (PConst x19)) (PConst x26)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PConst 5) (PConst x4)) (PConst x26)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PConst x19) (PConst x26)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PConst 8) (PConst x4)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x26)) (PConst x26)) (PConst x26))) (PMul (PMul (PConst 7) (PConst x4)) (PConst x19))) (PMul (PMul (PConst 11) (PConst x19)) (PConst x19))) (PConst x4)) (PMul (PConst 8) (PConst x19))) (PConst 3)) (PConst 0) (PConst 13))) ; poly 71
(check-sat)
(exit)
