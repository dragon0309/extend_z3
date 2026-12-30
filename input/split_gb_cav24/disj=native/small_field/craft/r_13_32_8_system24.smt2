; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_13_32_8_system24.smt2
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
(assert (= (mod (- (+ (* x1 x1 x1 x16 x16 x16) (* 5 x1 x1 x1 x16 x16) (* 9 x1 x1 x16 x16 x16) (* 4 x1 x1 x1 x16) (* 6 x1 x1 x16 x16) (* 11 x1 x16 x16 x16) (* 7 x1 x1 x1) (* 10 x1 x1 x16) (* 3 x1 x16 x16) (* 5 x16 x16 x16) (* 11 x1 x1) (* 5 x1 x16) (* 12 x16 x16) (* 12 x1) (* 7 x16) 9) 0) 13) 0)) ; native 64
(assert (= (mod (- (+ (* x6 x21 x21 x24) (* 4 x6 x21 x21) (* 8 x6 x21 x24) (* 9 x21 x21 x24) (* 6 x6 x21) (* 10 x21 x21) (* 7 x21 x24) (* 2 x21)) 0) 13) 0)) ; native 65
(assert (= (mod (- (+ (* x14 x14 x18 x18 x29 x29 x29) (* 8 x14 x14 x18 x18 x29 x29) (* 12 x14 x18 x18 x29 x29 x29) (* 3 x14 x14 x18 x18 x29) (* 5 x14 x18 x18 x29 x29) (* 4 x14 x14 x29 x29 x29) (* 7 x18 x18 x29 x29 x29) (* 11 x14 x14 x18 x18) (* 10 x14 x18 x18 x29) (* 6 x14 x14 x29 x29) (* 4 x18 x18 x29 x29) (* 9 x14 x29 x29 x29) (* 2 x14 x18 x18) (* 12 x14 x14 x29) (* 8 x18 x18 x29) (* 7 x14 x29 x29) (* 2 x29 x29 x29) (* 5 x14 x14) (* 12 x18 x18) (* x14 x29) (* 3 x29 x29) (* 8 x14) (* 6 x29) 9) 0) 13) 0)) ; native 66
(assert (= (mod (- (+ (* x14 x14) (* 2 x14) 5) 0) 13) 0)) ; native 67
(assert (= (mod (- (+ (* x15 x15) (* 7 x15) 8) 0) 13) 0)) ; native 68
(assert (= (mod (- (+ (* x10 x10 x10 x25) (* 11 x10 x10 x10) (* 10 x10 x10 x25) (* 6 x10 x10) (* 3 x10 x25) (* 7 x10) (* 7 x25) 12) 0) 13) 0)) ; native 69
(assert (= (mod (- (+ (* x26 x26 x29 x29) (* 5 x26 x26 x29) (* 6 x26 x29 x29) (* 7 x26 x26) (* 4 x26 x29) (* 6 x29 x29) (* 3 x26) (* 4 x29) 3) 0) 13) 0)) ; native 70
(assert (= (mod (- (+ (* x2 x2 x26 x26 x31 x31) (* x2 x2 x26 x26 x31) (* 12 x2 x2 x26 x31 x31) (* 11 x2 x26 x26 x31 x31) (* 6 x2 x2 x26 x26) (* 12 x2 x2 x26 x31) (* 11 x2 x26 x26 x31) (* 11 x2 x2 x31 x31) (* 2 x2 x26 x31 x31) (* 11 x26 x26 x31 x31) (* 7 x2 x2 x26) (* x2 x26 x26) (* 11 x2 x2 x31) (* 2 x2 x26 x31) (* 11 x26 x26 x31) (* 4 x2 x31 x31) (* 2 x26 x31 x31) (* x2 x2) (* 12 x2 x26) (* x26 x26) (* 4 x2 x31) (* 2 x26 x31) (* 4 x31 x31) (* 11 x2) (* 12 x26) (* 4 x31) 11) 0) 13) 0)) ; native 71
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x1)) (PConst x16)) (PConst x16)) (PConst x16)) (PMul (PMul (PMul (PMul (PMul (PConst 5) (PConst x1)) (PConst x1)) (PConst x1)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 9) (PConst x1)) (PConst x1)) (PConst x16)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x1)) (PConst x1)) (PConst x1)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x1)) (PConst x1)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x1)) (PConst x16)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PConst 7) (PConst x1)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PConst 10) (PConst x1)) (PConst x1)) (PConst x16))) (PMul (PMul (PMul (PConst 3) (PConst x1)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PConst 5) (PConst x16)) (PConst x16)) (PConst x16))) (PMul (PMul (PConst 11) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 5) (PConst x1)) (PConst x16))) (PMul (PMul (PConst 12) (PConst x16)) (PConst x16))) (PMul (PConst 12) (PConst x1))) (PMul (PConst 7) (PConst x16))) (PConst 9)) (PConst 0) (PConst 13))) ; poly 64
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x6) (PConst x21)) (PConst x21)) (PConst x24)) (PMul (PMul (PMul (PConst 4) (PConst x6)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PConst 8) (PConst x6)) (PConst x21)) (PConst x24))) (PMul (PMul (PMul (PConst 9) (PConst x21)) (PConst x21)) (PConst x24))) (PMul (PMul (PConst 6) (PConst x6)) (PConst x21))) (PMul (PMul (PConst 10) (PConst x21)) (PConst x21))) (PMul (PMul (PConst 7) (PConst x21)) (PConst x24))) (PMul (PConst 2) (PConst x21))) (PConst 0) (PConst 13))) ; poly 65
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x18)) (PConst x18)) (PConst x29)) (PConst x29)) (PConst x29)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 8) (PConst x14)) (PConst x14)) (PConst x18)) (PConst x18)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 12) (PConst x14)) (PConst x18)) (PConst x18)) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PConst 3) (PConst x14)) (PConst x14)) (PConst x18)) (PConst x18)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PConst 5) (PConst x14)) (PConst x18)) (PConst x18)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PConst 4) (PConst x14)) (PConst x14)) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x18)) (PConst x18)) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x14)) (PConst x14)) (PConst x18)) (PConst x18))) (PMul (PMul (PMul (PMul (PConst 10) (PConst x14)) (PConst x18)) (PConst x18)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x14)) (PConst x14)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x18)) (PConst x18)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 9) (PConst x14)) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x18)) (PConst x18))) (PMul (PMul (PMul (PConst 12) (PConst x14)) (PConst x14)) (PConst x29))) (PMul (PMul (PMul (PConst 8) (PConst x18)) (PConst x18)) (PConst x29))) (PMul (PMul (PMul (PConst 7) (PConst x14)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PConst 2) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PConst 5) (PConst x14)) (PConst x14))) (PMul (PMul (PConst 12) (PConst x18)) (PConst x18))) (PMul (PConst x14) (PConst x29))) (PMul (PMul (PConst 3) (PConst x29)) (PConst x29))) (PMul (PConst 8) (PConst x14))) (PMul (PConst 6) (PConst x29))) (PConst 9)) (PConst 0) (PConst 13))) ; poly 66
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x14) (PConst x14)) (PMul (PConst 2) (PConst x14))) (PConst 5)) (PConst 0) (PConst 13))) ; poly 67
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x15) (PConst x15)) (PMul (PConst 7) (PConst x15))) (PConst 8)) (PConst 0) (PConst 13))) ; poly 68
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x10) (PConst x10)) (PConst x10)) (PConst x25)) (PMul (PMul (PMul (PConst 11) (PConst x10)) (PConst x10)) (PConst x10))) (PMul (PMul (PMul (PConst 10) (PConst x10)) (PConst x10)) (PConst x25))) (PMul (PMul (PConst 6) (PConst x10)) (PConst x10))) (PMul (PMul (PConst 3) (PConst x10)) (PConst x25))) (PMul (PConst 7) (PConst x10))) (PMul (PConst 7) (PConst x25))) (PConst 12)) (PConst 0) (PConst 13))) ; poly 69
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x26) (PConst x26)) (PConst x29)) (PConst x29)) (PMul (PMul (PMul (PConst 5) (PConst x26)) (PConst x26)) (PConst x29))) (PMul (PMul (PMul (PConst 6) (PConst x26)) (PConst x29)) (PConst x29))) (PMul (PMul (PConst 7) (PConst x26)) (PConst x26))) (PMul (PMul (PConst 4) (PConst x26)) (PConst x29))) (PMul (PMul (PConst 6) (PConst x29)) (PConst x29))) (PMul (PConst 3) (PConst x26))) (PMul (PConst 4) (PConst x29))) (PConst 3)) (PConst 0) (PConst 13))) ; poly 70
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x26)) (PConst x26)) (PConst x31)) (PConst x31)) (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x26)) (PConst x26)) (PConst x31))) (PMul (PMul (PMul (PMul (PMul (PConst 12) (PConst x2)) (PConst x2)) (PConst x26)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PMul (PMul (PConst 11) (PConst x2)) (PConst x26)) (PConst x26)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x2)) (PConst x2)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PConst 12) (PConst x2)) (PConst x2)) (PConst x26)) (PConst x31))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x2)) (PConst x26)) (PConst x26)) (PConst x31))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x2)) (PConst x2)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x26)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x26)) (PConst x26)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x2)) (PConst x26))) (PMul (PMul (PConst x2) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PConst 11) (PConst x2)) (PConst x2)) (PConst x31))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x26)) (PConst x31))) (PMul (PMul (PMul (PConst 11) (PConst x26)) (PConst x26)) (PConst x31))) (PMul (PMul (PMul (PConst 4) (PConst x2)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PConst 2) (PConst x26)) (PConst x31)) (PConst x31))) (PMul (PConst x2) (PConst x2))) (PMul (PMul (PConst 12) (PConst x2)) (PConst x26))) (PMul (PConst x26) (PConst x26))) (PMul (PMul (PConst 4) (PConst x2)) (PConst x31))) (PMul (PMul (PConst 2) (PConst x26)) (PConst x31))) (PMul (PMul (PConst 4) (PConst x31)) (PConst x31))) (PMul (PConst 11) (PConst x2))) (PMul (PConst 12) (PConst x26))) (PMul (PConst 4) (PConst x31))) (PConst 11)) (PConst 0) (PConst 13))) ; poly 71
(check-sat)
(exit)
