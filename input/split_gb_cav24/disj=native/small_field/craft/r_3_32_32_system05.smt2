; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_3_32_32_system05.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 0/0/0/0 other 64/0/64/0; selectors 0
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
(assert (>= x16 0)) ; native 32
(assert (< x16 3)) ; native 33
(assert (>= x17 0)) ; native 34
(assert (< x17 3)) ; native 35
(assert (>= x18 0)) ; native 36
(assert (< x18 3)) ; native 37
(assert (>= x19 0)) ; native 38
(assert (< x19 3)) ; native 39
(assert (>= x20 0)) ; native 40
(assert (< x20 3)) ; native 41
(assert (>= x21 0)) ; native 42
(assert (< x21 3)) ; native 43
(assert (>= x22 0)) ; native 44
(assert (< x22 3)) ; native 45
(assert (>= x23 0)) ; native 46
(assert (< x23 3)) ; native 47
(assert (>= x24 0)) ; native 48
(assert (< x24 3)) ; native 49
(assert (>= x25 0)) ; native 50
(assert (< x25 3)) ; native 51
(assert (>= x26 0)) ; native 52
(assert (< x26 3)) ; native 53
(assert (>= x27 0)) ; native 54
(assert (< x27 3)) ; native 55
(assert (>= x28 0)) ; native 56
(assert (< x28 3)) ; native 57
(assert (>= x29 0)) ; native 58
(assert (< x29 3)) ; native 59
(assert (>= x30 0)) ; native 60
(assert (< x30 3)) ; native 61
(assert (>= x31 0)) ; native 62
(assert (< x31 3)) ; native 63
(assert (= (mod (- (+ (* x1 x1 x2 x2 x5 x5 x26 x26) (* x1 x1 x2 x2 x5 x26 x26) (* x1 x1 x2 x5 x5 x26 x26) (* x1 x2 x2 x5 x5 x26 x26) (* 2 x1 x1 x2 x2 x5 x5) (* x1 x1 x2 x5 x26 x26) (* x1 x2 x2 x5 x26 x26) (* x1 x2 x5 x5 x26 x26) (* 2 x1 x1 x2 x2 x5) (* 2 x1 x1 x2 x5 x5) (* 2 x1 x2 x2 x5 x5) (* x1 x2 x5 x26 x26) (* 2 x1 x1 x2 x5) (* 2 x1 x2 x2 x5) (* 2 x1 x2 x5 x5) (* 2 x1 x2 x5)) 0) 3) 0)) ; native 64
(assert (= (mod (- (+ (* x29 x29) 2) 0) 3) 0)) ; native 65
(assert (= (mod (- (+ (* x1 x1) (* 2 x1)) 0) 3) 0)) ; native 66
(assert (= (mod (- (+ (* x3 x3 x14 x14) (* x3 x3 x14) (* 2 x14 x14) (* 2 x14)) 0) 3) 0)) ; native 67
(assert (= (mod (- (+ (* x12 x14 x14 x27 x27 x30) (* x12 x14 x14 x27 x27) (* x12 x14 x14 x27 x30) (* 2 x12 x14 x27 x27 x30) (* 2 x14 x14 x27 x27 x30) (* x12 x14 x14 x27) (* 2 x12 x14 x27 x27) (* 2 x14 x14 x27 x27) (* 2 x12 x14 x27 x30) (* 2 x14 x14 x27 x30) (* x14 x27 x27 x30) (* 2 x12 x14 x27) (* 2 x14 x14 x27) (* x14 x27 x27) (* x14 x27 x30) (* x14 x27)) 0) 3) 0)) ; native 68
(assert (= (mod (- (+ x31 1) 0) 3) 0)) ; native 69
(assert (= (mod (- (+ (* x11 x11 x23 x26 x27) (* 2 x11 x11 x23 x26) (* 2 x23 x26 x27) (* x23 x26)) 0) 3) 0)) ; native 70
(assert (= (mod (- (+ (* x29 x29) x29) 0) 3) 0)) ; native 71
(assert (= (mod (- (+ x19 1) 0) 3) 0)) ; native 72
(assert (= (mod (- (+ (* x12 x19 x19 x23 x23 x31) (* x12 x19 x19 x23 x23) (* 2 x12 x19 x19 x23 x31) (* 2 x12 x19 x23 x23 x31) (* 2 x19 x19 x23 x23 x31) (* 2 x12 x19 x19 x23) (* 2 x12 x19 x23 x23) (* 2 x19 x19 x23 x23) (* x12 x19 x23 x31) (* x19 x19 x23 x31) (* x19 x23 x23 x31) (* x12 x19 x23) (* x19 x19 x23) (* x19 x23 x23) (* 2 x19 x23 x31) (* 2 x19 x23)) 0) 3) 0)) ; native 73
(assert (= (mod (- (+ (* x0 x0 x8 x8 x9 x19 x19) (* 2 x0 x0 x8 x8 x9 x19) (* 2 x0 x0 x8 x8 x19 x19) (* 2 x0 x8 x8 x9 x19 x19) (* x0 x0 x8 x8 x19) (* x0 x8 x8 x9 x19) (* x0 x8 x8 x19 x19) (* 2 x0 x0 x9 x19 x19) (* 2 x0 x8 x8 x19) (* x0 x0 x9 x19) (* x0 x0 x19 x19) (* x0 x9 x19 x19) (* 2 x0 x0 x19) (* 2 x0 x9 x19) (* 2 x0 x19 x19) (* x0 x19)) 0) 3) 0)) ; native 74
(assert (= (mod (- (+ (* x9 x13 x13 x20 x20 x30) (* 2 x9 x13 x13 x20 x20) (* 2 x9 x13 x13 x20 x30) (* 2 x13 x13 x20 x20 x30) (* x9 x13 x13 x20) (* x13 x13 x20 x20) (* x13 x13 x20 x30) (* 2 x9 x20 x20 x30) (* 2 x13 x13 x20) (* x9 x20 x20) (* x9 x20 x30) (* x20 x20 x30) (* 2 x9 x20) (* 2 x20 x20) (* 2 x20 x30) x20) 0) 3) 0)) ; native 75
(assert (= (mod (- (+ x1 1) 0) 3) 0)) ; native 76
(assert (= (mod (- (+ (* x21 x31) x31) 0) 3) 0)) ; native 77
(assert (= (mod (- (+ x10 2) 0) 3) 0)) ; native 78
(assert (= (mod (- (+ (* x19 x19) 2) 0) 3) 0)) ; native 79
(assert (= (mod (- (+ (* x7 x7 x11 x11 x17 x17 x23) (* x7 x7 x11 x11 x17 x17) (* 2 x7 x7 x11 x17 x17 x23) (* 2 x7 x7 x11 x17 x17) (* 2 x7 x7 x11 x11 x23) (* 2 x11 x11 x17 x17 x23) (* 2 x7 x7 x11 x11) (* 2 x11 x11 x17 x17) (* x7 x7 x11 x23) (* x11 x17 x17 x23) (* x7 x7 x11) (* x11 x17 x17) (* x11 x11 x23) (* x11 x11) (* 2 x11 x23) (* 2 x11)) 0) 3) 0)) ; native 80
(assert (= (mod (- (+ (* x6 x13 x25 x29 x29) (* x6 x13 x25 x29) (* x6 x13 x29 x29) (* x6 x25 x29 x29) (* x6 x13 x29) (* x6 x25 x29) (* x6 x29 x29) (* x6 x29)) 0) 3) 0)) ; native 81
(assert (= (mod (- (+ (* x11 x13 x14 x14 x18) (* 2 x11 x13 x14 x14) (* 2 x11 x14 x14 x18) (* 2 x13 x14 x14 x18) (* x11 x14 x14) (* x13 x14 x14) (* 2 x11 x13 x18) (* x14 x14 x18) (* x11 x13) (* 2 x14 x14) (* x11 x18) (* x13 x18) (* 2 x11) (* 2 x13) (* 2 x18) 1) 0) 3) 0)) ; native 82
(assert (= (mod (- (+ (* x11 x11 x23 x23 x24 x24) (* 2 x11 x11 x23 x23 x24) (* 2 x11 x11 x23 x24 x24) (* 2 x11 x23 x23 x24 x24) (* x11 x11 x23 x24) (* x11 x23 x23 x24) (* x11 x23 x24 x24) (* 2 x11 x23 x24)) 0) 3) 0)) ; native 83
(assert (= (mod (- (+ (* x2 x20 x20 x23) (* x2 x20 x20) (* 2 x2 x23) (* 2 x2)) 0) 3) 0)) ; native 84
(assert (= (mod (- (+ (* x15 x19 x19 x22) (* x15 x19 x19) (* 2 x15 x19 x22) (* x19 x19 x22) (* 2 x15 x19) (* x19 x19) (* 2 x19 x22) (* 2 x19)) 0) 3) 0)) ; native 85
(assert (= (mod (- (+ (* x13 x23 x23) (* x13 x23) (* x23 x23) x23) 0) 3) 0)) ; native 86
(assert (= (mod (- (+ (* x0 x0 x2 x2 x17) (* x0 x0 x2 x17) (* 2 x2 x2 x17) (* 2 x2 x17)) 0) 3) 0)) ; native 87
(assert (= (mod (- (+ (* x22 x23 x29 x29) (* 2 x22 x23)) 0) 3) 0)) ; native 88
(assert (= (mod (- (+ x25 2) 0) 3) 0)) ; native 89
(assert (= (mod (- (+ x23 2) 0) 3) 0)) ; native 90
(assert (= (mod (- (+ (* x4 x6 x14 x14 x25) (* 2 x4 x6 x14 x14) (* 2 x4 x6 x14 x25) (* x4 x14 x14 x25) (* x4 x6 x14) (* 2 x4 x14 x14) (* 2 x4 x14 x25) (* x4 x14)) 0) 3) 0)) ; native 91
(assert (= (mod (- x26 0) 3) 0)) ; native 92
(assert (= (mod (- (+ x25 2) 0) 3) 0)) ; native 93
(assert (= (mod (- (+ (* x4 x4 x19 x19 x24 x27) (* 2 x4 x4 x19 x19 x24) (* 2 x4 x4 x19 x19 x27) (* 2 x4 x19 x19 x24 x27) (* x4 x4 x19 x19) (* x4 x19 x19 x24) (* x4 x19 x19 x27) (* 2 x4 x4 x24 x27) (* 2 x4 x19 x19) (* x4 x4 x24) (* x4 x4 x27) (* x4 x24 x27) (* 2 x4 x4) (* 2 x4 x24) (* 2 x4 x27) x4) 0) 3) 0)) ; native 94
(assert (= (mod (- (+ (* x6 x7 x7 x20 x20) (* x6 x7 x7 x20) (* 2 x7 x7 x20 x20) (* 2 x7 x7 x20) (* 2 x6 x20 x20) (* 2 x6 x20) (* x20 x20) x20) 0) 3) 0)) ; native 95
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x26)) (PConst x26)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x2)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst x1) (PConst x2)) (PConst x5)) (PConst x26)) (PConst x26))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x2)) (PConst x5))) (PConst 0) (PConst 3))) ; poly 64
(assert (eqmodP1 (PAdd (PMul (PConst x29) (PConst x29)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 65
(assert (eqmodP1 (PAdd (PMul (PConst x1) (PConst x1)) (PMul (PConst 2) (PConst x1))) (PConst 0) (PConst 3))) ; poly 66
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x14)) (PConst x14)) (PMul (PMul (PConst x3) (PConst x3)) (PConst x14))) (PMul (PMul (PConst 2) (PConst x14)) (PConst x14))) (PMul (PConst 2) (PConst x14))) (PConst 0) (PConst 3))) ; poly 67
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x12) (PConst x14)) (PConst x14)) (PConst x27)) (PConst x27)) (PConst x30)) (PMul (PMul (PMul (PMul (PConst x12) (PConst x14)) (PConst x14)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst x12) (PConst x14)) (PConst x14)) (PConst x27)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x14)) (PConst x27)) (PConst x27)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x27)) (PConst x27)) (PConst x30))) (PMul (PMul (PMul (PConst x12) (PConst x14)) (PConst x14)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x14)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x14)) (PConst x27)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x27)) (PConst x30))) (PMul (PMul (PMul (PConst x14) (PConst x27)) (PConst x27)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x14)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x27))) (PMul (PMul (PConst x14) (PConst x27)) (PConst x27))) (PMul (PMul (PConst x14) (PConst x27)) (PConst x30))) (PMul (PConst x14) (PConst x27))) (PConst 0) (PConst 3))) ; poly 68
(assert (eqmodP1 (PAdd (PConst x31) (PConst 1)) (PConst 0) (PConst 3))) ; poly 69
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x23)) (PConst x26)) (PConst x27)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x23)) (PConst x26))) (PMul (PMul (PMul (PConst 2) (PConst x23)) (PConst x26)) (PConst x27))) (PMul (PConst x23) (PConst x26))) (PConst 0) (PConst 3))) ; poly 70
(assert (eqmodP1 (PAdd (PMul (PConst x29) (PConst x29)) (PConst x29)) (PConst 0) (PConst 3))) ; poly 71
(assert (eqmodP1 (PAdd (PConst x19) (PConst 1)) (PConst 0) (PConst 3))) ; poly 72
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x12) (PConst x19)) (PConst x19)) (PConst x23)) (PConst x23)) (PConst x31)) (PMul (PMul (PMul (PMul (PConst x12) (PConst x19)) (PConst x19)) (PConst x23)) (PConst x23))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x19)) (PConst x19)) (PConst x23)) (PConst x31))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x19)) (PConst x23)) (PConst x23)) (PConst x31))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x19)) (PConst x23)) (PConst x23)) (PConst x31))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x19)) (PConst x19)) (PConst x23))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x19)) (PConst x23)) (PConst x23))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x19)) (PConst x23)) (PConst x23))) (PMul (PMul (PMul (PConst x12) (PConst x19)) (PConst x23)) (PConst x31))) (PMul (PMul (PMul (PConst x19) (PConst x19)) (PConst x23)) (PConst x31))) (PMul (PMul (PMul (PConst x19) (PConst x23)) (PConst x23)) (PConst x31))) (PMul (PMul (PConst x12) (PConst x19)) (PConst x23))) (PMul (PMul (PConst x19) (PConst x19)) (PConst x23))) (PMul (PMul (PConst x19) (PConst x23)) (PConst x23))) (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x23)) (PConst x31))) (PMul (PMul (PConst 2) (PConst x19)) (PConst x23))) (PConst 0) (PConst 3))) ; poly 73
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x19)) (PConst x19)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x19))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x8)) (PConst x8)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x8)) (PConst x8)) (PConst x19))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x19))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x8)) (PConst x8)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x9)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x8)) (PConst x8)) (PConst x19))) (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x9)) (PConst x19))) (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst x0) (PConst x9)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x9)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x19)) (PConst x19))) (PMul (PConst x0) (PConst x19))) (PConst 0) (PConst 3))) ; poly 74
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x9) (PConst x13)) (PConst x13)) (PConst x20)) (PConst x20)) (PConst x30)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x20)) (PConst x20))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x13)) (PConst x13)) (PConst x20)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x13)) (PConst x20)) (PConst x20)) (PConst x30))) (PMul (PMul (PMul (PConst x9) (PConst x13)) (PConst x13)) (PConst x20))) (PMul (PMul (PMul (PConst x13) (PConst x13)) (PConst x20)) (PConst x20))) (PMul (PMul (PMul (PConst x13) (PConst x13)) (PConst x20)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x20)) (PConst x20)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x13)) (PConst x20))) (PMul (PMul (PConst x9) (PConst x20)) (PConst x20))) (PMul (PMul (PConst x9) (PConst x20)) (PConst x30))) (PMul (PMul (PConst x20) (PConst x20)) (PConst x30))) (PMul (PMul (PConst 2) (PConst x9)) (PConst x20))) (PMul (PMul (PConst 2) (PConst x20)) (PConst x20))) (PMul (PMul (PConst 2) (PConst x20)) (PConst x30))) (PConst x20)) (PConst 0) (PConst 3))) ; poly 75
(assert (eqmodP1 (PAdd (PConst x1) (PConst 1)) (PConst 0) (PConst 3))) ; poly 76
(assert (eqmodP1 (PAdd (PMul (PConst x21) (PConst x31)) (PConst x31)) (PConst 0) (PConst 3))) ; poly 77
(assert (eqmodP1 (PAdd (PConst x10) (PConst 2)) (PConst 0) (PConst 3))) ; poly 78
(assert (eqmodP1 (PAdd (PMul (PConst x19) (PConst x19)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 79
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x7) (PConst x7)) (PConst x11)) (PConst x11)) (PConst x17)) (PConst x17)) (PConst x23)) (PMul (PMul (PMul (PMul (PMul (PConst x7) (PConst x7)) (PConst x11)) (PConst x11)) (PConst x17)) (PConst x17))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x11)) (PConst x17)) (PConst x17)) (PConst x23))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x11)) (PConst x17)) (PConst x17))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x11)) (PConst x11)) (PConst x23))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x17)) (PConst x17)) (PConst x23))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x17)) (PConst x17))) (PMul (PMul (PMul (PConst x7) (PConst x7)) (PConst x11)) (PConst x23))) (PMul (PMul (PMul (PConst x11) (PConst x17)) (PConst x17)) (PConst x23))) (PMul (PMul (PConst x7) (PConst x7)) (PConst x11))) (PMul (PMul (PConst x11) (PConst x17)) (PConst x17))) (PMul (PMul (PConst x11) (PConst x11)) (PConst x23))) (PMul (PConst x11) (PConst x11))) (PMul (PMul (PConst 2) (PConst x11)) (PConst x23))) (PMul (PConst 2) (PConst x11))) (PConst 0) (PConst 3))) ; poly 80
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x6) (PConst x13)) (PConst x25)) (PConst x29)) (PConst x29)) (PMul (PMul (PMul (PConst x6) (PConst x13)) (PConst x25)) (PConst x29))) (PMul (PMul (PMul (PConst x6) (PConst x13)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PConst x6) (PConst x25)) (PConst x29)) (PConst x29))) (PMul (PMul (PConst x6) (PConst x13)) (PConst x29))) (PMul (PMul (PConst x6) (PConst x25)) (PConst x29))) (PMul (PMul (PConst x6) (PConst x29)) (PConst x29))) (PMul (PConst x6) (PConst x29))) (PConst 0) (PConst 3))) ; poly 81
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x11) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x18)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x14)) (PConst x14)) (PConst x18))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x18))) (PMul (PMul (PConst x11) (PConst x14)) (PConst x14))) (PMul (PMul (PConst x13) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x13)) (PConst x18))) (PMul (PMul (PConst x14) (PConst x14)) (PConst x18))) (PMul (PConst x11) (PConst x13))) (PMul (PMul (PConst 2) (PConst x14)) (PConst x14))) (PMul (PConst x11) (PConst x18))) (PMul (PConst x13) (PConst x18))) (PMul (PConst 2) (PConst x11))) (PMul (PConst 2) (PConst x13))) (PMul (PConst 2) (PConst x18))) (PConst 1)) (PConst 0) (PConst 3))) ; poly 82
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x23)) (PConst x23)) (PConst x24)) (PConst x24)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x23)) (PConst x23)) (PConst x24))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x23)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x23)) (PConst x23)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x23)) (PConst x24))) (PMul (PMul (PMul (PConst x11) (PConst x23)) (PConst x23)) (PConst x24))) (PMul (PMul (PMul (PConst x11) (PConst x23)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x23)) (PConst x24))) (PConst 0) (PConst 3))) ; poly 83
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x2) (PConst x20)) (PConst x20)) (PConst x23)) (PMul (PMul (PConst x2) (PConst x20)) (PConst x20))) (PMul (PMul (PConst 2) (PConst x2)) (PConst x23))) (PMul (PConst 2) (PConst x2))) (PConst 0) (PConst 3))) ; poly 84
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x15) (PConst x19)) (PConst x19)) (PConst x22)) (PMul (PMul (PConst x15) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x19)) (PConst x22))) (PMul (PMul (PConst x19) (PConst x19)) (PConst x22))) (PMul (PMul (PConst 2) (PConst x15)) (PConst x19))) (PMul (PConst x19) (PConst x19))) (PMul (PMul (PConst 2) (PConst x19)) (PConst x22))) (PMul (PConst 2) (PConst x19))) (PConst 0) (PConst 3))) ; poly 85
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x13) (PConst x23)) (PConst x23)) (PMul (PConst x13) (PConst x23))) (PMul (PConst x23) (PConst x23))) (PConst x23)) (PConst 0) (PConst 3))) ; poly 86
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x2)) (PConst x2)) (PConst x17)) (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x2)) (PConst x17))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x17))) (PMul (PMul (PConst 2) (PConst x2)) (PConst x17))) (PConst 0) (PConst 3))) ; poly 87
(assert (eqmodP1 (PAdd (PMul (PMul (PMul (PConst x22) (PConst x23)) (PConst x29)) (PConst x29)) (PMul (PMul (PConst 2) (PConst x22)) (PConst x23))) (PConst 0) (PConst 3))) ; poly 88
(assert (eqmodP1 (PAdd (PConst x25) (PConst 2)) (PConst 0) (PConst 3))) ; poly 89
(assert (eqmodP1 (PAdd (PConst x23) (PConst 2)) (PConst 0) (PConst 3))) ; poly 90
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x4) (PConst x6)) (PConst x14)) (PConst x14)) (PConst x25)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x6)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x6)) (PConst x14)) (PConst x25))) (PMul (PMul (PMul (PConst x4) (PConst x14)) (PConst x14)) (PConst x25))) (PMul (PMul (PConst x4) (PConst x6)) (PConst x14))) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x14)) (PConst x25))) (PMul (PConst x4) (PConst x14))) (PConst 0) (PConst 3))) ; poly 91
(assert (eqmodP1 (PConst x26) (PConst 0) (PConst 3))) ; poly 92
(assert (eqmodP1 (PAdd (PConst x25) (PConst 2)) (PConst 0) (PConst 3))) ; poly 93
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x19)) (PConst x19)) (PConst x24)) (PConst x27)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x4)) (PConst x19)) (PConst x19)) (PConst x24))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x4)) (PConst x19)) (PConst x19)) (PConst x27))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x19)) (PConst x19)) (PConst x24)) (PConst x27))) (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst x4) (PConst x19)) (PConst x19)) (PConst x24))) (PMul (PMul (PMul (PConst x4) (PConst x19)) (PConst x19)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x4)) (PConst x24)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x19)) (PConst x19))) (PMul (PMul (PConst x4) (PConst x4)) (PConst x24))) (PMul (PMul (PConst x4) (PConst x4)) (PConst x27))) (PMul (PMul (PConst x4) (PConst x24)) (PConst x27))) (PMul (PMul (PConst 2) (PConst x4)) (PConst x4))) (PMul (PMul (PConst 2) (PConst x4)) (PConst x24))) (PMul (PMul (PConst 2) (PConst x4)) (PConst x27))) (PConst x4)) (PConst 0) (PConst 3))) ; poly 94
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x6) (PConst x7)) (PConst x7)) (PConst x20)) (PConst x20)) (PMul (PMul (PMul (PConst x6) (PConst x7)) (PConst x7)) (PConst x20))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x20)) (PConst x20))) (PMul (PMul (PMul (PConst 2) (PConst x7)) (PConst x7)) (PConst x20))) (PMul (PMul (PMul (PConst 2) (PConst x6)) (PConst x20)) (PConst x20))) (PMul (PMul (PConst 2) (PConst x6)) (PConst x20))) (PMul (PConst x20) (PConst x20))) (PConst x20)) (PConst 0) (PConst 3))) ; poly 95
(check-sat)
(exit)
