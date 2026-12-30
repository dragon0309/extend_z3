; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_13_32_32_system10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 0/0/0/0 other 64/0/64/0; selectors 0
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
(assert (= (mod (- (+ (* 7 x20 x25 x27) (* 10 x14 x29 x29) (* x8 x11 x31) 1) 0) 13) 0)) ; native 64
(assert (= (mod (- (+ (* 4 x3 x4 x14) (* 8 x5 x11 x17) (* 6 x1 x17 x27) 1) 0) 13) 0)) ; native 65
(assert (= (mod (- (+ (* 11 x5 x12 x12) (* 7 x10 x11 x19) (* 3 x12 x14 x20) (* 4 x0 x21 x22) (* 7 x5 x16 x23)) 0) 13) 0)) ; native 66
(assert (= (mod (- (+ (* 7 x2 x3 x11) (* 2 x2 x3 x22) (* 12 x1 x7 x24) (* 12 x11 x25 x26)) 0) 13) 0)) ; native 67
(assert (= (mod (- (+ (* 2 x1 x3 x16) (* 7 x5 x13 x26) (* 2 x0 x7 x27) (* 10 x3 x25 x27) (* 7 x1 x13) 1) 0) 13) 0)) ; native 68
(assert (= (mod (- (+ (* 10 x1 x2 x11) (* 12 x13 x18 x18) (* 10 x16 x21 x24) (* 2 x6 x15 x27) (* 12 x8 x15 x27) 1) 0) 13) 0)) ; native 69
(assert (= (mod (- (+ (* 6 x1 x11 x18) (* 6 x21 x21 x27) (* 3 x4 x6 x28) (* 7 x1 x20) (* x6 x29)) 0) 13) 0)) ; native 70
(assert (= (mod (- (+ (* 5 x19 x23 x26) (* 4 x21 x25 x29) (* 2 x23 x26 x29) (* 8 x0 x31 x31)) 0) 13) 0)) ; native 71
(assert (= (mod (- (+ (* 12 x3 x4 x8) (* 6 x4 x10 x22) (* x13 x22 x27) (* 6 x15 x25 x27) (* 5 x6 x16 x30) 1) 0) 13) 0)) ; native 72
(assert (= (mod (- (+ (* 6 x2 x3 x14) (* 2 x4 x9 x22) (* 2 x3 x24 x27) (* 9 x10 x20) (* 5 x19) 1) 0) 13) 0)) ; native 73
(assert (= (mod (- (+ (* 3 x0 x1 x14) (* 12 x1 x4 x29) (* 4 x5 x21 x29) (* 12 x10 x16 x30) (* 2 x9 x28 x30)) 0) 13) 0)) ; native 74
(assert (= (mod (- (+ (* 10 x2 x2 x12) (* 7 x9 x20 x21) (* 5 x3 x21 x21) (* 7 x7 x16) (* x5 x21)) 0) 13) 0)) ; native 75
(assert (= (mod (- (+ (* 2 x5 x7 x14) (* 3 x4 x23 x27) (* 10 x13 x30 x30) (* 11 x19 x20 x31) (* 10 x4)) 0) 13) 0)) ; native 76
(assert (= (mod (- (+ (* 9 x2 x13 x24) (* 7 x22 x23 x25) (* 11 x11 x26 x28) (* 10 x13 x20 x31) 1) 0) 13) 0)) ; native 77
(assert (= (mod (- (+ (* 8 x1 x10 x12) (* 9 x4 x10 x26) (* 5 x4 x15 x30) (* x1 x29 x30) (* 10 x6 x23 x31) 1) 0) 13) 0)) ; native 78
(assert (= (mod (- (+ (* 6 x3 x7 x19) (* 11 x13 x17 x22) (* 10 x1 x4 x24) (* 8 x0 x8 x29) (* 4 x4 x26 x29) 1) 0) 13) 0)) ; native 79
(assert (= (mod (- (+ (* 9 x12 x16 x17) (* 4 x9 x18 x18) (* 10 x0 x3 x19) (* 10 x15 x15 x19) (* 9 x7 x20 x24)) 0) 13) 0)) ; native 80
(assert (= (mod (- (+ (* 6 x1 x18 x20) (* 3 x13 x14 x26) (* 6 x3 x15 x26) (* 11 x12 x24 x27) (* 9 x3 x18)) 0) 13) 0)) ; native 81
(assert (= (mod (- (+ (* 9 x9 x10 x17) (* 9 x12 x19 x27) (* 8 x8 x11 x28) (* 8 x3 x24 x29) (* 7 x2 x15 x31)) 0) 13) 0)) ; native 82
(assert (= (mod (- (+ (* 10 x0 x5 x6) (* 7 x2 x4 x12) (* 7 x15 x20 x25) (* 4 x1 x26 x26)) 0) 13) 0)) ; native 83
(assert (= (mod (- (+ (* 8 x8 x23 x24) (* 4 x4 x25 x26) (* 9 x4 x18 x28) (* 11 x0 x24 x30)) 0) 13) 0)) ; native 84
(assert (= (mod (- (+ (* 3 x1 x1 x20) (* 10 x7 x7 x27) (* 7 x11 x22 x28) (* 3 x1 x11 x31) (* x11 x28 x31) 1) 0) 13) 0)) ; native 85
(assert (= (mod (- (+ (* 8 x2 x13 x16) (* 4 x10 x12 x20) (* 5 x3 x14 x20) (* 6 x15 x24 x26) (* 11 x10 x10 x30)) 0) 13) 0)) ; native 86
(assert (= (mod (- (+ (* 5 x2 x13 x17) (* 11 x0 x6 x20) (* 11 x8 x21 x22) (* 7 x4 x21 x24) (* 2 x1 x15 x28) 1) 0) 13) 0)) ; native 87
(assert (= (mod (- (+ (* 3 x10 x20 x24) (* 4 x5 x5 x25) (* 10 x18 x21 x30) (* 12 x10 x28 x30) (* 3 x3 x28)) 0) 13) 0)) ; native 88
(assert (= (mod (- (+ (* 4 x3 x16 x22) (* 10 x8 x9 x24) (* 6 x24 x27 x27) (* 5 x10 x25 x28) (* 9 x2 x15) 1) 0) 13) 0)) ; native 89
(assert (= (mod (- (+ (* 9 x4 x6 x9) (* 11 x5 x18 x19) (* 12 x4 x10 x25) (* 7 x1 x15 x29) (* 3 x19 x29 x30) 1) 0) 13) 0)) ; native 90
(assert (= (mod (- (+ (* 7 x12 x12 x17) (* 4 x4 x13 x24) (* 7 x2 x3 x30) (* 9 x17 x17) (* 3 x16 x30) 1) 0) 13) 0)) ; native 91
(assert (= (mod (- (+ (* 2 x14 x14 x19) (* 10 x10 x19 x29) (* 5 x25 x27 x29) (* 12 x12 x16 x30) (* 10 x29 x30 x31) 1) 0) 13) 0)) ; native 92
(assert (= (mod (- (+ (* 6 x0 x7 x10) (* 7 x6 x19 x26) (* 5 x3 x9 x27) (* 2 x17 x20 x30) (* 7 x18 x30 x30)) 0) 13) 0)) ; native 93
(assert (= (mod (- (+ (* 10 x14 x14 x14) (* 7 x2 x5 x17) (* 3 x6 x12 x19) (* 8 x4 x9 x21)) 0) 13) 0)) ; native 94
(assert (= (mod (- (+ (* 2 x0 x8 x18) (* 4 x4 x14 x18) (* 5 x8 x12 x20) 1) 0) 13) 0)) ; native 95
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 7) (PConst x20)) (PConst x25)) (PConst x27)) (PMul (PMul (PMul (PConst 10) (PConst x14)) (PConst x29)) (PConst x29))) (PMul (PMul (PConst x8) (PConst x11)) (PConst x31))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 64
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 4) (PConst x3)) (PConst x4)) (PConst x14)) (PMul (PMul (PMul (PConst 8) (PConst x5)) (PConst x11)) (PConst x17))) (PMul (PMul (PMul (PConst 6) (PConst x1)) (PConst x17)) (PConst x27))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 65
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 11) (PConst x5)) (PConst x12)) (PConst x12)) (PMul (PMul (PMul (PConst 7) (PConst x10)) (PConst x11)) (PConst x19))) (PMul (PMul (PMul (PConst 3) (PConst x12)) (PConst x14)) (PConst x20))) (PMul (PMul (PMul (PConst 4) (PConst x0)) (PConst x21)) (PConst x22))) (PMul (PMul (PMul (PConst 7) (PConst x5)) (PConst x16)) (PConst x23))) (PConst 0) (PConst 13))) ; poly 66
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x3)) (PConst x11)) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x3)) (PConst x22))) (PMul (PMul (PMul (PConst 12) (PConst x1)) (PConst x7)) (PConst x24))) (PMul (PMul (PMul (PConst 12) (PConst x11)) (PConst x25)) (PConst x26))) (PConst 0) (PConst 13))) ; poly 67
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x3)) (PConst x16)) (PMul (PMul (PMul (PConst 7) (PConst x5)) (PConst x13)) (PConst x26))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x7)) (PConst x27))) (PMul (PMul (PMul (PConst 10) (PConst x3)) (PConst x25)) (PConst x27))) (PMul (PMul (PConst 7) (PConst x1)) (PConst x13))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 68
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 10) (PConst x1)) (PConst x2)) (PConst x11)) (PMul (PMul (PMul (PConst 12) (PConst x13)) (PConst x18)) (PConst x18))) (PMul (PMul (PMul (PConst 10) (PConst x16)) (PConst x21)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x6)) (PConst x15)) (PConst x27))) (PMul (PMul (PMul (PConst 12) (PConst x8)) (PConst x15)) (PConst x27))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 69
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 6) (PConst x1)) (PConst x11)) (PConst x18)) (PMul (PMul (PMul (PConst 6) (PConst x21)) (PConst x21)) (PConst x27))) (PMul (PMul (PMul (PConst 3) (PConst x4)) (PConst x6)) (PConst x28))) (PMul (PMul (PConst 7) (PConst x1)) (PConst x20))) (PMul (PConst x6) (PConst x29))) (PConst 0) (PConst 13))) ; poly 70
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 5) (PConst x19)) (PConst x23)) (PConst x26)) (PMul (PMul (PMul (PConst 4) (PConst x21)) (PConst x25)) (PConst x29))) (PMul (PMul (PMul (PConst 2) (PConst x23)) (PConst x26)) (PConst x29))) (PMul (PMul (PMul (PConst 8) (PConst x0)) (PConst x31)) (PConst x31))) (PConst 0) (PConst 13))) ; poly 71
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 12) (PConst x3)) (PConst x4)) (PConst x8)) (PMul (PMul (PMul (PConst 6) (PConst x4)) (PConst x10)) (PConst x22))) (PMul (PMul (PConst x13) (PConst x22)) (PConst x27))) (PMul (PMul (PMul (PConst 6) (PConst x15)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PConst 5) (PConst x6)) (PConst x16)) (PConst x30))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 72
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 6) (PConst x2)) (PConst x3)) (PConst x14)) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x9)) (PConst x22))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x24)) (PConst x27))) (PMul (PMul (PConst 9) (PConst x10)) (PConst x20))) (PMul (PConst 5) (PConst x19))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 73
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 3) (PConst x0)) (PConst x1)) (PConst x14)) (PMul (PMul (PMul (PConst 12) (PConst x1)) (PConst x4)) (PConst x29))) (PMul (PMul (PMul (PConst 4) (PConst x5)) (PConst x21)) (PConst x29))) (PMul (PMul (PMul (PConst 12) (PConst x10)) (PConst x16)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x28)) (PConst x30))) (PConst 0) (PConst 13))) ; poly 74
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 10) (PConst x2)) (PConst x2)) (PConst x12)) (PMul (PMul (PMul (PConst 7) (PConst x9)) (PConst x20)) (PConst x21))) (PMul (PMul (PMul (PConst 5) (PConst x3)) (PConst x21)) (PConst x21))) (PMul (PMul (PConst 7) (PConst x7)) (PConst x16))) (PMul (PConst x5) (PConst x21))) (PConst 0) (PConst 13))) ; poly 75
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x7)) (PConst x14)) (PMul (PMul (PMul (PConst 3) (PConst x4)) (PConst x23)) (PConst x27))) (PMul (PMul (PMul (PConst 10) (PConst x13)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 11) (PConst x19)) (PConst x20)) (PConst x31))) (PMul (PConst 10) (PConst x4))) (PConst 0) (PConst 13))) ; poly 76
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 9) (PConst x2)) (PConst x13)) (PConst x24)) (PMul (PMul (PMul (PConst 7) (PConst x22)) (PConst x23)) (PConst x25))) (PMul (PMul (PMul (PConst 11) (PConst x11)) (PConst x26)) (PConst x28))) (PMul (PMul (PMul (PConst 10) (PConst x13)) (PConst x20)) (PConst x31))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 77
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 8) (PConst x1)) (PConst x10)) (PConst x12)) (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x10)) (PConst x26))) (PMul (PMul (PMul (PConst 5) (PConst x4)) (PConst x15)) (PConst x30))) (PMul (PMul (PConst x1) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PConst 10) (PConst x6)) (PConst x23)) (PConst x31))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 78
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 6) (PConst x3)) (PConst x7)) (PConst x19)) (PMul (PMul (PMul (PConst 11) (PConst x13)) (PConst x17)) (PConst x22))) (PMul (PMul (PMul (PConst 10) (PConst x1)) (PConst x4)) (PConst x24))) (PMul (PMul (PMul (PConst 8) (PConst x0)) (PConst x8)) (PConst x29))) (PMul (PMul (PMul (PConst 4) (PConst x4)) (PConst x26)) (PConst x29))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 79
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 9) (PConst x12)) (PConst x16)) (PConst x17)) (PMul (PMul (PMul (PConst 4) (PConst x9)) (PConst x18)) (PConst x18))) (PMul (PMul (PMul (PConst 10) (PConst x0)) (PConst x3)) (PConst x19))) (PMul (PMul (PMul (PConst 10) (PConst x15)) (PConst x15)) (PConst x19))) (PMul (PMul (PMul (PConst 9) (PConst x7)) (PConst x20)) (PConst x24))) (PConst 0) (PConst 13))) ; poly 80
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 6) (PConst x1)) (PConst x18)) (PConst x20)) (PMul (PMul (PMul (PConst 3) (PConst x13)) (PConst x14)) (PConst x26))) (PMul (PMul (PMul (PConst 6) (PConst x3)) (PConst x15)) (PConst x26))) (PMul (PMul (PMul (PConst 11) (PConst x12)) (PConst x24)) (PConst x27))) (PMul (PMul (PConst 9) (PConst x3)) (PConst x18))) (PConst 0) (PConst 13))) ; poly 81
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 9) (PConst x9)) (PConst x10)) (PConst x17)) (PMul (PMul (PMul (PConst 9) (PConst x12)) (PConst x19)) (PConst x27))) (PMul (PMul (PMul (PConst 8) (PConst x8)) (PConst x11)) (PConst x28))) (PMul (PMul (PMul (PConst 8) (PConst x3)) (PConst x24)) (PConst x29))) (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x15)) (PConst x31))) (PConst 0) (PConst 13))) ; poly 82
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 10) (PConst x0)) (PConst x5)) (PConst x6)) (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x4)) (PConst x12))) (PMul (PMul (PMul (PConst 7) (PConst x15)) (PConst x20)) (PConst x25))) (PMul (PMul (PMul (PConst 4) (PConst x1)) (PConst x26)) (PConst x26))) (PConst 0) (PConst 13))) ; poly 83
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 8) (PConst x8)) (PConst x23)) (PConst x24)) (PMul (PMul (PMul (PConst 4) (PConst x4)) (PConst x25)) (PConst x26))) (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x18)) (PConst x28))) (PMul (PMul (PMul (PConst 11) (PConst x0)) (PConst x24)) (PConst x30))) (PConst 0) (PConst 13))) ; poly 84
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 3) (PConst x1)) (PConst x1)) (PConst x20)) (PMul (PMul (PMul (PConst 10) (PConst x7)) (PConst x7)) (PConst x27))) (PMul (PMul (PMul (PConst 7) (PConst x11)) (PConst x22)) (PConst x28))) (PMul (PMul (PMul (PConst 3) (PConst x1)) (PConst x11)) (PConst x31))) (PMul (PMul (PConst x11) (PConst x28)) (PConst x31))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 85
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 8) (PConst x2)) (PConst x13)) (PConst x16)) (PMul (PMul (PMul (PConst 4) (PConst x10)) (PConst x12)) (PConst x20))) (PMul (PMul (PMul (PConst 5) (PConst x3)) (PConst x14)) (PConst x20))) (PMul (PMul (PMul (PConst 6) (PConst x15)) (PConst x24)) (PConst x26))) (PMul (PMul (PMul (PConst 11) (PConst x10)) (PConst x10)) (PConst x30))) (PConst 0) (PConst 13))) ; poly 86
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 5) (PConst x2)) (PConst x13)) (PConst x17)) (PMul (PMul (PMul (PConst 11) (PConst x0)) (PConst x6)) (PConst x20))) (PMul (PMul (PMul (PConst 11) (PConst x8)) (PConst x21)) (PConst x22))) (PMul (PMul (PMul (PConst 7) (PConst x4)) (PConst x21)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x15)) (PConst x28))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 87
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 3) (PConst x10)) (PConst x20)) (PConst x24)) (PMul (PMul (PMul (PConst 4) (PConst x5)) (PConst x5)) (PConst x25))) (PMul (PMul (PMul (PConst 10) (PConst x18)) (PConst x21)) (PConst x30))) (PMul (PMul (PMul (PConst 12) (PConst x10)) (PConst x28)) (PConst x30))) (PMul (PMul (PConst 3) (PConst x3)) (PConst x28))) (PConst 0) (PConst 13))) ; poly 88
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 4) (PConst x3)) (PConst x16)) (PConst x22)) (PMul (PMul (PMul (PConst 10) (PConst x8)) (PConst x9)) (PConst x24))) (PMul (PMul (PMul (PConst 6) (PConst x24)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PConst 5) (PConst x10)) (PConst x25)) (PConst x28))) (PMul (PMul (PConst 9) (PConst x2)) (PConst x15))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 89
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x6)) (PConst x9)) (PMul (PMul (PMul (PConst 11) (PConst x5)) (PConst x18)) (PConst x19))) (PMul (PMul (PMul (PConst 12) (PConst x4)) (PConst x10)) (PConst x25))) (PMul (PMul (PMul (PConst 7) (PConst x1)) (PConst x15)) (PConst x29))) (PMul (PMul (PMul (PConst 3) (PConst x19)) (PConst x29)) (PConst x30))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 90
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x12)) (PConst x17)) (PMul (PMul (PMul (PConst 4) (PConst x4)) (PConst x13)) (PConst x24))) (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x3)) (PConst x30))) (PMul (PMul (PConst 9) (PConst x17)) (PConst x17))) (PMul (PMul (PConst 3) (PConst x16)) (PConst x30))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 91
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x19)) (PMul (PMul (PMul (PConst 10) (PConst x10)) (PConst x19)) (PConst x29))) (PMul (PMul (PMul (PConst 5) (PConst x25)) (PConst x27)) (PConst x29))) (PMul (PMul (PMul (PConst 12) (PConst x12)) (PConst x16)) (PConst x30))) (PMul (PMul (PMul (PConst 10) (PConst x29)) (PConst x30)) (PConst x31))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 92
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 6) (PConst x0)) (PConst x7)) (PConst x10)) (PMul (PMul (PMul (PConst 7) (PConst x6)) (PConst x19)) (PConst x26))) (PMul (PMul (PMul (PConst 5) (PConst x3)) (PConst x9)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x20)) (PConst x30))) (PMul (PMul (PMul (PConst 7) (PConst x18)) (PConst x30)) (PConst x30))) (PConst 0) (PConst 13))) ; poly 93
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 10) (PConst x14)) (PConst x14)) (PConst x14)) (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x5)) (PConst x17))) (PMul (PMul (PMul (PConst 3) (PConst x6)) (PConst x12)) (PConst x19))) (PMul (PMul (PMul (PConst 8) (PConst x4)) (PConst x9)) (PConst x21))) (PConst 0) (PConst 13))) ; poly 94
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x8)) (PConst x18)) (PMul (PMul (PMul (PConst 4) (PConst x4)) (PConst x14)) (PConst x18))) (PMul (PMul (PMul (PConst 5) (PConst x8)) (PConst x12)) (PConst x20))) (PConst 1)) (PConst 0) (PConst 13))) ; poly 95
(check-sat)
(exit)
