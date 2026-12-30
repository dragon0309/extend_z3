; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_3_32_32_system01.smt2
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
(assert (= (mod (- (+ (* x2 x7) x7) 0) 3) 0)) ; native 64
(assert (= (mod (- (+ (* x2 x18 x18 x25 x25 x27) (* 2 x2 x18 x18 x25 x25) (* x2 x18 x18 x25 x27) (* x18 x18 x25 x25 x27) (* 2 x2 x18 x18 x25) (* 2 x18 x18 x25 x25) (* x18 x18 x25 x27) (* 2 x2 x25 x25 x27) (* 2 x18 x18 x25) (* x2 x25 x25) (* 2 x2 x25 x27) (* 2 x25 x25 x27) (* x2 x25) (* x25 x25) (* 2 x25 x27) x25) 0) 3) 0)) ; native 65
(assert (= (mod (- (+ (* x23 x23 x28 x28) (* x23 x28 x28) (* 2 x23 x23) (* 2 x23)) 0) 3) 0)) ; native 66
(assert (= (mod (- (+ (* x3 x26) x3) 0) 3) 0)) ; native 67
(assert (= (mod (- (+ x12 1) 0) 3) 0)) ; native 68
(assert (= (mod (- (+ (* x3 x3 x4 x4 x19 x25) (* x3 x3 x4 x4 x25) (* x3 x3 x4 x19 x25) (* 2 x3 x4 x4 x19 x25) (* x3 x3 x4 x25) (* 2 x3 x4 x4 x25) (* 2 x3 x4 x19 x25) (* 2 x3 x4 x25)) 0) 3) 0)) ; native 69
(assert (= (mod (- (+ (* x1 x1 x3 x11) (* x1 x1 x3) (* x1 x3 x11) (* x1 x3)) 0) 3) 0)) ; native 70
(assert (= (mod (- (+ (* x3 x10 x10 x22 x29 x29) (* x3 x10 x10 x22 x29) (* 2 x3 x10 x10 x29 x29) (* 2 x3 x10 x22 x29 x29) (* x10 x10 x22 x29 x29) (* 2 x3 x10 x10 x29) (* 2 x3 x10 x22 x29) (* x10 x10 x22 x29) (* x3 x10 x29 x29) (* 2 x10 x10 x29 x29) (* 2 x10 x22 x29 x29) (* x3 x10 x29) (* 2 x10 x10 x29) (* 2 x10 x22 x29) (* x10 x29 x29) (* x10 x29)) 0) 3) 0)) ; native 71
(assert (= (mod (- (+ (* x3 x3 x5 x5 x15) (* 2 x3 x3 x5 x5) (* 2 x3 x5 x5 x15) (* x3 x5 x5) (* 2 x3 x3 x15) (* x3 x3) (* x3 x15) (* 2 x3)) 0) 3) 0)) ; native 72
(assert (= (mod (- (+ (* x13 x21 x21 x25 x25 x30) (* 2 x13 x21 x25 x25 x30) (* x21 x21 x25 x25 x30) (* 2 x13 x21 x21 x30) (* 2 x21 x25 x25 x30) (* x13 x21 x30) (* 2 x21 x21 x30) (* x21 x30)) 0) 3) 0)) ; native 73
(assert (= (mod (- x1 0) 3) 0)) ; native 74
(assert (= (mod (- (+ (* x25 x25) (* 2 x25)) 0) 3) 0)) ; native 75
(assert (= (mod (- (+ (* x1 x14 x14 x20 x20) (* 2 x1 x14 x20 x20) (* 2 x1 x14 x14) (* x1 x14)) 0) 3) 0)) ; native 76
(assert (= (mod (- (+ (* x2 x10) x2 x10 1) 0) 3) 0)) ; native 77
(assert (= (mod (- (+ (* x17 x17 x24 x24 x28) (* 2 x17 x17 x24 x24) (* x17 x17 x24 x28) (* 2 x17 x24 x24 x28) (* 2 x17 x17 x24) (* x17 x24 x24) (* 2 x17 x24 x28) (* x17 x24)) 0) 3) 0)) ; native 78
(assert (= (mod (- (+ (* x23 x23) x23) 0) 3) 0)) ; native 79
(assert (= (mod (- (+ (* x10 x15 x24 x24 x25) (* x10 x15 x24 x24) (* x10 x15 x24 x25) (* 2 x10 x24 x24 x25) (* 2 x15 x24 x24 x25) (* x10 x15 x24) (* 2 x10 x24 x24) (* 2 x15 x24 x24) (* 2 x10 x24 x25) (* 2 x15 x24 x25) (* x24 x24 x25) (* 2 x10 x24) (* 2 x15 x24) (* x24 x24) (* x24 x25) x24) 0) 3) 0)) ; native 80
(assert (= (mod (- (+ (* x13 x13) (* 2 x13)) 0) 3) 0)) ; native 81
(assert (= (mod (- (+ (* x2 x13 x16 x16 x21 x21) (* 2 x2 x13 x16 x16 x21) (* x2 x16 x16 x21 x21) (* 2 x13 x16 x16 x21 x21) (* 2 x2 x16 x16 x21) (* x13 x16 x16 x21) (* 2 x2 x13 x21 x21) (* 2 x16 x16 x21 x21) (* x2 x13 x21) (* x16 x16 x21) (* 2 x2 x21 x21) (* x13 x21 x21) (* x2 x21) (* 2 x13 x21) (* x21 x21) (* 2 x21)) 0) 3) 0)) ; native 82
(assert (= (mod (- (+ (* x19 x19) 2) 0) 3) 0)) ; native 83
(assert (= (mod (- (+ (* x1 x5 x5 x19 x24) (* 2 x1 x5 x5 x19) (* x1 x5 x5 x24) (* x5 x5 x19 x24) (* 2 x1 x5 x5) (* 2 x5 x5 x19) (* x5 x5 x24) (* 2 x1 x19 x24) (* 2 x5 x5) (* x1 x19) (* 2 x1 x24) (* 2 x19 x24) x1 x19 (* 2 x24) 1) 0) 3) 0)) ; native 84
(assert (= (mod (- (+ (* x10 x10 x22 x22 x30) (* 2 x10 x10 x30) (* 2 x22 x22 x30) x30) 0) 3) 0)) ; native 85
(assert (= (mod (- (+ (* x0 x0 x3 x3 x7 x16 x16) (* x0 x0 x3 x3 x7 x16) (* x0 x0 x3 x3 x16 x16) (* 2 x0 x0 x3 x7 x16 x16) (* 2 x0 x3 x3 x7 x16 x16) (* x0 x0 x3 x3 x16) (* 2 x0 x0 x3 x7 x16) (* 2 x0 x3 x3 x7 x16) (* 2 x0 x0 x3 x16 x16) (* 2 x0 x3 x3 x16 x16) (* x0 x3 x7 x16 x16) (* 2 x0 x0 x3 x16) (* 2 x0 x3 x3 x16) (* x0 x3 x7 x16) (* x0 x3 x16 x16) (* x0 x3 x16)) 0) 3) 0)) ; native 86
(assert (= (mod (- (+ (* x3 x3 x8 x16) (* x3 x3 x8) (* 2 x3 x3 x16) (* x3 x8 x16) (* 2 x3 x3) (* x3 x8) (* 2 x3 x16) (* 2 x3)) 0) 3) 0)) ; native 87
(assert (= (mod (- (+ (* x21 x21) x21) 0) 3) 0)) ; native 88
(assert (= (mod (- (+ (* x15 x20 x20 x24 x24 x28) (* x15 x20 x20 x24 x28) (* 2 x20 x20 x24 x24 x28) (* 2 x20 x20 x24 x28) (* 2 x15 x24 x24 x28) (* 2 x15 x24 x28) (* x24 x24 x28) (* x24 x28)) 0) 3) 0)) ; native 89
(assert (= (mod (- (+ x24 2) 0) 3) 0)) ; native 90
(assert (= (mod (- (+ (* x8 x8 x16 x27 x28) (* 2 x8 x8 x16 x27) (* 2 x16 x27 x28) (* x16 x27)) 0) 3) 0)) ; native 91
(assert (= (mod (- (+ (* x3 x3 x16 x16 x24) (* 2 x3 x3 x24) (* 2 x16 x16 x24) x24) 0) 3) 0)) ; native 92
(assert (= (mod (- (+ (* x2 x12 x12 x13 x13 x16 x16) (* 2 x2 x12 x12 x13 x13 x16) (* x2 x12 x12 x13 x16 x16) (* x2 x12 x13 x13 x16 x16) (* 2 x2 x12 x12 x13 x16) (* 2 x2 x12 x13 x13 x16) (* x2 x12 x13 x16 x16) (* 2 x2 x12 x13 x16)) 0) 3) 0)) ; native 93
(assert (= (mod (- (+ (* x11 x28 x28 x31 x31) (* x11 x28 x28 x31) (* x11 x28 x31 x31) (* x28 x28 x31 x31) (* x11 x28 x31) (* x28 x28 x31) (* x28 x31 x31) (* x28 x31)) 0) 3) 0)) ; native 94
(assert (= (mod (- (+ (* x5 x8 x8 x9 x9 x22) (* 2 x5 x8 x8 x9 x9) (* x5 x8 x8 x9 x22) (* 2 x8 x8 x9 x9 x22) (* 2 x5 x8 x8 x9) (* x8 x8 x9 x9) (* 2 x8 x8 x9 x22) (* 2 x5 x9 x9 x22) (* x8 x8 x9) (* x5 x9 x9) (* 2 x5 x9 x22) (* x9 x9 x22) (* x5 x9) (* 2 x9 x9) (* x9 x22) (* 2 x9)) 0) 3) 0)) ; native 95
; algebraic part
(assert (eqmodP1 (PAdd (PMul (PConst x2) (PConst x7)) (PConst x7)) (PConst 0) (PConst 3))) ; poly 64
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x18)) (PConst x18)) (PConst x25)) (PConst x25)) (PConst x27)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x18)) (PConst x18)) (PConst x25)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst x2) (PConst x18)) (PConst x18)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst x18) (PConst x18)) (PConst x25)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x18)) (PConst x18)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x25)) (PConst x25))) (PMul (PMul (PMul (PConst x18) (PConst x18)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x25)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x25))) (PMul (PMul (PConst x2) (PConst x25)) (PConst x25))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x25)) (PConst x25)) (PConst x27))) (PMul (PConst x2) (PConst x25))) (PMul (PConst x25) (PConst x25))) (PMul (PMul (PConst 2) (PConst x25)) (PConst x27))) (PConst x25)) (PConst 0) (PConst 3))) ; poly 65
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x23) (PConst x23)) (PConst x28)) (PConst x28)) (PMul (PMul (PConst x23) (PConst x28)) (PConst x28))) (PMul (PMul (PConst 2) (PConst x23)) (PConst x23))) (PMul (PConst 2) (PConst x23))) (PConst 0) (PConst 3))) ; poly 66
(assert (eqmodP1 (PAdd (PMul (PConst x3) (PConst x26)) (PConst x3)) (PConst 0) (PConst 3))) ; poly 67
(assert (eqmodP1 (PAdd (PConst x12) (PConst 1)) (PConst 0) (PConst 3))) ; poly 68
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x19)) (PConst x25)) (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x4)) (PConst x19)) (PConst x25))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x19)) (PConst x25))) (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x4)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x4)) (PConst x4)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x4)) (PConst x19)) (PConst x25))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x4)) (PConst x25))) (PConst 0) (PConst 3))) ; poly 69
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x3)) (PConst x11)) (PMul (PMul (PConst x1) (PConst x1)) (PConst x3))) (PMul (PMul (PConst x1) (PConst x3)) (PConst x11))) (PMul (PConst x1) (PConst x3))) (PConst 0) (PConst 3))) ; poly 70
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x10)) (PConst x10)) (PConst x22)) (PConst x29)) (PConst x29)) (PMul (PMul (PMul (PMul (PConst x3) (PConst x10)) (PConst x10)) (PConst x22)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x10)) (PConst x10)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x10)) (PConst x22)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst x10) (PConst x10)) (PConst x22)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x10)) (PConst x10)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x10)) (PConst x22)) (PConst x29))) (PMul (PMul (PMul (PConst x10) (PConst x10)) (PConst x22)) (PConst x29))) (PMul (PMul (PMul (PConst x3) (PConst x10)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x10)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x22)) (PConst x29)) (PConst x29))) (PMul (PMul (PConst x3) (PConst x10)) (PConst x29))) (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x10)) (PConst x29))) (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x22)) (PConst x29))) (PMul (PMul (PConst x10) (PConst x29)) (PConst x29))) (PMul (PConst x10) (PConst x29))) (PConst 0) (PConst 3))) ; poly 71
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x5)) (PConst x5)) (PConst x15)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x5)) (PConst x5)) (PConst x15))) (PMul (PMul (PConst x3) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x15))) (PMul (PConst x3) (PConst x3))) (PMul (PConst x3) (PConst x15))) (PMul (PConst 2) (PConst x3))) (PConst 0) (PConst 3))) ; poly 72
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x13) (PConst x21)) (PConst x21)) (PConst x25)) (PConst x25)) (PConst x30)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x21)) (PConst x25)) (PConst x25)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst x21) (PConst x21)) (PConst x25)) (PConst x25)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x21)) (PConst x21)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x25)) (PConst x25)) (PConst x30))) (PMul (PMul (PConst x13) (PConst x21)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x21)) (PConst x30))) (PMul (PConst x21) (PConst x30))) (PConst 0) (PConst 3))) ; poly 73
(assert (eqmodP1 (PConst x1) (PConst 0) (PConst 3))) ; poly 74
(assert (eqmodP1 (PAdd (PMul (PConst x25) (PConst x25)) (PMul (PConst 2) (PConst x25))) (PConst 0) (PConst 3))) ; poly 75
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x1) (PConst x14)) (PConst x14)) (PConst x20)) (PConst x20)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x14)) (PConst x20)) (PConst x20))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x14)) (PConst x14))) (PMul (PConst x1) (PConst x14))) (PConst 0) (PConst 3))) ; poly 76
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x2) (PConst x10)) (PConst x2)) (PConst x10)) (PConst 1)) (PConst 0) (PConst 3))) ; poly 77
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x17) (PConst x17)) (PConst x24)) (PConst x24)) (PConst x28)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x17)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst x17) (PConst x17)) (PConst x24)) (PConst x28))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x24)) (PConst x24)) (PConst x28))) (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x17)) (PConst x24))) (PMul (PMul (PConst x17) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x24)) (PConst x28))) (PMul (PConst x17) (PConst x24))) (PConst 0) (PConst 3))) ; poly 78
(assert (eqmodP1 (PAdd (PMul (PConst x23) (PConst x23)) (PConst x23)) (PConst 0) (PConst 3))) ; poly 79
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x10) (PConst x15)) (PConst x24)) (PConst x24)) (PConst x25)) (PMul (PMul (PMul (PConst x10) (PConst x15)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst x10) (PConst x15)) (PConst x24)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x24)) (PConst x24)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x24)) (PConst x24)) (PConst x25))) (PMul (PMul (PConst x10) (PConst x15)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x24)) (PConst x25))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x24)) (PConst x25))) (PMul (PMul (PConst x24) (PConst x24)) (PConst x25))) (PMul (PMul (PConst 2) (PConst x10)) (PConst x24))) (PMul (PMul (PConst 2) (PConst x15)) (PConst x24))) (PMul (PConst x24) (PConst x24))) (PMul (PConst x24) (PConst x25))) (PConst x24)) (PConst 0) (PConst 3))) ; poly 80
(assert (eqmodP1 (PAdd (PMul (PConst x13) (PConst x13)) (PMul (PConst 2) (PConst x13))) (PConst 0) (PConst 3))) ; poly 81
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x13)) (PConst x16)) (PConst x16)) (PConst x21)) (PConst x21)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x13)) (PConst x16)) (PConst x16)) (PConst x21))) (PMul (PMul (PMul (PMul (PConst x2) (PConst x16)) (PConst x16)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x16)) (PConst x16)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x16)) (PConst x16)) (PConst x21))) (PMul (PMul (PMul (PConst x13) (PConst x16)) (PConst x16)) (PConst x21))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x13)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x21)) (PConst x21))) (PMul (PMul (PConst x2) (PConst x13)) (PConst x21))) (PMul (PMul (PConst x16) (PConst x16)) (PConst x21))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x21)) (PConst x21))) (PMul (PMul (PConst x13) (PConst x21)) (PConst x21))) (PMul (PConst x2) (PConst x21))) (PMul (PMul (PConst 2) (PConst x13)) (PConst x21))) (PMul (PConst x21) (PConst x21))) (PMul (PConst 2) (PConst x21))) (PConst 0) (PConst 3))) ; poly 82
(assert (eqmodP1 (PAdd (PMul (PConst x19) (PConst x19)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 83
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x1) (PConst x5)) (PConst x5)) (PConst x19)) (PConst x24)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x5)) (PConst x5)) (PConst x19))) (PMul (PMul (PMul (PConst x1) (PConst x5)) (PConst x5)) (PConst x24))) (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x19)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x5)) (PConst x19))) (PMul (PMul (PConst x5) (PConst x5)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x19)) (PConst x24))) (PMul (PMul (PConst 2) (PConst x5)) (PConst x5))) (PMul (PConst x1) (PConst x19))) (PMul (PMul (PConst 2) (PConst x1)) (PConst x24))) (PMul (PMul (PConst 2) (PConst x19)) (PConst x24))) (PConst x1)) (PConst x19)) (PMul (PConst 2) (PConst x24))) (PConst 1)) (PConst 0) (PConst 3))) ; poly 84
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x10) (PConst x10)) (PConst x22)) (PConst x22)) (PConst x30)) (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x10)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x22)) (PConst x22)) (PConst x30))) (PConst x30)) (PConst 0) (PConst 3))) ; poly 85
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x7)) (PConst x16)) (PConst x16)) (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x7)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x7)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x7)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x7)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x7)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x3)) (PConst x7)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x16))) (PMul (PMul (PMul (PConst x0) (PConst x3)) (PConst x7)) (PConst x16))) (PMul (PMul (PMul (PConst x0) (PConst x3)) (PConst x16)) (PConst x16))) (PMul (PMul (PConst x0) (PConst x3)) (PConst x16))) (PConst 0) (PConst 3))) ; poly 86
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x8)) (PConst x16)) (PMul (PMul (PConst x3) (PConst x3)) (PConst x8))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x16))) (PMul (PMul (PConst x3) (PConst x8)) (PConst x16))) (PMul (PMul (PConst 2) (PConst x3)) (PConst x3))) (PMul (PConst x3) (PConst x8))) (PMul (PMul (PConst 2) (PConst x3)) (PConst x16))) (PMul (PConst 2) (PConst x3))) (PConst 0) (PConst 3))) ; poly 87
(assert (eqmodP1 (PAdd (PMul (PConst x21) (PConst x21)) (PConst x21)) (PConst 0) (PConst 3))) ; poly 88
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x15) (PConst x20)) (PConst x20)) (PConst x24)) (PConst x24)) (PConst x28)) (PMul (PMul (PMul (PMul (PConst x15) (PConst x20)) (PConst x20)) (PConst x24)) (PConst x28))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x20)) (PConst x20)) (PConst x24)) (PConst x24)) (PConst x28))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x20)) (PConst x20)) (PConst x24)) (PConst x28))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x24)) (PConst x24)) (PConst x28))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x24)) (PConst x28))) (PMul (PMul (PConst x24) (PConst x24)) (PConst x28))) (PMul (PConst x24) (PConst x28))) (PConst 0) (PConst 3))) ; poly 89
(assert (eqmodP1 (PAdd (PConst x24) (PConst 2)) (PConst 0) (PConst 3))) ; poly 90
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x16)) (PConst x27)) (PConst x28)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x16)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x27)) (PConst x28))) (PMul (PConst x16) (PConst x27))) (PConst 0) (PConst 3))) ; poly 91
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x16)) (PConst x16)) (PConst x24)) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x24))) (PConst x24)) (PConst 0) (PConst 3))) ; poly 92
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x16)) (PConst x16)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x16))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst x2) (PConst x12)) (PConst x13)) (PConst x16)) (PConst x16))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x12)) (PConst x13)) (PConst x16))) (PConst 0) (PConst 3))) ; poly 93
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x11) (PConst x28)) (PConst x28)) (PConst x31)) (PConst x31)) (PMul (PMul (PMul (PConst x11) (PConst x28)) (PConst x28)) (PConst x31))) (PMul (PMul (PMul (PConst x11) (PConst x28)) (PConst x31)) (PConst x31))) (PMul (PMul (PMul (PConst x28) (PConst x28)) (PConst x31)) (PConst x31))) (PMul (PMul (PConst x11) (PConst x28)) (PConst x31))) (PMul (PMul (PConst x28) (PConst x28)) (PConst x31))) (PMul (PMul (PConst x28) (PConst x31)) (PConst x31))) (PMul (PConst x28) (PConst x31))) (PConst 0) (PConst 3))) ; poly 94
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x5) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x9)) (PConst x22)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst x5) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x22))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x9)) (PConst x22))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x8)) (PConst x8)) (PConst x9))) (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x22))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x9)) (PConst x9)) (PConst x22))) (PMul (PMul (PConst x8) (PConst x8)) (PConst x9))) (PMul (PMul (PConst x5) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x9)) (PConst x22))) (PMul (PMul (PConst x9) (PConst x9)) (PConst x22))) (PMul (PConst x5) (PConst x9))) (PMul (PMul (PConst 2) (PConst x9)) (PConst x9))) (PMul (PConst x9) (PConst x22))) (PMul (PConst 2) (PConst x9))) (PConst 0) (PConst 3))) ; poly 95
(check-sat)
(exit)
