; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_13_32_8_system15.smt2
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
(assert (= (mod (- (+ (* x6 x29 x29 x29 x30 x30 x30) (* 10 x6 x29 x29 x29 x30 x30) (* 8 x6 x29 x29 x30 x30 x30) (* 4 x29 x29 x29 x30 x30 x30) (* 5 x6 x29 x29 x29 x30) (* 2 x6 x29 x29 x30 x30) (* x29 x29 x29 x30 x30) (* 11 x6 x29 x30 x30 x30) (* 6 x29 x29 x30 x30 x30) (* 4 x6 x29 x29 x29) (* x6 x29 x29 x30) (* 7 x29 x29 x29 x30) (* 6 x6 x29 x30 x30) (* 8 x29 x29 x30 x30) (* 11 x6 x30 x30 x30) (* 5 x29 x30 x30 x30) (* 6 x6 x29 x29) (* 3 x29 x29 x29) (* 3 x6 x29 x30) (* 4 x29 x29 x30) (* 6 x6 x30 x30) (* 11 x29 x30 x30) (* 5 x30 x30 x30) (* 5 x6 x29) (* 11 x29 x29) (* 3 x6 x30) (* 12 x29 x30) (* 11 x30 x30) (* 5 x6) (* 7 x29) (* 12 x30) 7) 0) 13) 0)) ; native 64
(assert (= (mod (- (+ (* x2 x2 x21 x21 x21 x27 x27) (* 2 x2 x2 x21 x21 x27 x27) (* 5 x2 x21 x21 x21 x27 x27) (* x2 x2 x21 x21 x21) (* 10 x2 x2 x21 x27 x27) (* 10 x2 x21 x21 x27 x27) (* 12 x21 x21 x21 x27 x27) (* 2 x2 x2 x21 x21) (* 5 x2 x21 x21 x21) (* 7 x2 x2 x27 x27) (* 11 x2 x21 x27 x27) (* 11 x21 x21 x27 x27) (* 10 x2 x2 x21) (* 10 x2 x21 x21) (* 12 x21 x21 x21) (* 9 x2 x27 x27) (* 3 x21 x27 x27) (* 7 x2 x2) (* 11 x2 x21) (* 11 x21 x21) (* 6 x27 x27) (* 9 x2) (* 3 x21) 6) 0) 13) 0)) ; native 65
(assert (= (mod (- (+ (* x21 x21) 12) 0) 13) 0)) ; native 66
(assert (= (mod (- (+ (* x11 x11 x15 x15) (* 12 x11 x11 x15) (* 5 x11 x15 x15) (* 6 x11 x11) (* 8 x11 x15) (* 7 x15 x15) (* 4 x11) (* 6 x15) 3) 0) 13) 0)) ; native 67
(assert (= (mod (- (+ (* x21 x21) (* 9 x21) 5) 0) 13) 0)) ; native 68
(assert (= (mod (- (+ (* x14 x14 x14) (* 5 x14 x14) (* 11 x14) 2) 0) 13) 0)) ; native 69
(assert (= (mod (- (+ (* x12 x12 x12 x13 x13 x14 x14 x14) (* 2 x12 x12 x12 x13 x13 x14 x14) (* 2 x12 x12 x12 x13 x14 x14 x14) (* 10 x12 x12 x13 x13 x14 x14 x14) (* 10 x12 x12 x12 x13 x13 x14) (* 4 x12 x12 x12 x13 x14 x14) (* 7 x12 x12 x13 x13 x14 x14) (* 2 x12 x12 x12 x14 x14 x14) (* 7 x12 x12 x13 x14 x14 x14) (* 8 x12 x13 x13 x14 x14 x14) (* 9 x12 x12 x12 x13 x13) (* 7 x12 x12 x12 x13 x14) (* 9 x12 x12 x13 x13 x14) (* 4 x12 x12 x12 x14 x14) (* x12 x12 x13 x14 x14) (* 3 x12 x13 x13 x14 x14) (* 7 x12 x12 x14 x14 x14) (* 3 x12 x13 x14 x14 x14) (* x13 x13 x14 x14 x14) (* 5 x12 x12 x12 x13) (* 12 x12 x12 x13 x13) (* 7 x12 x12 x12 x14) (* 5 x12 x12 x13 x14) (* 2 x12 x13 x13 x14) (* x12 x12 x14 x14) (* 6 x12 x13 x14 x14) (* 2 x13 x13 x14 x14) (* 3 x12 x14 x14 x14) (* 2 x13 x14 x14 x14) (* 5 x12 x12 x12) (* 11 x12 x12 x13) (* 7 x12 x13 x13) (* 5 x12 x12 x14) (* 4 x12 x13 x14) (* 10 x13 x13 x14) (* 6 x12 x14 x14) (* 4 x13 x14 x14) (* 2 x14 x14 x14) (* 11 x12 x12) (* x12 x13) (* 9 x13 x13) (* 4 x12 x14) (* 7 x13 x14) (* 4 x14 x14) x12 (* 5 x13) (* 7 x14) 5) 0) 13) 0)) ; native 70
(assert (= (mod (- (+ (* x20 x20 x25 x30 x30 x30) (* 8 x20 x20 x25 x30 x30) (* 5 x20 x20 x30 x30 x30) (* 7 x20 x25 x30 x30 x30) (* 4 x20 x20 x25 x30) (* x20 x20 x30 x30) (* 4 x20 x25 x30 x30) (* 9 x20 x30 x30 x30) (* 12 x25 x30 x30 x30) (* 4 x20 x20 x25) (* 7 x20 x20 x30) (* 2 x20 x25 x30) (* 7 x20 x30 x30) (* 5 x25 x30 x30) (* 8 x30 x30 x30) (* 7 x20 x20) (* 2 x20 x25) (* 10 x20 x30) (* 9 x25 x30) (* 12 x30 x30) (* 10 x20) (* 9 x25) (* 6 x30) 6) 0) 13) 0)) ; native 71
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x6) (PConst x29)) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30)) (PConst x30)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 10) (PConst x6)) (PConst x29)) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 8) (PConst x6)) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 4) (PConst x29)) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 5) (PConst x6)) (PConst x29)) (PConst x29)) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x6)) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst x29) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 11) (PConst x6)) (PConst x29)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 6) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x6)) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PConst x6) (PConst x29)) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 7) (PConst x29)) (PConst x29)) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x6)) (PConst x29)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 8) (PConst x29)) (PConst x29)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x6)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 5) (PConst x29)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 6) (PConst x6)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PConst 3) (PConst x29)) (PConst x29)) (PConst x29))) (PMul (PMul (PMul (PConst 3) (PConst x6)) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PConst 4) (PConst x29)) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PConst 6) (PConst x6)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 11) (PConst x29)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 5) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PConst 5) (PConst x6)) (PConst x29))) (PMul (PMul (PConst 11) (PConst x29)) (PConst x29))) (PMul (PMul (PConst 3) (PConst x6)) (PConst x30))) (PMul (PMul (PConst 12) (PConst x29)) (PConst x30))) (PMul (PMul (PConst 11) (PConst x30)) (PConst x30))) (PMul (PConst 5) (PConst x6))) (PMul (PConst 7) (PConst x29))) (PMul (PConst 12) (PConst x30))) (PConst 7)) (PConst 0) (PConst 13))) ; poly 64
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x21)) (PConst x21)) (PConst x21)) (PConst x27)) (PConst x27)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x21)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 5) (PConst x2)) (PConst x21)) (PConst x21)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x21)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PMul (PMul (PConst 10) (PConst x2)) (PConst x2)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PMul (PConst 10) (PConst x2)) (PConst x21)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PMul (PConst 12) (PConst x21)) (PConst x21)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PMul (PConst 5) (PConst x2)) (PConst x21)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PMul (PConst 7) (PConst x2)) (PConst x2)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x2)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 11) (PConst x21)) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PConst 10) (PConst x2)) (PConst x2)) (PConst x21))) (PMul (PMul (PMul (PConst 10) (PConst x2)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PConst 12) (PConst x21)) (PConst x21)) (PConst x21))) (PMul (PMul (PMul (PConst 9) (PConst x2)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PConst 3) (PConst x21)) (PConst x27)) (PConst x27))) (PMul (PMul (PConst 7) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 11) (PConst x2)) (PConst x21))) (PMul (PMul (PConst 11) (PConst x21)) (PConst x21))) (PMul (PMul (PConst 6) (PConst x27)) (PConst x27))) (PMul (PConst 9) (PConst x2))) (PMul (PConst 3) (PConst x21))) (PConst 6)) (PConst 0) (PConst 13))) ; poly 65
(assert (eqmodP1 (PAdd (PMul (PConst x21) (PConst x21)) (PConst 12)) (PConst 0) (PConst 13))) ; poly 66
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x15)) (PConst x15)) (PMul (PMul (PMul (PConst 12) (PConst x11)) (PConst x11)) (PConst x15))) (PMul (PMul (PMul (PConst 5) (PConst x11)) (PConst x15)) (PConst x15))) (PMul (PMul (PConst 6) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 8) (PConst x11)) (PConst x15))) (PMul (PMul (PConst 7) (PConst x15)) (PConst x15))) (PMul (PConst 4) (PConst x11))) (PMul (PConst 6) (PConst x15))) (PConst 3)) (PConst 0) (PConst 13))) ; poly 67
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x21) (PConst x21)) (PMul (PConst 9) (PConst x21))) (PConst 5)) (PConst 0) (PConst 13))) ; poly 68
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x14) (PConst x14)) (PConst x14)) (PMul (PMul (PConst 5) (PConst x14)) (PConst x14))) (PMul (PConst 11) (PConst x14))) (PConst 2)) (PConst 0) (PConst 13))) ; poly 69
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x12) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 10) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 10) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 4) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 8) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 9) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 9) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 4) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst x12) (PConst x12)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 3) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x12)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PMul (PConst 3) (PConst x12)) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst x13) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 5) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 12) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x12)) (PConst x12)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 5) (PConst x12)) (PConst x12)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x13)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PConst x12) (PConst x12)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x12)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 3) (PConst x12)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x13)) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 5) (PConst x12)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 11) (PConst x12)) (PConst x12)) (PConst x13))) (PMul (PMul (PMul (PConst 7) (PConst x12)) (PConst x13)) (PConst x13))) (PMul (PMul (PMul (PConst 5) (PConst x12)) (PConst x12)) (PConst x14))) (PMul (PMul (PMul (PConst 4) (PConst x12)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PConst 10) (PConst x13)) (PConst x13)) (PConst x14))) (PMul (PMul (PMul (PConst 6) (PConst x12)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 4) (PConst x13)) (PConst x14)) (PConst x14))) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x14))) (PMul (PMul (PConst 11) (PConst x12)) (PConst x12))) (PMul (PConst x12) (PConst x13))) (PMul (PMul (PConst 9) (PConst x13)) (PConst x13))) (PMul (PMul (PConst 4) (PConst x12)) (PConst x14))) (PMul (PMul (PConst 7) (PConst x13)) (PConst x14))) (PMul (PMul (PConst 4) (PConst x14)) (PConst x14))) (PConst x12)) (PMul (PConst 5) (PConst x13))) (PMul (PConst 7) (PConst x14))) (PConst 5)) (PConst 0) (PConst 13))) ; poly 70
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x20) (PConst x20)) (PConst x25)) (PConst x30)) (PConst x30)) (PConst x30)) (PMul (PMul (PMul (PMul (PMul (PConst 8) (PConst x20)) (PConst x20)) (PConst x25)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 5) (PConst x20)) (PConst x20)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PMul (PConst 7) (PConst x20)) (PConst x25)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x20)) (PConst x20)) (PConst x25)) (PConst x30))) (PMul (PMul (PMul (PConst x20) (PConst x20)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 4) (PConst x20)) (PConst x25)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 9) (PConst x20)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 12) (PConst x25)) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 4) (PConst x20)) (PConst x20)) (PConst x25))) (PMul (PMul (PMul (PConst 7) (PConst x20)) (PConst x20)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x20)) (PConst x25)) (PConst x30))) (PMul (PMul (PMul (PConst 7) (PConst x20)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 5) (PConst x25)) (PConst x30)) (PConst x30))) (PMul (PMul (PMul (PConst 8) (PConst x30)) (PConst x30)) (PConst x30))) (PMul (PMul (PConst 7) (PConst x20)) (PConst x20))) (PMul (PMul (PConst 2) (PConst x20)) (PConst x25))) (PMul (PMul (PConst 10) (PConst x20)) (PConst x30))) (PMul (PMul (PConst 9) (PConst x25)) (PConst x30))) (PMul (PMul (PConst 12) (PConst x30)) (PConst x30))) (PMul (PConst 10) (PConst x20))) (PMul (PConst 9) (PConst x25))) (PMul (PConst 6) (PConst x30))) (PConst 6)) (PConst 0) (PConst 13))) ; poly 71
(check-sat)
(exit)
