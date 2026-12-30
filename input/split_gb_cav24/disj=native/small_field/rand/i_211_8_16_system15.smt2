; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_16_system15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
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
(assert (= (mod (- (+ (* 70 x0 x2 x4) (* 92 x0 x1 x7) (* 203 x0 x4 x7) (* 123 x0 x4) (* 209 x4 x7) 157) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 120 x1 x2 x5) (* 3 x2 x2 x5) (* 84 x3 x6 x7) (* 103 x0 x7 x7) (* 8 x7 x7 x7)) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 134 x0 x2 x2) (* 194 x3 x4 x6) (* 61 x2 x6 x6) (* 12 x3 x5) (* 170 x5 x6) 88) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 124 x0 x0 x1) (* 64 x4 x5 x6) (* 191 x4 x4 x7) (* 48 x4 x6 x7) (* 93 x6 x6 x7)) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* 78 x1 x2 x5) (* 101 x4 x4 x5) (* 45 x0 x3 x7) (* 51 x5 x6 x7) 87) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* 189 x2 x3 x3) (* 57 x0 x3 x4) (* 105 x2 x4) (* 113 x3 x4) (* 54 x3 x7)) 0) 211) 0)) ; native 21
(assert (= (mod (- (+ (* 102 x2 x2 x3) (* 168 x4 x4 x5) (* 17 x2 x2 x6) (* 161 x3 x5 x7) (* 188 x2 x7 x7)) 0) 211) 0)) ; native 22
(assert (= (mod (- (+ (* 189 x0 x0 x3) (* 99 x1 x5 x6) (* 40 x6 x6 x6) (* 82 x3 x5 x7) 138) 0) 211) 0)) ; native 23
(assert (= (mod (- (+ (* 116 x0 x0 x1) (* 55 x1 x2 x6) (* 141 x4 x7 x7) (* 32 x3 x3) (* 53 x6 x6)) 0) 211) 0)) ; native 24
(assert (= (mod (- (+ (* 203 x0 x1 x4) (* 63 x2 x2 x4) (* 69 x1 x1 x5) (* 89 x3 x5 x7) (* 78 x7) 209) 0) 211) 0)) ; native 25
(assert (= (mod (- (+ (* 207 x2 x3 x5) (* 107 x0 x0 x6) (* 153 x0 x5 x6) (* 70 x5 x6 x7) (* 69 x4)) 0) 211) 0)) ; native 26
(assert (= (mod (- (+ (* 191 x4 x4 x4) (* 3 x0 x5 x7) (* 110 x1 x6 x7) (* 196 x3 x7) (* 99 x5 x7) 22) 0) 211) 0)) ; native 27
(assert (= (mod (- (+ (* 10 x1 x3 x5) (* 112 x1 x5 x5) (* 199 x1 x2 x7) (* 55 x4 x4 x7) (* 68 x6) 12) 0) 211) 0)) ; native 28
(assert (= (mod (- (+ (* 196 x1 x1 x3) (* 92 x0 x3 x3) (* 96 x1 x2 x5) (* 132 x3 x6 x7) (* 73 x4 x6)) 0) 211) 0)) ; native 29
(assert (= (mod (- (+ (* 6 x1 x1 x7) (* 71 x5 x5 x7) (* 70 x0 x1) (* 3 x4) 160) 0) 211) 0)) ; native 30
(assert (= (mod (- (+ (* 125 x1 x1 x4) (* 30 x1 x5 x5) (* 51 x2 x3 x6) (* 22 x4 x4 x6) (* 199 x0 x4 x7)) 0) 211) 0)) ; native 31
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 70) (PConst x0)) (PConst x2)) (PConst x4)) (PMul (PMul (PMul (PConst 92) (PConst x0)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 203) (PConst x0)) (PConst x4)) (PConst x7))) (PMul (PMul (PConst 123) (PConst x0)) (PConst x4))) (PMul (PMul (PConst 209) (PConst x4)) (PConst x7))) (PConst 157)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 120) (PConst x1)) (PConst x2)) (PConst x5)) (PMul (PMul (PMul (PConst 3) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 84) (PConst x3)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 103) (PConst x0)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 8) (PConst x7)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 134) (PConst x0)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 194) (PConst x3)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 61) (PConst x2)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 12) (PConst x3)) (PConst x5))) (PMul (PMul (PConst 170) (PConst x5)) (PConst x6))) (PConst 88)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 124) (PConst x0)) (PConst x0)) (PConst x1)) (PMul (PMul (PMul (PConst 64) (PConst x4)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 191) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 48) (PConst x4)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 93) (PConst x6)) (PConst x6)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 78) (PConst x1)) (PConst x2)) (PConst x5)) (PMul (PMul (PMul (PConst 101) (PConst x4)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 45) (PConst x0)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 51) (PConst x5)) (PConst x6)) (PConst x7))) (PConst 87)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 189) (PConst x2)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 57) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 105) (PConst x2)) (PConst x4))) (PMul (PMul (PConst 113) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 54) (PConst x3)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 102) (PConst x2)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 168) (PConst x4)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 17) (PConst x2)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 161) (PConst x3)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 188) (PConst x2)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 189) (PConst x0)) (PConst x0)) (PConst x3)) (PMul (PMul (PMul (PConst 99) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 40) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 82) (PConst x3)) (PConst x5)) (PConst x7))) (PConst 138)) (PConst 0) (PConst 211))) ; poly 23
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 116) (PConst x0)) (PConst x0)) (PConst x1)) (PMul (PMul (PMul (PConst 55) (PConst x1)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 141) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 32) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 53) (PConst x6)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 24
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 203) (PConst x0)) (PConst x1)) (PConst x4)) (PMul (PMul (PMul (PConst 63) (PConst x2)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 69) (PConst x1)) (PConst x1)) (PConst x5))) (PMul (PMul (PMul (PConst 89) (PConst x3)) (PConst x5)) (PConst x7))) (PMul (PConst 78) (PConst x7))) (PConst 209)) (PConst 0) (PConst 211))) ; poly 25
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 207) (PConst x2)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 107) (PConst x0)) (PConst x0)) (PConst x6))) (PMul (PMul (PMul (PConst 153) (PConst x0)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 70) (PConst x5)) (PConst x6)) (PConst x7))) (PMul (PConst 69) (PConst x4))) (PConst 0) (PConst 211))) ; poly 26
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 191) (PConst x4)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 3) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 110) (PConst x1)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 196) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 99) (PConst x5)) (PConst x7))) (PConst 22)) (PConst 0) (PConst 211))) ; poly 27
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 10) (PConst x1)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 112) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 199) (PConst x1)) (PConst x2)) (PConst x7))) (PMul (PMul (PMul (PConst 55) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PConst 68) (PConst x6))) (PConst 12)) (PConst 0) (PConst 211))) ; poly 28
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 196) (PConst x1)) (PConst x1)) (PConst x3)) (PMul (PMul (PMul (PConst 92) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 96) (PConst x1)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 132) (PConst x3)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 73) (PConst x4)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 29
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 6) (PConst x1)) (PConst x1)) (PConst x7)) (PMul (PMul (PMul (PConst 71) (PConst x5)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 70) (PConst x0)) (PConst x1))) (PMul (PConst 3) (PConst x4))) (PConst 160)) (PConst 0) (PConst 211))) ; poly 30
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 125) (PConst x1)) (PConst x1)) (PConst x4)) (PMul (PMul (PMul (PConst 30) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 51) (PConst x2)) (PConst x3)) (PConst x6))) (PMul (PMul (PMul (PConst 22) (PConst x4)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 199) (PConst x0)) (PConst x4)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 31
(check-sat)
(exit)
