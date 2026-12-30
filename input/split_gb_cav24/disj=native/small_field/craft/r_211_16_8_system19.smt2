; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_16_8_system19.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 0/0/0/0 other 32/0/32/0; selectors 0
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
(assert (>= x8 0)) ; native 16
(assert (< x8 211)) ; native 17
(assert (>= x9 0)) ; native 18
(assert (< x9 211)) ; native 19
(assert (>= x10 0)) ; native 20
(assert (< x10 211)) ; native 21
(assert (>= x11 0)) ; native 22
(assert (< x11 211)) ; native 23
(assert (>= x12 0)) ; native 24
(assert (< x12 211)) ; native 25
(assert (>= x13 0)) ; native 26
(assert (< x13 211)) ; native 27
(assert (>= x14 0)) ; native 28
(assert (< x14 211)) ; native 29
(assert (>= x15 0)) ; native 30
(assert (< x15 211)) ; native 31
(assert (= (mod (- (+ (* x9 x9 x9) (* 175 x9 x9) (* 85 x9) 108) 0) 211) 0)) ; native 32
(assert (= (mod (- (+ (* x5 x5 x5 x7 x10) (* 70 x5 x5 x5 x7) (* 63 x5 x5 x5 x10) (* 6 x5 x5 x7 x10) (* 190 x5 x5 x5) (* 209 x5 x5 x7) (* 167 x5 x5 x10) (* 17 x5 x7 x10) (* 85 x5 x5) (* 135 x5 x7) (* 16 x5 x10) (* 15 x7 x10) (* 65 x5) (* 206 x7) (* 101 x10) 107) 0) 211) 0)) ; native 33
(assert (= (mod (- (+ (* x10 x10) (* 182 x10) 180) 0) 211) 0)) ; native 34
(assert (= (mod (- (+ (* x10 x11 x11 x11 x12 x12) (* 41 x10 x11 x11 x11 x12) (* 85 x10 x11 x11 x12 x12) (* 50 x11 x11 x11 x12 x12) (* 58 x10 x11 x11 x11) (* 109 x10 x11 x11 x12) (* 151 x11 x11 x11 x12) (* 124 x10 x11 x12 x12) (* 30 x11 x11 x12 x12) (* 77 x10 x11 x11) (* 157 x11 x11 x11) (* 20 x10 x11 x12) (* 175 x11 x11 x12) (* 19 x10 x12 x12) (* 81 x11 x12 x12) (* 18 x10 x11) (* 52 x11 x11) (* 146 x10 x12) (* 156 x11 x12) (* 106 x12 x12) (* 47 x10) (* 56 x11) (* 126 x12) 29) 0) 211) 0)) ; native 35
(assert (= (mod (- (+ (* x5 x8) (* 196 x5) (* 202 x8) 135) 0) 211) 0)) ; native 36
(assert (= (mod (- (+ (* x7 x11 x11 x11) (* 137 x7 x11 x11) (* 25 x11 x11 x11) (* 210 x7 x11) (* 49 x11 x11) (* 131 x7) (* 186 x11) 110) 0) 211) 0)) ; native 37
(assert (= (mod (- (+ (* x15 x15) (* 123 x15) 79) 0) 211) 0)) ; native 38
(assert (= (mod (- (+ (* x2 x2 x5 x5 x9 x9) (* 202 x2 x2 x5 x5 x9) (* 64 x2 x2 x5 x9 x9) (* 88 x2 x5 x5 x9 x9) (* 197 x2 x2 x5 x5) (* 57 x2 x2 x5 x9) (* 52 x2 x5 x5 x9) (* 187 x2 x2 x9 x9) (* 146 x2 x5 x9 x9) (* 7 x5 x5 x9 x9) (* 159 x2 x2 x5) (* 34 x2 x5 x5) (* 5 x2 x2 x9) (* 163 x2 x5 x9) (* 148 x5 x5 x9) (* 209 x2 x9 x9) (* 26 x5 x9 x9) (* 125 x2 x2) (* 66 x2 x5) (* 113 x5 x5) (* 18 x2 x9) (* 188 x5 x9) (* 43 x9 x9) (* 28 x2) (* 58 x5) (* 35 x9) 31) 0) 211) 0)) ; native 39
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x9) (PConst x9)) (PConst x9)) (PMul (PMul (PConst 175) (PConst x9)) (PConst x9))) (PMul (PConst 85) (PConst x9))) (PConst 108)) (PConst 0) (PConst 211))) ; poly 32
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x5)) (PConst x7)) (PConst x10)) (PMul (PMul (PMul (PMul (PConst 70) (PConst x5)) (PConst x5)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PMul (PConst 63) (PConst x5)) (PConst x5)) (PConst x5)) (PConst x10))) (PMul (PMul (PMul (PMul (PConst 6) (PConst x5)) (PConst x5)) (PConst x7)) (PConst x10))) (PMul (PMul (PMul (PConst 190) (PConst x5)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 209) (PConst x5)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 167) (PConst x5)) (PConst x5)) (PConst x10))) (PMul (PMul (PMul (PConst 17) (PConst x5)) (PConst x7)) (PConst x10))) (PMul (PMul (PConst 85) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 135) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 16) (PConst x5)) (PConst x10))) (PMul (PMul (PConst 15) (PConst x7)) (PConst x10))) (PMul (PConst 65) (PConst x5))) (PMul (PConst 206) (PConst x7))) (PMul (PConst 101) (PConst x10))) (PConst 107)) (PConst 0) (PConst 211))) ; poly 33
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x10) (PConst x10)) (PMul (PConst 182) (PConst x10))) (PConst 180)) (PConst 0) (PConst 211))) ; poly 34
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x10) (PConst x11)) (PConst x11)) (PConst x11)) (PConst x12)) (PConst x12)) (PMul (PMul (PMul (PMul (PMul (PConst 41) (PConst x10)) (PConst x11)) (PConst x11)) (PConst x11)) (PConst x12))) (PMul (PMul (PMul (PMul (PMul (PConst 85) (PConst x10)) (PConst x11)) (PConst x11)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PMul (PMul (PConst 50) (PConst x11)) (PConst x11)) (PConst x11)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 58) (PConst x10)) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PMul (PConst 109) (PConst x10)) (PConst x11)) (PConst x11)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 151) (PConst x11)) (PConst x11)) (PConst x11)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 124) (PConst x10)) (PConst x11)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 30) (PConst x11)) (PConst x11)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 77) (PConst x10)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 157) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 20) (PConst x10)) (PConst x11)) (PConst x12))) (PMul (PMul (PMul (PConst 175) (PConst x11)) (PConst x11)) (PConst x12))) (PMul (PMul (PMul (PConst 19) (PConst x10)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 81) (PConst x11)) (PConst x12)) (PConst x12))) (PMul (PMul (PConst 18) (PConst x10)) (PConst x11))) (PMul (PMul (PConst 52) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 146) (PConst x10)) (PConst x12))) (PMul (PMul (PConst 156) (PConst x11)) (PConst x12))) (PMul (PMul (PConst 106) (PConst x12)) (PConst x12))) (PMul (PConst 47) (PConst x10))) (PMul (PConst 56) (PConst x11))) (PMul (PConst 126) (PConst x12))) (PConst 29)) (PConst 0) (PConst 211))) ; poly 35
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x5) (PConst x8)) (PMul (PConst 196) (PConst x5))) (PMul (PConst 202) (PConst x8))) (PConst 135)) (PConst 0) (PConst 211))) ; poly 36
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x7) (PConst x11)) (PConst x11)) (PConst x11)) (PMul (PMul (PMul (PConst 137) (PConst x7)) (PConst x11)) (PConst x11))) (PMul (PMul (PMul (PConst 25) (PConst x11)) (PConst x11)) (PConst x11))) (PMul (PMul (PConst 210) (PConst x7)) (PConst x11))) (PMul (PMul (PConst 49) (PConst x11)) (PConst x11))) (PMul (PConst 131) (PConst x7))) (PMul (PConst 186) (PConst x11))) (PConst 110)) (PConst 0) (PConst 211))) ; poly 37
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x15) (PConst x15)) (PMul (PConst 123) (PConst x15))) (PConst 79)) (PConst 0) (PConst 211))) ; poly 38
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x9)) (PConst x9)) (PMul (PMul (PMul (PMul (PMul (PConst 202) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 64) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PMul (PConst 88) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 197) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PMul (PConst 57) (PConst x2)) (PConst x2)) (PConst x5)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 52) (PConst x2)) (PConst x5)) (PConst x5)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 187) (PConst x2)) (PConst x2)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 146) (PConst x2)) (PConst x5)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PMul (PConst 7) (PConst x5)) (PConst x5)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 159) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 34) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 5) (PConst x2)) (PConst x2)) (PConst x9))) (PMul (PMul (PMul (PConst 163) (PConst x2)) (PConst x5)) (PConst x9))) (PMul (PMul (PMul (PConst 148) (PConst x5)) (PConst x5)) (PConst x9))) (PMul (PMul (PMul (PConst 209) (PConst x2)) (PConst x9)) (PConst x9))) (PMul (PMul (PMul (PConst 26) (PConst x5)) (PConst x9)) (PConst x9))) (PMul (PMul (PConst 125) (PConst x2)) (PConst x2))) (PMul (PMul (PConst 66) (PConst x2)) (PConst x5))) (PMul (PMul (PConst 113) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 18) (PConst x2)) (PConst x9))) (PMul (PMul (PConst 188) (PConst x5)) (PConst x9))) (PMul (PMul (PConst 43) (PConst x9)) (PConst x9))) (PMul (PConst 28) (PConst x2))) (PMul (PConst 58) (PConst x5))) (PMul (PConst 35) (PConst x9))) (PConst 31)) (PConst 0) (PConst 211))) ; poly 39
(check-sat)
(exit)
