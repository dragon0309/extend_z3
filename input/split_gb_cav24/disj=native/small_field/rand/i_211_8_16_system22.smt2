; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_16_system22.smt2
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
(assert (= (mod (- (+ (* 95 x2 x5 x5) (* 173 x1 x1 x7) (* 158 x2 x2 x7) (* 165 x3 x5 x7) (* 69 x2 x2)) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 153 x0 x3 x5) (* 18 x3 x4 x5) (* 47 x2 x4 x6) (* 144 x1 x7 x7) (* 16 x1 x3)) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 82 x1 x1 x1) (* 160 x3 x6 x6) (* 170 x7 x7 x7) (* 69 x0 x2) (* 96 x2 x5) 210) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 204 x3 x4 x5) (* 86 x4 x4 x7) (* 100 x5 x6 x7) (* 199 x0 x3) (* 19 x3 x4) 204) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* 55 x4 x4 x4) (* 92 x1 x1 x7) (* 128 x1 x3 x7) (* 85 x3 x7 x7) 125) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* 182 x1 x1 x1) (* 206 x3 x3 x5) (* 190 x3 x5 x5) (* 171 x1 x4 x6) (* 111 x3 x3 x7) 205) 0) 211) 0)) ; native 21
(assert (= (mod (- (+ (* 163 x0 x2 x3) (* 10 x4 x4 x4) (* 55 x0 x4 x5) (* 104 x4 x4 x7) (* 20 x3)) 0) 211) 0)) ; native 22
(assert (= (mod (- (+ (* 165 x0 x2 x5) (* 71 x1 x6 x7) (* 82 x2 x7 x7) (* 60 x3 x3) (* 22 x2 x6) 4) 0) 211) 0)) ; native 23
(assert (= (mod (- (+ (* 45 x0 x0 x2) (* 42 x3 x3 x4) (* 209 x4 x4 x4) (* 200 x1 x5 x5) (* 39 x4 x7 x7)) 0) 211) 0)) ; native 24
(assert (= (mod (- (+ (* 177 x0 x0 x1) (* 207 x2 x2 x5) (* 36 x2 x3 x7) (* 151 x0 x5 x7) (* 53 x1 x5 x7) 2) 0) 211) 0)) ; native 25
(assert (= (mod (- (+ (* 55 x0 x2 x3) (* 117 x0 x0 x4) (* 145 x4 x4 x4) (* 124 x2 x5 x6) (* 56 x6 x6 x7)) 0) 211) 0)) ; native 26
(assert (= (mod (- (+ (* 79 x4 x5 x5) (* 208 x3 x4 x7) (* 64 x0 x5 x7) (* 184 x2 x7 x7) 8) 0) 211) 0)) ; native 27
(assert (= (mod (- (+ (* 110 x0 x2 x4) (* 159 x3 x3 x7) (* 93 x0 x6) (* 18 x0) (* 144 x5) 83) 0) 211) 0)) ; native 28
(assert (= (mod (- (+ (* 119 x0 x1 x2) (* 43 x0 x3 x3) (* 115 x0 x1 x7) (* 178 x2 x7 x7) (* 210 x0 x6)) 0) 211) 0)) ; native 29
(assert (= (mod (- (+ (* 147 x2 x4 x7) (* 26 x5 x5 x7) (* 131 x5 x6 x7) (* 95 x2 x7 x7) (* 107 x3 x5) 184) 0) 211) 0)) ; native 30
(assert (= (mod (- (+ (* 180 x3 x5 x6) (* 101 x0 x6 x6) (* 140 x3 x6 x6) (* 72 x1 x5) (* 55 x4 x6)) 0) 211) 0)) ; native 31
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 95) (PConst x2)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PConst 173) (PConst x1)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 158) (PConst x2)) (PConst x2)) (PConst x7))) (PMul (PMul (PMul (PConst 165) (PConst x3)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 69) (PConst x2)) (PConst x2))) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 153) (PConst x0)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 18) (PConst x3)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 47) (PConst x2)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 144) (PConst x1)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 16) (PConst x1)) (PConst x3))) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 82) (PConst x1)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PConst 160) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 170) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 69) (PConst x0)) (PConst x2))) (PMul (PMul (PConst 96) (PConst x2)) (PConst x5))) (PConst 210)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 204) (PConst x3)) (PConst x4)) (PConst x5)) (PMul (PMul (PMul (PConst 86) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 100) (PConst x5)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 199) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 19) (PConst x3)) (PConst x4))) (PConst 204)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 55) (PConst x4)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 92) (PConst x1)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 128) (PConst x1)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 85) (PConst x3)) (PConst x7)) (PConst x7))) (PConst 125)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 182) (PConst x1)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PConst 206) (PConst x3)) (PConst x3)) (PConst x5))) (PMul (PMul (PMul (PConst 190) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 171) (PConst x1)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 111) (PConst x3)) (PConst x3)) (PConst x7))) (PConst 205)) (PConst 0) (PConst 211))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 163) (PConst x0)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 10) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 55) (PConst x0)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 104) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PConst 20) (PConst x3))) (PConst 0) (PConst 211))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 165) (PConst x0)) (PConst x2)) (PConst x5)) (PMul (PMul (PMul (PConst 71) (PConst x1)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 82) (PConst x2)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 60) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 22) (PConst x2)) (PConst x6))) (PConst 4)) (PConst 0) (PConst 211))) ; poly 23
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 45) (PConst x0)) (PConst x0)) (PConst x2)) (PMul (PMul (PMul (PConst 42) (PConst x3)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 209) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 200) (PConst x1)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 39) (PConst x4)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 24
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 177) (PConst x0)) (PConst x0)) (PConst x1)) (PMul (PMul (PMul (PConst 207) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 36) (PConst x2)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 151) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 53) (PConst x1)) (PConst x5)) (PConst x7))) (PConst 2)) (PConst 0) (PConst 211))) ; poly 25
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 55) (PConst x0)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 117) (PConst x0)) (PConst x0)) (PConst x4))) (PMul (PMul (PMul (PConst 145) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 124) (PConst x2)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 56) (PConst x6)) (PConst x6)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 26
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 79) (PConst x4)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PConst 208) (PConst x3)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 64) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 184) (PConst x2)) (PConst x7)) (PConst x7))) (PConst 8)) (PConst 0) (PConst 211))) ; poly 27
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 110) (PConst x0)) (PConst x2)) (PConst x4)) (PMul (PMul (PMul (PConst 159) (PConst x3)) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 93) (PConst x0)) (PConst x6))) (PMul (PConst 18) (PConst x0))) (PMul (PConst 144) (PConst x5))) (PConst 83)) (PConst 0) (PConst 211))) ; poly 28
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 119) (PConst x0)) (PConst x1)) (PConst x2)) (PMul (PMul (PMul (PConst 43) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 115) (PConst x0)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 178) (PConst x2)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 210) (PConst x0)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 29
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 147) (PConst x2)) (PConst x4)) (PConst x7)) (PMul (PMul (PMul (PConst 26) (PConst x5)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 131) (PConst x5)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 95) (PConst x2)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 107) (PConst x3)) (PConst x5))) (PConst 184)) (PConst 0) (PConst 211))) ; poly 30
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 180) (PConst x3)) (PConst x5)) (PConst x6)) (PMul (PMul (PMul (PConst 101) (PConst x0)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 140) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 72) (PConst x1)) (PConst x5))) (PMul (PMul (PConst 55) (PConst x4)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 31
(check-sat)
(exit)
