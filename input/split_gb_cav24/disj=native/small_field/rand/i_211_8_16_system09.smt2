; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_16_system09.smt2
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
(assert (= (mod (- (+ (* 167 x1 x3 x4) (* 127 x1 x2 x5) (* 200 x0 x4 x6) (* 97 x4 x6) (* 161 x4 x7)) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 152 x2 x3 x3) (* 4 x2 x4 x4) (* 168 x3 x5 x5) (* 120 x4 x5 x6) (* 38 x2 x5 x7)) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 177 x2 x3 x4) (* 191 x0 x0 x6) (* 33 x3 x4 x6) (* 110 x1 x5 x6) (* 25 x7 x7 x7)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 93 x5 x5 x5) (* 92 x0 x5 x7) (* 151 x3 x5 x7) (* 155 x3 x7 x7) (* 208 x2) 209) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* 190 x0 x2 x6) (* 150 x1 x6 x6) (* 25 x2 x6) (* 131 x3 x6) (* 207 x6)) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* 33 x1 x3 x3) (* 31 x0 x6 x7) (* 181 x7 x7 x7) (* 105 x2 x7) (* 48 x7)) 0) 211) 0)) ; native 21
(assert (= (mod (- (+ (* 172 x1 x1 x1) (* 30 x0 x0 x4) (* 109 x3 x4 x4) (* 167 x3 x5 x5) (* 210 x0 x6 x6)) 0) 211) 0)) ; native 22
(assert (= (mod (- (+ (* 126 x1 x2 x2) (* 189 x0 x4 x4) (* 36 x0 x1 x6) (* 36 x1 x1 x7) (* 12 x1 x1)) 0) 211) 0)) ; native 23
(assert (= (mod (- (+ (* 146 x3 x5 x6) (* 83 x3 x7 x7) (* 110 x0 x3) (* 186 x1 x4) (* 123 x3) 54) 0) 211) 0)) ; native 24
(assert (= (mod (- (+ (* 191 x2 x2 x3) (* 108 x0 x1 x6) (* 205 x1 x2 x6) (* 53 x0 x5 x7) (* 168 x0 x6 x7)) 0) 211) 0)) ; native 25
(assert (= (mod (- (+ (* 62 x1 x1 x2) (* 102 x0 x2 x4) (* 100 x4 x5 x5) (* 124 x1) 59) 0) 211) 0)) ; native 26
(assert (= (mod (- (+ (* 15 x1 x2 x6) (* 122 x0 x6 x6) (* 94 x3 x5 x7) (* 75 x0 x6 x7) (* 168 x2 x6)) 0) 211) 0)) ; native 27
(assert (= (mod (- (+ (* 85 x2 x2 x4) (* 154 x2 x5 x7) (* 119 x3 x6 x7) (* 181 x7 x7 x7) (* 33 x4) 8) 0) 211) 0)) ; native 28
(assert (= (mod (- (+ (* 81 x1 x4 x5) (* 75 x3 x3 x6) (* 14 x4 x5 x6) (* 200 x0 x1 x7) (* 86 x3 x4 x7)) 0) 211) 0)) ; native 29
(assert (= (mod (- (+ (* 98 x1 x2 x3) (* 174 x0 x0 x4) (* 5 x1 x2 x7) (* 114 x0 x3 x7) (* 159 x3 x6)) 0) 211) 0)) ; native 30
(assert (= (mod (- (+ (* 99 x2 x3 x4) (* 166 x0 x0 x5) (* 100 x2 x5 x7) (* 161 x0 x3) (* 191 x2) 205) 0) 211) 0)) ; native 31
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 167) (PConst x1)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 127) (PConst x1)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 200) (PConst x0)) (PConst x4)) (PConst x6))) (PMul (PMul (PConst 97) (PConst x4)) (PConst x6))) (PMul (PMul (PConst 161) (PConst x4)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 152) (PConst x2)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 4) (PConst x2)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 168) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 120) (PConst x4)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 38) (PConst x2)) (PConst x5)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 177) (PConst x2)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 191) (PConst x0)) (PConst x0)) (PConst x6))) (PMul (PMul (PMul (PConst 33) (PConst x3)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 110) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 25) (PConst x7)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 93) (PConst x5)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PConst 92) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 151) (PConst x3)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 155) (PConst x3)) (PConst x7)) (PConst x7))) (PMul (PConst 208) (PConst x2))) (PConst 209)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 190) (PConst x0)) (PConst x2)) (PConst x6)) (PMul (PMul (PMul (PConst 150) (PConst x1)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 25) (PConst x2)) (PConst x6))) (PMul (PMul (PConst 131) (PConst x3)) (PConst x6))) (PMul (PConst 207) (PConst x6))) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 33) (PConst x1)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 31) (PConst x0)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 181) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 105) (PConst x2)) (PConst x7))) (PMul (PConst 48) (PConst x7))) (PConst 0) (PConst 211))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 172) (PConst x1)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PConst 30) (PConst x0)) (PConst x0)) (PConst x4))) (PMul (PMul (PMul (PConst 109) (PConst x3)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 167) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 210) (PConst x0)) (PConst x6)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 126) (PConst x1)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 189) (PConst x0)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 36) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 36) (PConst x1)) (PConst x1)) (PConst x7))) (PMul (PMul (PConst 12) (PConst x1)) (PConst x1))) (PConst 0) (PConst 211))) ; poly 23
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 146) (PConst x3)) (PConst x5)) (PConst x6)) (PMul (PMul (PMul (PConst 83) (PConst x3)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 110) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 186) (PConst x1)) (PConst x4))) (PMul (PConst 123) (PConst x3))) (PConst 54)) (PConst 0) (PConst 211))) ; poly 24
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 191) (PConst x2)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 108) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 205) (PConst x1)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 53) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 168) (PConst x0)) (PConst x6)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 25
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 62) (PConst x1)) (PConst x1)) (PConst x2)) (PMul (PMul (PMul (PConst 102) (PConst x0)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 100) (PConst x4)) (PConst x5)) (PConst x5))) (PMul (PConst 124) (PConst x1))) (PConst 59)) (PConst 0) (PConst 211))) ; poly 26
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 15) (PConst x1)) (PConst x2)) (PConst x6)) (PMul (PMul (PMul (PConst 122) (PConst x0)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 94) (PConst x3)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 75) (PConst x0)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 168) (PConst x2)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 27
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 85) (PConst x2)) (PConst x2)) (PConst x4)) (PMul (PMul (PMul (PConst 154) (PConst x2)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 119) (PConst x3)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 181) (PConst x7)) (PConst x7)) (PConst x7))) (PMul (PConst 33) (PConst x4))) (PConst 8)) (PConst 0) (PConst 211))) ; poly 28
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 81) (PConst x1)) (PConst x4)) (PConst x5)) (PMul (PMul (PMul (PConst 75) (PConst x3)) (PConst x3)) (PConst x6))) (PMul (PMul (PMul (PConst 14) (PConst x4)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 200) (PConst x0)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 86) (PConst x3)) (PConst x4)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 29
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 98) (PConst x1)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 174) (PConst x0)) (PConst x0)) (PConst x4))) (PMul (PMul (PMul (PConst 5) (PConst x1)) (PConst x2)) (PConst x7))) (PMul (PMul (PMul (PConst 114) (PConst x0)) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 159) (PConst x3)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 30
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 99) (PConst x2)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 166) (PConst x0)) (PConst x0)) (PConst x5))) (PMul (PMul (PMul (PConst 100) (PConst x2)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 161) (PConst x0)) (PConst x3))) (PMul (PConst 191) (PConst x2))) (PConst 205)) (PConst 0) (PConst 211))) ; poly 31
(check-sat)
(exit)
