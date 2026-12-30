; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_16_system12.smt2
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
(assert (= (mod (- (+ (* 16 x1 x2 x2) (* 37 x1 x1 x3) (* 197 x2 x2 x6) (* 131 x0 x6 x6) (* 5 x0 x0)) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 82 x0 x0 x2) (* 74 x1 x1 x2) (* 187 x2 x2 x3) (* 197 x1 x1 x7) (* 167 x1 x2) 87) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 119 x2 x4 x4) (* 49 x3 x4 x5) (* 184 x1 x5 x6) (* 11 x0 x3 x7) (* 196 x3 x7 x7)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 140 x0 x4 x4) (* 171 x3 x4 x5) (* 132 x3 x3 x7) (* 146 x3 x7 x7) (* 147 x5 x7)) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* 87 x2 x4 x4) (* 48 x1 x4 x5) (* 178 x1 x3 x6) (* 46 x4 x6) 12) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* 29 x2 x2 x4) (* 32 x0 x1 x6) (* 114 x0 x4 x7) (* 153 x0 x5 x7) (* 9 x4 x5 x7)) 0) 211) 0)) ; native 21
(assert (= (mod (- (+ (* 150 x1 x3 x3) (* 150 x2 x3 x3) (* 85 x0 x6 x6) (* 133 x3 x5) (* 130 x5 x5)) 0) 211) 0)) ; native 22
(assert (= (mod (- (+ (* 101 x1 x1 x3) (* 16 x0 x3 x4) (* 181 x2 x3 x4) (* 157 x2 x2 x5) (* 154 x2 x4 x6) 21) 0) 211) 0)) ; native 23
(assert (= (mod (- (+ (* 151 x3 x5 x5) (* 106 x2 x6 x6) (* 112 x4 x5) (* 37 x2 x7) (* 116 x7 x7)) 0) 211) 0)) ; native 24
(assert (= (mod (- (+ (* 209 x0 x1 x6) (* 149 x2 x5 x6) (* 38 x4 x4 x7) (* 153 x4 x6 x7) (* 85 x6 x7)) 0) 211) 0)) ; native 25
(assert (= (mod (- (+ (* 148 x1 x1 x2) (* 155 x0 x1 x5) (* 36 x5 x5 x6) (* 79 x0 x1 x7) (* 103 x3 x5 x7)) 0) 211) 0)) ; native 26
(assert (= (mod (- (+ (* 117 x1 x3 x3) (* 65 x6 x6 x6) (* 129 x0 x4 x7) (* 120 x0 x7 x7) (* 86 x0 x5) 2) 0) 211) 0)) ; native 27
(assert (= (mod (- (+ (* 178 x3 x3 x3) (* 20 x2 x2 x4) (* 94 x2 x2 x5) (* 46 x0 x3 x7) (* 199 x3 x5)) 0) 211) 0)) ; native 28
(assert (= (mod (- (+ (* 16 x1 x3 x4) (* 140 x0 x1 x6) (* 173 x2 x6 x7) (* 151 x0 x7 x7) (* 203 x1 x7 x7)) 0) 211) 0)) ; native 29
(assert (= (mod (- (+ (* 86 x3 x4 x6) (* 191 x1 x5 x6) (* 96 x4 x5 x7) (* 194 x5 x6) (* 77 x2 x7)) 0) 211) 0)) ; native 30
(assert (= (mod (- (+ (* 10 x2 x3 x5) (* 198 x4 x4 x5) (* 143 x2 x7 x7) (* 189 x0 x7) (* 112 x7) 87) 0) 211) 0)) ; native 31
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 16) (PConst x1)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 37) (PConst x1)) (PConst x1)) (PConst x3))) (PMul (PMul (PMul (PConst 197) (PConst x2)) (PConst x2)) (PConst x6))) (PMul (PMul (PMul (PConst 131) (PConst x0)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 5) (PConst x0)) (PConst x0))) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 82) (PConst x0)) (PConst x0)) (PConst x2)) (PMul (PMul (PMul (PConst 74) (PConst x1)) (PConst x1)) (PConst x2))) (PMul (PMul (PMul (PConst 187) (PConst x2)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 197) (PConst x1)) (PConst x1)) (PConst x7))) (PMul (PMul (PConst 167) (PConst x1)) (PConst x2))) (PConst 87)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 119) (PConst x2)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 49) (PConst x3)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 184) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 11) (PConst x0)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 196) (PConst x3)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 140) (PConst x0)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 171) (PConst x3)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 132) (PConst x3)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 146) (PConst x3)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 147) (PConst x5)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 87) (PConst x2)) (PConst x4)) (PConst x4)) (PMul (PMul (PMul (PConst 48) (PConst x1)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 178) (PConst x1)) (PConst x3)) (PConst x6))) (PMul (PMul (PConst 46) (PConst x4)) (PConst x6))) (PConst 12)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 29) (PConst x2)) (PConst x2)) (PConst x4)) (PMul (PMul (PMul (PConst 32) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 114) (PConst x0)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 153) (PConst x0)) (PConst x5)) (PConst x7))) (PMul (PMul (PMul (PConst 9) (PConst x4)) (PConst x5)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 150) (PConst x1)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 150) (PConst x2)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 85) (PConst x0)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 133) (PConst x3)) (PConst x5))) (PMul (PMul (PConst 130) (PConst x5)) (PConst x5))) (PConst 0) (PConst 211))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 101) (PConst x1)) (PConst x1)) (PConst x3)) (PMul (PMul (PMul (PConst 16) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 181) (PConst x2)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 157) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 154) (PConst x2)) (PConst x4)) (PConst x6))) (PConst 21)) (PConst 0) (PConst 211))) ; poly 23
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 151) (PConst x3)) (PConst x5)) (PConst x5)) (PMul (PMul (PMul (PConst 106) (PConst x2)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 112) (PConst x4)) (PConst x5))) (PMul (PMul (PConst 37) (PConst x2)) (PConst x7))) (PMul (PMul (PConst 116) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 24
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 209) (PConst x0)) (PConst x1)) (PConst x6)) (PMul (PMul (PMul (PConst 149) (PConst x2)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 38) (PConst x4)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 153) (PConst x4)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 85) (PConst x6)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 25
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 148) (PConst x1)) (PConst x1)) (PConst x2)) (PMul (PMul (PMul (PConst 155) (PConst x0)) (PConst x1)) (PConst x5))) (PMul (PMul (PMul (PConst 36) (PConst x5)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 79) (PConst x0)) (PConst x1)) (PConst x7))) (PMul (PMul (PMul (PConst 103) (PConst x3)) (PConst x5)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 26
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 117) (PConst x1)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 65) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 129) (PConst x0)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 120) (PConst x0)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 86) (PConst x0)) (PConst x5))) (PConst 2)) (PConst 0) (PConst 211))) ; poly 27
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 178) (PConst x3)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 20) (PConst x2)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 94) (PConst x2)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 46) (PConst x0)) (PConst x3)) (PConst x7))) (PMul (PMul (PConst 199) (PConst x3)) (PConst x5))) (PConst 0) (PConst 211))) ; poly 28
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 16) (PConst x1)) (PConst x3)) (PConst x4)) (PMul (PMul (PMul (PConst 140) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 173) (PConst x2)) (PConst x6)) (PConst x7))) (PMul (PMul (PMul (PConst 151) (PConst x0)) (PConst x7)) (PConst x7))) (PMul (PMul (PMul (PConst 203) (PConst x1)) (PConst x7)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 29
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 86) (PConst x3)) (PConst x4)) (PConst x6)) (PMul (PMul (PMul (PConst 191) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 96) (PConst x4)) (PConst x5)) (PConst x7))) (PMul (PMul (PConst 194) (PConst x5)) (PConst x6))) (PMul (PMul (PConst 77) (PConst x2)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 30
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 10) (PConst x2)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 198) (PConst x4)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 143) (PConst x2)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 189) (PConst x0)) (PConst x7))) (PMul (PConst 112) (PConst x7))) (PConst 87)) (PConst 0) (PConst 211))) ; poly 31
(check-sat)
(exit)
