; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_16_system05.smt2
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
(assert (= (mod (- (+ (* 202 x3 x3 x3) (* 124 x5 x6 x6) (* 34 x3) (* 45 x4) 80) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 135 x1 x1 x1) (* 114 x0 x2 x3) (* 156 x1 x2 x5) (* 141 x2 x2 x7) (* 152 x3 x7)) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 153 x0 x2 x3) (* 29 x2 x2 x4) (* 27 x4 x4 x4) (* 4 x0 x3 x5) (* 20 x6 x6 x6)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 129 x0 x0 x1) (* 197 x2 x2 x2) (* 200 x0 x2 x4) (* 86 x3 x5 x5) (* 69 x5)) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* 67 x0 x5 x6) (* 163 x1 x1 x7) (* 20 x1 x2) (* 193 x4 x5) (* 152 x0 x6)) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* 191 x0 x0 x3) (* 75 x5 x5 x5) (* 16 x3 x3) (* 186 x3 x7) 8) 0) 211) 0)) ; native 21
(assert (= (mod (- (+ (* 77 x0 x1 x2) (* 119 x0 x2 x2) (* 89 x0 x2 x3) (* 111 x0 x1 x7) 127) 0) 211) 0)) ; native 22
(assert (= (mod (- (+ (* 202 x0 x0 x4) (* 206 x5 x5 x5) (* 163 x2 x2 x7) (* 117 x5 x6 x7) (* 147 x6) 4) 0) 211) 0)) ; native 23
(assert (= (mod (- (+ (* 61 x1 x1 x1) (* 124 x1 x4 x7) (* 101 x1 x6 x7) (* 114 x3 x6) 92) 0) 211) 0)) ; native 24
(assert (= (mod (- (+ (* 176 x3 x3 x3) (* 148 x4 x5 x5) (* 116 x0 x7 x7) (* 175 x0 x3) (* 136 x7 x7) 9) 0) 211) 0)) ; native 25
(assert (= (mod (- (+ (* 147 x0 x0 x3) (* 22 x3 x3 x3) (* 5 x0 x3 x4) (* 122 x0 x3 x5) (* 132 x3 x6 x6)) 0) 211) 0)) ; native 26
(assert (= (mod (- (+ (* 120 x4 x5 x6) (* 41 x0 x3 x7) (* 27 x4 x6 x7) (* 37 x1) (* 186 x3) 87) 0) 211) 0)) ; native 27
(assert (= (mod (- (+ (* 180 x1 x3 x5) (* 71 x0 x5 x6) (* 174 x0 x6 x6) (* 87 x3 x6 x6) (* 178 x2 x4 x7)) 0) 211) 0)) ; native 28
(assert (= (mod (- (+ (* 54 x0 x2 x6) (* 44 x5 x6 x6) (* 159 x1 x6 x7) (* 84 x3 x4) (* 173 x3 x6) 12) 0) 211) 0)) ; native 29
(assert (= (mod (- (+ (* 66 x0 x1 x2) (* 172 x0 x0 x3) (* 14 x0 x3 x3) (* 22 x1 x2 x4) (* 178 x2 x2 x4)) 0) 211) 0)) ; native 30
(assert (= (mod (- (+ (* 135 x0 x0 x7) (* 156 x2 x2 x7) (* 8 x2 x3) (* 65 x1 x5) 123) 0) 211) 0)) ; native 31
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 202) (PConst x3)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 124) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PConst 34) (PConst x3))) (PMul (PConst 45) (PConst x4))) (PConst 80)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 135) (PConst x1)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PConst 114) (PConst x0)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 156) (PConst x1)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 141) (PConst x2)) (PConst x2)) (PConst x7))) (PMul (PMul (PConst 152) (PConst x3)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 153) (PConst x0)) (PConst x2)) (PConst x3)) (PMul (PMul (PMul (PConst 29) (PConst x2)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 27) (PConst x4)) (PConst x4)) (PConst x4))) (PMul (PMul (PMul (PConst 4) (PConst x0)) (PConst x3)) (PConst x5))) (PMul (PMul (PMul (PConst 20) (PConst x6)) (PConst x6)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 129) (PConst x0)) (PConst x0)) (PConst x1)) (PMul (PMul (PMul (PConst 197) (PConst x2)) (PConst x2)) (PConst x2))) (PMul (PMul (PMul (PConst 200) (PConst x0)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 86) (PConst x3)) (PConst x5)) (PConst x5))) (PMul (PConst 69) (PConst x5))) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 67) (PConst x0)) (PConst x5)) (PConst x6)) (PMul (PMul (PMul (PConst 163) (PConst x1)) (PConst x1)) (PConst x7))) (PMul (PMul (PConst 20) (PConst x1)) (PConst x2))) (PMul (PMul (PConst 193) (PConst x4)) (PConst x5))) (PMul (PMul (PConst 152) (PConst x0)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 191) (PConst x0)) (PConst x0)) (PConst x3)) (PMul (PMul (PMul (PConst 75) (PConst x5)) (PConst x5)) (PConst x5))) (PMul (PMul (PConst 16) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 186) (PConst x3)) (PConst x7))) (PConst 8)) (PConst 0) (PConst 211))) ; poly 21
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 77) (PConst x0)) (PConst x1)) (PConst x2)) (PMul (PMul (PMul (PConst 119) (PConst x0)) (PConst x2)) (PConst x2))) (PMul (PMul (PMul (PConst 89) (PConst x0)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 111) (PConst x0)) (PConst x1)) (PConst x7))) (PConst 127)) (PConst 0) (PConst 211))) ; poly 22
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 202) (PConst x0)) (PConst x0)) (PConst x4)) (PMul (PMul (PMul (PConst 206) (PConst x5)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 163) (PConst x2)) (PConst x2)) (PConst x7))) (PMul (PMul (PMul (PConst 117) (PConst x5)) (PConst x6)) (PConst x7))) (PMul (PConst 147) (PConst x6))) (PConst 4)) (PConst 0) (PConst 211))) ; poly 23
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 61) (PConst x1)) (PConst x1)) (PConst x1)) (PMul (PMul (PMul (PConst 124) (PConst x1)) (PConst x4)) (PConst x7))) (PMul (PMul (PMul (PConst 101) (PConst x1)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 114) (PConst x3)) (PConst x6))) (PConst 92)) (PConst 0) (PConst 211))) ; poly 24
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 176) (PConst x3)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 148) (PConst x4)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 116) (PConst x0)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 175) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 136) (PConst x7)) (PConst x7))) (PConst 9)) (PConst 0) (PConst 211))) ; poly 25
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 147) (PConst x0)) (PConst x0)) (PConst x3)) (PMul (PMul (PMul (PConst 22) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 5) (PConst x0)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 122) (PConst x0)) (PConst x3)) (PConst x5))) (PMul (PMul (PMul (PConst 132) (PConst x3)) (PConst x6)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 26
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 120) (PConst x4)) (PConst x5)) (PConst x6)) (PMul (PMul (PMul (PConst 41) (PConst x0)) (PConst x3)) (PConst x7))) (PMul (PMul (PMul (PConst 27) (PConst x4)) (PConst x6)) (PConst x7))) (PMul (PConst 37) (PConst x1))) (PMul (PConst 186) (PConst x3))) (PConst 87)) (PConst 0) (PConst 211))) ; poly 27
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 180) (PConst x1)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 71) (PConst x0)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 174) (PConst x0)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 87) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 178) (PConst x2)) (PConst x4)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 28
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 54) (PConst x0)) (PConst x2)) (PConst x6)) (PMul (PMul (PMul (PConst 44) (PConst x5)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 159) (PConst x1)) (PConst x6)) (PConst x7))) (PMul (PMul (PConst 84) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 173) (PConst x3)) (PConst x6))) (PConst 12)) (PConst 0) (PConst 211))) ; poly 29
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 66) (PConst x0)) (PConst x1)) (PConst x2)) (PMul (PMul (PMul (PConst 172) (PConst x0)) (PConst x0)) (PConst x3))) (PMul (PMul (PMul (PConst 14) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 22) (PConst x1)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 178) (PConst x2)) (PConst x2)) (PConst x4))) (PConst 0) (PConst 211))) ; poly 30
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 135) (PConst x0)) (PConst x0)) (PConst x7)) (PMul (PMul (PMul (PConst 156) (PConst x2)) (PConst x2)) (PConst x7))) (PMul (PMul (PConst 8) (PConst x2)) (PConst x3))) (PMul (PMul (PConst 65) (PConst x1)) (PConst x5))) (PConst 123)) (PConst 0) (PConst 211))) ; poly 31
(check-sat)
(exit)
