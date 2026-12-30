; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system00.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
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
(assert (= (mod (- (+ x7 48) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* x2 x5) (* 157 x2) (* 92 x5) 96) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ x7 4) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* x0 x0 x1 x1 x6) (* 192 x0 x0 x1 x1) (* 93 x0 x0 x1 x6) (* 188 x0 x1 x1 x6) (* 132 x0 x0 x1) (* 15 x0 x1 x1) (* 144 x0 x0 x6) (* 182 x0 x1 x6) (* 139 x1 x1 x6) (* 7 x0 x0) (* 129 x0 x1) (* 102 x1 x1) (* 64 x0 x6) (* 56 x1 x6) (* 50 x0) (* 202 x1) (* 182 x6) 129) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* x1 x1 x3) (* 102 x1 x1) (* 183 x1 x3) (* 98 x1) (* 192 x3) 172) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x0 x0 x0 x3 x3 x3) (* 162 x0 x0 x0 x3 x3) (* 141 x0 x0 x3 x3 x3) (* 61 x0 x0 x0 x3) (* 54 x0 x0 x3 x3) (* 45 x0 x3 x3 x3) (* 8 x0 x0 x0) (* 161 x0 x0 x3) (* 116 x0 x3 x3) (* 131 x3 x3 x3) (* 73 x0 x0) (* 2 x0 x3) (* 122 x3 x3) (* 149 x0) (* 184 x3) 204) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PConst x7) (PConst 48)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PConst x2) (PConst x5)) (PMul (PConst 157) (PConst x2))) (PMul (PConst 92) (PConst x5))) (PConst 96)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PConst x7) (PConst 4)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x6)) (PMul (PMul (PMul (PMul (PConst 192) (PConst x0)) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PMul (PConst 93) (PConst x0)) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PMul (PConst 188) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 132) (PConst x0)) (PConst x0)) (PConst x1))) (PMul (PMul (PMul (PConst 15) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PConst 144) (PConst x0)) (PConst x0)) (PConst x6))) (PMul (PMul (PMul (PConst 182) (PConst x0)) (PConst x1)) (PConst x6))) (PMul (PMul (PMul (PConst 139) (PConst x1)) (PConst x1)) (PConst x6))) (PMul (PMul (PConst 7) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 129) (PConst x0)) (PConst x1))) (PMul (PMul (PConst 102) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 64) (PConst x0)) (PConst x6))) (PMul (PMul (PConst 56) (PConst x1)) (PConst x6))) (PMul (PConst 50) (PConst x0))) (PMul (PConst 202) (PConst x1))) (PMul (PConst 182) (PConst x6))) (PConst 129)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x1)) (PConst x3)) (PMul (PMul (PConst 102) (PConst x1)) (PConst x1))) (PMul (PMul (PConst 183) (PConst x1)) (PConst x3))) (PMul (PConst 98) (PConst x1))) (PMul (PConst 192) (PConst x3))) (PConst 172)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PMul (PMul (PConst 162) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PMul (PMul (PConst 141) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PMul (PConst 61) (PConst x0)) (PConst x0)) (PConst x0)) (PConst x3))) (PMul (PMul (PMul (PMul (PConst 54) (PConst x0)) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PMul (PConst 45) (PConst x0)) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 8) (PConst x0)) (PConst x0)) (PConst x0))) (PMul (PMul (PMul (PConst 161) (PConst x0)) (PConst x0)) (PConst x3))) (PMul (PMul (PMul (PConst 116) (PConst x0)) (PConst x3)) (PConst x3))) (PMul (PMul (PMul (PConst 131) (PConst x3)) (PConst x3)) (PConst x3))) (PMul (PMul (PConst 73) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 2) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 122) (PConst x3)) (PConst x3))) (PMul (PConst 149) (PConst x0))) (PMul (PConst 184) (PConst x3))) (PConst 204)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
