; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_211_8_6_system23.smt2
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
(assert (= (mod (- (+ (* x7 x7) (* 193 x7) 89) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* x0 x2 x2) (* 6 x0 x2) (* 132 x2 x2) (* 37 x0) (* 159 x2) 31) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* x3 x6 x6 x6) (* 182 x3 x6 x6) (* 208 x6 x6 x6) (* 63 x3 x6) (* 87 x6 x6) (* 33 x3) (* 22 x6) 112) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* x2 x5 x7) (* 43 x2 x5) (* 130 x2 x7) (* 66 x5 x7) (* 104 x2) (* 95 x5) (* 140 x7) 112) 0) 211) 0)) ; native 19
(assert (= (mod (- (+ (* x3 x3 x3) (* 6 x3 x3) (* 190 x3) 120) 0) 211) 0)) ; native 20
(assert (= (mod (- (+ (* x0 x6 x6 x6) (* 66 x0 x6 x6) (* 195 x6 x6 x6) (* 98 x0 x6) (* 210 x6 x6) (* 139 x0) (* 120 x6) 97) 0) 211) 0)) ; native 21
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PMul (PConst x7) (PConst x7)) (PMul (PConst 193) (PConst x7))) (PConst 89)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x2)) (PConst x2)) (PMul (PMul (PConst 6) (PConst x0)) (PConst x2))) (PMul (PMul (PConst 132) (PConst x2)) (PConst x2))) (PMul (PConst 37) (PConst x0))) (PMul (PConst 159) (PConst x2))) (PConst 31)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x3) (PConst x6)) (PConst x6)) (PConst x6)) (PMul (PMul (PMul (PConst 182) (PConst x3)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 208) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 63) (PConst x3)) (PConst x6))) (PMul (PMul (PConst 87) (PConst x6)) (PConst x6))) (PMul (PConst 33) (PConst x3))) (PMul (PConst 22) (PConst x6))) (PConst 112)) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PConst x2) (PConst x5)) (PConst x7)) (PMul (PMul (PConst 43) (PConst x2)) (PConst x5))) (PMul (PMul (PConst 130) (PConst x2)) (PConst x7))) (PMul (PMul (PConst 66) (PConst x5)) (PConst x7))) (PMul (PConst 104) (PConst x2))) (PMul (PConst 95) (PConst x5))) (PMul (PConst 140) (PConst x7))) (PConst 112)) (PConst 0) (PConst 211))) ; poly 19
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x3) (PConst x3)) (PConst x3)) (PMul (PMul (PConst 6) (PConst x3)) (PConst x3))) (PMul (PConst 190) (PConst x3))) (PConst 120)) (PConst 0) (PConst 211))) ; poly 20
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x0) (PConst x6)) (PConst x6)) (PConst x6)) (PMul (PMul (PMul (PConst 66) (PConst x0)) (PConst x6)) (PConst x6))) (PMul (PMul (PMul (PConst 195) (PConst x6)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 98) (PConst x0)) (PConst x6))) (PMul (PMul (PConst 210) (PConst x6)) (PConst x6))) (PMul (PConst 139) (PConst x0))) (PMul (PConst 120) (PConst x6))) (PConst 97)) (PConst 0) (PConst 211))) ; poly 21
(check-sat)
(exit)
