; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_4_system06.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 0/0/0/0 other 16/0/16/0; selectors 0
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
(assert (= (mod (- (+ (* 127 x0 x3 x5) (* 128 x2 x4 x5) (* 29 x2 x6 x6) (* 13 x1 x4) (* 210 x1 x5)) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 82 x0 x2 x2) (* 61 x2 x2 x3) (* 98 x0 x2 x5) (* 46 x6 x6 x7) (* 40 x1) 99) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 200 x0 x0 x4) (* 199 x2 x5 x5) (* 22 x4 x7 x7) (* 103 x0 x5)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 204 x0 x2 x4) (* 96 x4 x4 x5) (* 60 x0 x3 x6) (* 50 x1 x5 x6) (* 42 x1 x6 x7) 1) 0) 211) 0)) ; native 19
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 127) (PConst x0)) (PConst x3)) (PConst x5)) (PMul (PMul (PMul (PConst 128) (PConst x2)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 29) (PConst x2)) (PConst x6)) (PConst x6))) (PMul (PMul (PConst 13) (PConst x1)) (PConst x4))) (PMul (PMul (PConst 210) (PConst x1)) (PConst x5))) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 82) (PConst x0)) (PConst x2)) (PConst x2)) (PMul (PMul (PMul (PConst 61) (PConst x2)) (PConst x2)) (PConst x3))) (PMul (PMul (PMul (PConst 98) (PConst x0)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 46) (PConst x6)) (PConst x6)) (PConst x7))) (PMul (PConst 40) (PConst x1))) (PConst 99)) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 200) (PConst x0)) (PConst x0)) (PConst x4)) (PMul (PMul (PMul (PConst 199) (PConst x2)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 22) (PConst x4)) (PConst x7)) (PConst x7))) (PMul (PMul (PConst 103) (PConst x0)) (PConst x5))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 204) (PConst x0)) (PConst x2)) (PConst x4)) (PMul (PMul (PMul (PConst 96) (PConst x4)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 60) (PConst x0)) (PConst x3)) (PConst x6))) (PMul (PMul (PMul (PConst 50) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PMul (PMul (PConst 42) (PConst x1)) (PConst x6)) (PConst x7))) (PConst 1)) (PConst 0) (PConst 211))) ; poly 19
(check-sat)
(exit)
