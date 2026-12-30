; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/rand/i_211_8_4_system00.smt2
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
(assert (= (mod (- (+ (* 36 x0 x3 x3) (* 194 x0 x2 x4) (* 77 x1 x2 x5) (* 41 x0 x2 x7) (* 111 x3 x4) 1) 0) 211) 0)) ; native 16
(assert (= (mod (- (+ (* 68 x2 x7 x7) (* 44 x0 x1) (* 23 x0 x3) (* 206 x3 x4) (* 98 x5 x7)) 0) 211) 0)) ; native 17
(assert (= (mod (- (+ (* 36 x0 x0 x4) (* 109 x2 x3 x4) (* 114 x1 x4 x5) (* 151 x2 x3 x6) (* 33 x0 x6 x6)) 0) 211) 0)) ; native 18
(assert (= (mod (- (+ (* 9 x0 x2 x5) (* 102 x5 x5 x5) (* 137 x2 x4 x6) (* 194 x1 x5 x6) (* 186 x7)) 0) 211) 0)) ; native 19
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 36) (PConst x0)) (PConst x3)) (PConst x3)) (PMul (PMul (PMul (PConst 194) (PConst x0)) (PConst x2)) (PConst x4))) (PMul (PMul (PMul (PConst 77) (PConst x1)) (PConst x2)) (PConst x5))) (PMul (PMul (PMul (PConst 41) (PConst x0)) (PConst x2)) (PConst x7))) (PMul (PMul (PConst 111) (PConst x3)) (PConst x4))) (PConst 1)) (PConst 0) (PConst 211))) ; poly 16
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 68) (PConst x2)) (PConst x7)) (PConst x7)) (PMul (PMul (PConst 44) (PConst x0)) (PConst x1))) (PMul (PMul (PConst 23) (PConst x0)) (PConst x3))) (PMul (PMul (PConst 206) (PConst x3)) (PConst x4))) (PMul (PMul (PConst 98) (PConst x5)) (PConst x7))) (PConst 0) (PConst 211))) ; poly 17
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 36) (PConst x0)) (PConst x0)) (PConst x4)) (PMul (PMul (PMul (PConst 109) (PConst x2)) (PConst x3)) (PConst x4))) (PMul (PMul (PMul (PConst 114) (PConst x1)) (PConst x4)) (PConst x5))) (PMul (PMul (PMul (PConst 151) (PConst x2)) (PConst x3)) (PConst x6))) (PMul (PMul (PMul (PConst 33) (PConst x0)) (PConst x6)) (PConst x6))) (PConst 0) (PConst 211))) ; poly 18
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst 9) (PConst x0)) (PConst x2)) (PConst x5)) (PMul (PMul (PMul (PConst 102) (PConst x5)) (PConst x5)) (PConst x5))) (PMul (PMul (PMul (PConst 137) (PConst x2)) (PConst x4)) (PConst x6))) (PMul (PMul (PMul (PConst 194) (PConst x1)) (PConst x5)) (PConst x6))) (PMul (PConst 186) (PConst x7))) (PConst 0) (PConst 211))) ; poly 19
(check-sat)
(exit)
