; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_=_26.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/1/1/1 other 16/0/16/0; selectors 0
; field elements are Int constants in [0, p) with p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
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
(declare-fun fresh_pf3_is_zero () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf2_is_zero_inv () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int fresh_pf3_is_zero)
(define-fun let1 () Int fresh_pf1_is_zero)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 0)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11))
(define-fun let13 () Int (* let0 let12))
(define-fun let14 () Bool (= (mod (- let13 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int 1)
(define-fun let16 () Int (- let0))
(define-fun let17 () Int (+ let16 let15))
(define-fun let18 () Int fresh_pf2_is_zero_inv)
(define-fun let19 () Int (* let18 let12))
(define-fun let20 () Bool (= (mod (- let19 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let14))
(define-fun let22 () Int (- let4))
(define-fun let23 () Int (+ let7 let22))
(define-fun let24 () Int (* let1 let23))
(define-fun let25 () Bool (= (mod (- let24 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (- let1))
(define-fun let27 () Int (+ let26 let15))
(define-fun let28 () Int fresh_pf0_is_zero_inv)
(define-fun let29 () Int (* let28 let23))
(define-fun let30 () Bool (= (mod (- let29 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let25))
(define-fun let32 () Bool (and let31 let21 let9))
(define-fun let33 () Bool (=> let32 let2))
(define-fun let34 () Bool (not let33))
(define-fun let28!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let22!p () (Poly Int) (PNeg let4!p))
(define-fun let23!p () (Poly Int) (PAdd let7!p let22!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let23!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let26!p () (Poly Int) (PNeg let1!p))
(define-fun let15!p () (Poly Int) (PConst 1))
(define-fun let27!p () (Poly Int) (PAdd let26!p let15!p))
(define-fun let24!p () (Poly Int) (PMul let1!p let23!p))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let18!p () (Poly Int) (PConst fresh_pf2_is_zero_inv))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd let6!p let11!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let12!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf3_is_zero))
(define-fun let16!p () (Poly Int) (PNeg let0!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let15!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let12!p))
; native part
(assert (>= fresh_pf3_is_zero 0)) ; native 0
(assert (< fresh_pf3_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_is_zero 0)) ; native 2
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf2_is_zero_inv 0)) ; native 12
(assert (< fresh_pf2_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 14
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let30) ; native 16
(assert let25) ; native 17
(assert let20) ; native 18
(assert let14) ; native 19
(assert let8) ; native 20
(assert let5) ; native 21
(assert (not let2)) ; native 22
; algebraic part
(assert (eqmodP1 let29!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let24!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let19!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let13!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 22
(check-sat)
(exit)
