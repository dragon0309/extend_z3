; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvlshr_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/1/1/1 other 12/0/12/0; selectors 0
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
(declare-fun fresh_pf1_shift_bit0 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int fresh_pf1_shift_bit0)
(define-fun let1 () Int fresh_pf0_shift_bit0)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit0)
(define-fun let4 () Int b_def_1_bit0)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_bit0)
(define-fun let7 () Int a_def_1_bit0)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int (- let6))
(define-fun let11 () Int (* let3 let10))
(define-fun let12 () Int (+ let11 let6))
(define-fun let13 () Bool (= (mod (- let0 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Int (* let0 let0))
(define-fun let15 () Bool (= (mod (- let14 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let13))
(define-fun let17 () Int (- let7))
(define-fun let18 () Int (* let4 let17))
(define-fun let19 () Int (+ let18 let7))
(define-fun let20 () Bool (= (mod (- let1 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int (* let1 let1))
(define-fun let22 () Bool (= (mod (- let21 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (and let22 let20))
(define-fun let24 () Bool (and let23 let16 let9))
(define-fun let25 () Bool (=> let24 let2))
(define-fun let26 () Bool (not let25))
(define-fun let1!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let21!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let7!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let17!p () (Poly Int) (PNeg let7!p))
(define-fun let18!p () (Poly Int) (PMul let4!p let17!p))
(define-fun let19!p () (Poly Int) (PAdd let18!p let7!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf1_shift_bit0))
(define-fun let14!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let6!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let10!p () (Poly Int) (PNeg let6!p))
(define-fun let11!p () (Poly Int) (PMul let3!p let10!p))
(define-fun let12!p () (Poly Int) (PAdd let11!p let6!p))
; native part
(assert (>= fresh_pf1_shift_bit0 0)) ; native 0
(assert (< fresh_pf1_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_shift_bit0 0)) ; native 2
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit0 0)) ; native 4
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit0 0)) ; native 6
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit0 0)) ; native 8
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_bit0 0)) ; native 10
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert let22) ; native 12
(assert let20) ; native 13
(assert let15) ; native 14
(assert let13) ; native 15
(assert let8) ; native 16
(assert let5) ; native 17
(assert (not let2)) ; native 18
; algebraic part
(assert (eqmodP1 let21!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let1!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let14!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let0!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 18
(check-sat)
(exit)
