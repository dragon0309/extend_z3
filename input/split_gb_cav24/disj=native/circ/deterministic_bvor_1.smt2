; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/1/1/1 other 8/0/8/0; selectors 0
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
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int b_def_2_bit0)
(define-fun let2 () Int (- let1))
(define-fun let3 () Int (+ let2 let0))
(define-fun let4 () Int a_def_2_bit0)
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let5 let0))
(define-fun let7 () Int (* let6 let3))
(define-fun let8 () Int (- let7))
(define-fun let9 () Int (+ let8 let0))
(define-fun let10 () Int b_def_1_bit0)
(define-fun let11 () Int (- let10))
(define-fun let12 () Int (+ let11 let0))
(define-fun let13 () Int a_def_1_bit0)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let0))
(define-fun let16 () Int (* let15 let12))
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let0))
(define-fun let19 () Bool (= (mod (- let18 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Bool (= (mod (- let10 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (= (mod (- let13 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (and let21 let20))
(define-fun let23 () Bool (=> let22 let19))
(define-fun let24 () Bool (not let23))
(define-fun let13!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let4!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let1!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let15!p () (Poly Int) (PAdd let14!p let0!p))
(define-fun let11!p () (Poly Int) (PNeg let10!p))
(define-fun let12!p () (Poly Int) (PAdd let11!p let0!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let12!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let0!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd let5!p let0!p))
(define-fun let2!p () (Poly Int) (PNeg let1!p))
(define-fun let3!p () (Poly Int) (PAdd let2!p let0!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let3!p))
(define-fun let8!p () (Poly Int) (PNeg let7!p))
(define-fun let9!p () (Poly Int) (PAdd let8!p let0!p))
; native part
(assert (>= b_def_2_bit0 0)) ; native 0
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit0 0)) ; native 2
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_1_bit0 0)) ; native 4
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_1_bit0 0)) ; native 6
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let21) ; native 8
(assert let20) ; native 9
(assert (not let19)) ; native 10
; algebraic part
(assert (eqmodP1 let13!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let10!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (not (eqmodP1 let18!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 10
(check-sat)
(exit)
