; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_1.smt2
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
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int a_def_2_bit0)
(define-fun let2 () Int b_def_2_bit0)
(define-fun let3 () Int (* let2 let1 let0))
(define-fun let4 () Int (- let3))
(define-fun let5 () Int (+ let2 let1 let4))
(define-fun let6 () Int a_def_1_bit0)
(define-fun let7 () Int b_def_1_bit0)
(define-fun let8 () Int (* let7 let6 let0))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let7 let6 let9))
(define-fun let11 () Bool (= (mod (- let10 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Bool (= (mod (- let7 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Bool (= (mod (- let6 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Bool (and let13 let12))
(define-fun let15 () Bool (=> let14 let11))
(define-fun let16 () Bool (not let15))
(define-fun let6!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let1!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let8!p () (Poly Int) (PMul (PMul let7!p let6!p) let0!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd let7!p let6!p) let9!p))
(define-fun let3!p () (Poly Int) (PMul (PMul let2!p let1!p) let0!p))
(define-fun let4!p () (Poly Int) (PNeg let3!p))
(define-fun let5!p () (Poly Int) (PAdd (PAdd let2!p let1!p) let4!p))
; native part
(assert (>= a_def_2_bit0 0)) ; native 0
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit0 0)) ; native 2
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_1_bit0 0)) ; native 4
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit0 0)) ; native 6
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let13) ; native 8
(assert let12) ; native 9
(assert (not let11)) ; native 10
; algebraic part
(assert (eqmodP1 let6!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let7!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (not (eqmodP1 let10!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 10
(check-sat)
(exit)
