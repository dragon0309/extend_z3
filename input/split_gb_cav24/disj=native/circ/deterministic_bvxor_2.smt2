; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/1/1/1 other 16/0/16/0; selectors 0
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
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int a_def_2_bit1)
(define-fun let2 () Int b_def_2_bit1)
(define-fun let3 () Int (* let2 let1 let0))
(define-fun let4 () Int (- let3))
(define-fun let5 () Int (+ let2 let1 let4))
(define-fun let6 () Int (* let5 let0))
(define-fun let7 () Int a_def_2_bit0)
(define-fun let8 () Int b_def_2_bit0)
(define-fun let9 () Int (* let8 let7 let0))
(define-fun let10 () Int (- let9))
(define-fun let11 () Int (+ let8 let7 let10))
(define-fun let12 () Int (+ let11 let6))
(define-fun let13 () Int a_def_1_bit1)
(define-fun let14 () Int b_def_1_bit1)
(define-fun let15 () Int (* let14 let13 let0))
(define-fun let16 () Int (- let15))
(define-fun let17 () Int (+ let14 let13 let16))
(define-fun let18 () Int (* let17 let0))
(define-fun let19 () Int a_def_1_bit0)
(define-fun let20 () Int b_def_1_bit0)
(define-fun let21 () Int (* let20 let19 let0))
(define-fun let22 () Int (- let21))
(define-fun let23 () Int (+ let20 let19 let22))
(define-fun let24 () Int (+ let23 let18))
(define-fun let25 () Bool (= (mod (- let24 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (= (mod (- let14 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Bool (= (mod (- let20 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (and let27 let26))
(define-fun let29 () Bool (= (mod (- let13 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (= (mod (- let19 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let29))
(define-fun let32 () Bool (and let31 let28))
(define-fun let33 () Bool (=> let32 let25))
(define-fun let34 () Bool (not let33))
(define-fun let19!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let7!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let13!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let1!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let20!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let8!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let14!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let21!p () (Poly Int) (PMul (PMul let20!p let19!p) let0!p))
(define-fun let22!p () (Poly Int) (PNeg let21!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd let20!p let19!p) let22!p))
(define-fun let15!p () (Poly Int) (PMul (PMul let14!p let13!p) let0!p))
(define-fun let16!p () (Poly Int) (PNeg let15!p))
(define-fun let17!p () (Poly Int) (PAdd (PAdd let14!p let13!p) let16!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let24!p () (Poly Int) (PAdd let23!p let18!p))
(define-fun let9!p () (Poly Int) (PMul (PMul let8!p let7!p) let0!p))
(define-fun let10!p () (Poly Int) (PNeg let9!p))
(define-fun let11!p () (Poly Int) (PAdd (PAdd let8!p let7!p) let10!p))
(define-fun let3!p () (Poly Int) (PMul (PMul let2!p let1!p) let0!p))
(define-fun let4!p () (Poly Int) (PNeg let3!p))
(define-fun let5!p () (Poly Int) (PAdd (PAdd let2!p let1!p) let4!p))
(define-fun let6!p () (Poly Int) (PMul let5!p let0!p))
(define-fun let12!p () (Poly Int) (PAdd let11!p let6!p))
; native part
(assert (>= a_def_2_bit1 0)) ; native 0
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit1 0)) ; native 2
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit0 0)) ; native 4
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit0 0)) ; native 6
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_1_bit1 0)) ; native 8
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit1 0)) ; native 10
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_1_bit0 0)) ; native 12
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit0 0)) ; native 14
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let30) ; native 16
(assert let29) ; native 17
(assert let27) ; native 18
(assert let26) ; native 19
(assert (not let25)) ; native 20
; algebraic part
(assert (eqmodP1 let19!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let13!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let20!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let14!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (not (eqmodP1 let24!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 20
(check-sat)
(exit)
