; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-02v-001t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/0/1/0 other 8/0/8/0; selectors 2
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
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun out () Int)
(declare-fun _2 () Int)
(declare-fun _1 () Int)
(declare-fun _0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool a)
(define-fun let2 () Bool (and let1 let0))
(define-fun let3 () Int out)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int 0)
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (or let5 let8))
(define-fun let10 () Bool (and let9 let6))
(define-fun let11 () Int _2)
(define-fun let12 () Bool (= (mod (- let11 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int _1)
(define-fun let14 () Int _0)
(define-fun let15 () Int (* let14 let13))
(define-fun let16 () Bool (= (mod (- let15 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int (* let13 let13))
(define-fun let18 () Bool (= (mod (- let17 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int (* let14 let14))
(define-fun let20 () Bool (= (mod (- let19 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let18 let16 let12))
(define-fun let22 () Int (ite let0 let4 let7))
(define-fun let23 () Bool (= (mod (- let13 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int (ite let1 let4 let7))
(define-fun let25 () Bool (= (mod (- let14 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let23))
(define-fun let27 () Bool (and let26 let21))
(define-fun let28 () Bool (=> let27 let10))
(define-fun let29 () Bool (not let28))
(define-fun let14!p () (Poly Int) (PConst _0))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let7!p () (Poly Int) (PConst 0))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let7!p)))
(define-fun let13!p () (Poly Int) (PConst _1))
(define-fun let22!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let7!p)))
(define-fun let19!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let17!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let13!p))
(define-fun let11!p () (Poly Int) (PConst _2))
(define-fun let3!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _2 0)) ; native 2
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _1 0)) ; native 4
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _0 0)) ; native 6
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let25) ; native 8
(assert let23) ; native 9
(assert let20) ; native 10
(assert let18) ; native 11
(assert let16) ; native 12
(assert let12) ; native 13
(assert (not let10)) ; native 14
; selector definitions
(assert (= sel_1 (ite let1 1 0))) ; def sel_1
(assert (= sel_2 (ite let0 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let14!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let13!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (eqmodP1 let19!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let17!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let15!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let11!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
