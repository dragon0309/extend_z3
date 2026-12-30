; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-02v-002t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 5/5/5/5 disj 0/0/0/0 neg 1/0/1/0 other 8/0/8/0; selectors 2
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
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun out () Int)
(declare-fun _3 () Int)
(declare-fun _0 () Int)
(declare-fun _1 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool a)
(define-fun let1 () Bool (not let0))
(define-fun let2 () Bool b)
(define-fun let3 () Bool (and let2 let1))
(define-fun let4 () Int out)
(define-fun let5 () Int 1)
(define-fun let6 () Bool (= (mod (- let5 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let7 () Bool (= let6 let3))
(define-fun let8 () Int 0)
(define-fun let9 () Bool (= (mod (- let8 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Bool (or let6 let9))
(define-fun let11 () Bool (and let10 let7))
(define-fun let12 () Int _3)
(define-fun let13 () Bool (= (mod (- let12 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let15 () Int _0)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int (+ let16 let5))
(define-fun let18 () Int _1)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int (* let15 let15))
(define-fun let22 () Bool (= (mod (- let21 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (and let22 let20 let13))
(define-fun let24 () Int (ite let0 let5 let8))
(define-fun let25 () Bool (= (mod (- let15 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (ite let2 let5 let8))
(define-fun let27 () Bool (= (mod (- let18 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (and let27 let25))
(define-fun let29 () Bool (and let28 let23))
(define-fun let30 () Bool (=> let29 let11))
(define-fun let31 () Bool (not let30))
(define-fun let18!p () (Poly Int) (PConst _1))
(define-fun let5!p () (Poly Int) (PConst 1))
(define-fun let8!p () (Poly Int) (PConst 0))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_1) let5!p) (PMul (PSub (PConst 1) (PConst sel_1)) let8!p)))
(define-fun let15!p () (Poly Int) (PConst _0))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_2) let5!p) (PMul (PSub (PConst 1) (PConst sel_2)) let8!p)))
(define-fun let21!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let14!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let5!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let12!p () (Poly Int) (PConst _3))
(define-fun let4!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _3 0)) ; native 2
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _0 0)) ; native 4
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _1 0)) ; native 6
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let27) ; native 8
(assert let25) ; native 9
(assert let22) ; native 10
(assert let20) ; native 11
(assert let13) ; native 12
(assert (not let11)) ; native 13
; selector definitions
(assert (= sel_1 (ite let2 1 0))) ; def sel_1
(assert (= sel_2 (ite let0 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let18!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let15!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (eqmodP1 let21!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let19!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let12!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
