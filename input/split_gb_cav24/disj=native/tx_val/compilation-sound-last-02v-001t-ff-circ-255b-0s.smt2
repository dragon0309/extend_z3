; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-02v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 3/3/3/3 disj 0/0/0/0 neg 1/0/1/0 other 6/0/6/0; selectors 2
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
(declare-fun return_n0 () Int)
(declare-fun b_n1 () Int)
(declare-fun a_n2 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool a)
(define-fun let2 () Bool (and let1 let0))
(define-fun let3 () Int return_n0)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int 0)
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (or let5 let8))
(define-fun let10 () Bool (and let9 let6))
(define-fun let11 () Int b_n1)
(define-fun let12 () Int a_n2)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int (ite let1 let4 let7))
(define-fun let16 () Bool (= (mod (- let12 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int (ite let0 let4 let7))
(define-fun let18 () Bool (= (mod (- let11 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Bool (and let18 let16))
(define-fun let20 () Bool (and let19 let14))
(define-fun let21 () Bool (=> let20 let10))
(define-fun let22 () Bool (not let21))
(define-fun let11!p () (Poly Int) (PConst b_n1))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let7!p () (Poly Int) (PConst 0))
(define-fun let17!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let7!p)))
(define-fun let12!p () (Poly Int) (PConst a_n2))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let7!p)))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let3!p () (Poly Int) (PConst return_n0))
; native part
(assert (>= return_n0 0)) ; native 0
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_n1 0)) ; native 2
(assert (< b_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_n2 0)) ; native 4
(assert (< a_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert let18) ; native 6
(assert let16) ; native 7
(assert let14) ; native 8
(assert (not let10)) ; native 9
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let1 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let11!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 6
(assert (eqmodP1 let12!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 7
(assert (eqmodP1 let13!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
