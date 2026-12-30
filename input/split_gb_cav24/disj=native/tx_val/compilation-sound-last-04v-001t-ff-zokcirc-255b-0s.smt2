; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-04v-001t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/0/1/0 other 14/0/14/0; selectors 4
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
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun return_n2 () Int)
(declare-fun mul_n6 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n5 () Int)
(declare-fun b_n3 () Int)
(declare-fun a_n4 () Int)
(declare-fun d_n0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Bool d)
(define-fun let1 () Bool c)
(define-fun let2 () Bool b)
(define-fun let3 () Bool a)
(define-fun let4 () Bool (and let3 let2 let1 let0))
(define-fun let5 () Int return_n2)
(define-fun let6 () Int 1)
(define-fun let7 () Bool (= (mod (- let6 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let8 () Bool (= let7 let4))
(define-fun let9 () Int 0)
(define-fun let10 () Bool (= (mod (- let9 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Bool (or let7 let10))
(define-fun let12 () Bool (and let11 let8))
(define-fun let13 () Int mul_n6)
(define-fun let14 () Int c_n1)
(define-fun let15 () Int mul_n5)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Bool (= (mod (- let16 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_n3)
(define-fun let19 () Int a_n4)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Bool (= (mod (- let20 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (and let21 let17))
(define-fun let23 () Int (ite let1 let6 let9))
(define-fun let24 () Bool (= (mod (- let14 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int (ite let2 let6 let9))
(define-fun let26 () Bool (= (mod (- let18 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int (ite let0 let6 let9))
(define-fun let28 () Int d_n0)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (ite let3 let6 let9))
(define-fun let31 () Bool (= (mod (- let19 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Bool (and let31 let29 let26 let24))
(define-fun let33 () Bool (and let32 let22))
(define-fun let34 () Bool (=> let33 let12))
(define-fun let35 () Bool (not let34))
(define-fun let19!p () (Poly Int) (PConst a_n4))
(define-fun let6!p () (Poly Int) (PConst 1))
(define-fun let9!p () (Poly Int) (PConst 0))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_1) let6!p) (PMul (PSub (PConst 1) (PConst sel_1)) let9!p)))
(define-fun let28!p () (Poly Int) (PConst d_n0))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_2) let6!p) (PMul (PSub (PConst 1) (PConst sel_2)) let9!p)))
(define-fun let18!p () (Poly Int) (PConst b_n3))
(define-fun let25!p () (Poly Int) (PAdd (PMul (PConst sel_3) let6!p) (PMul (PSub (PConst 1) (PConst sel_3)) let9!p)))
(define-fun let14!p () (Poly Int) (PConst c_n1))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_4) let6!p) (PMul (PSub (PConst 1) (PConst sel_4)) let9!p)))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let15!p () (Poly Int) (PConst mul_n5))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PConst mul_n6))
; native part
(assert (>= return_n2 0)) ; native 0
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n6 0)) ; native 2
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= c_n1 0)) ; native 4
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n5 0)) ; native 6
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_n3 0)) ; native 8
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_n4 0)) ; native 10
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= d_n0 0)) ; native 12
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let31) ; native 14
(assert let29) ; native 15
(assert let26) ; native 16
(assert let24) ; native 17
(assert let21) ; native 18
(assert let17) ; native 19
(assert (not let12)) ; native 20
; selector definitions
(assert (= sel_1 (ite let3 1 0))) ; def sel_1
(assert (= sel_2 (ite let0 1 0))) ; def sel_2
(assert (= sel_3 (ite let2 1 0))) ; def sel_3
(assert (= sel_4 (ite let1 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let19!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let18!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let14!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let20!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let16!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
