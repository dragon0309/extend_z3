; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-04v-002t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 7/7/7/7 disj 0/0/0/0 neg 1/0/1/0 other 14/0/14/0; selectors 4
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
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun return_n2 () Int)
(declare-fun a_n4 () Int)
(declare-fun mul_n6 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n5 () Int)
(declare-fun c_n1 () Int)
(declare-fun b_n3 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Bool a)
(define-fun let1 () Bool (not let0))
(define-fun let2 () Bool d)
(define-fun let3 () Bool c)
(define-fun let4 () Bool b)
(define-fun let5 () Bool (and let4 let3 let2 let1))
(define-fun let6 () Int return_n2)
(define-fun let7 () Int 1)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (= let8 let5))
(define-fun let10 () Int 0)
(define-fun let11 () Bool (= (mod (- let10 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Bool (or let8 let11))
(define-fun let13 () Bool (and let12 let9))
(define-fun let14 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let15 () Int a_n4)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int (+ let16 let7))
(define-fun let18 () Int mul_n6)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int d_n0)
(define-fun let22 () Int mul_n5)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Bool (= (mod (- let23 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int c_n1)
(define-fun let26 () Int b_n3)
(define-fun let27 () Int (* let26 let25))
(define-fun let28 () Bool (= (mod (- let27 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Bool (and let28 let24 let20))
(define-fun let30 () Int (ite let3 let7 let10))
(define-fun let31 () Bool (= (mod (- let25 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int (ite let0 let7 let10))
(define-fun let33 () Bool (= (mod (- let15 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (ite let2 let7 let10))
(define-fun let35 () Bool (= (mod (- let21 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int (ite let4 let7 let10))
(define-fun let37 () Bool (= (mod (- let26 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Bool (and let37 let35 let33 let31))
(define-fun let39 () Bool (and let38 let29))
(define-fun let40 () Bool (=> let39 let13))
(define-fun let41 () Bool (not let40))
(define-fun let26!p () (Poly Int) (PConst b_n3))
(define-fun let7!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_1) let7!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let21!p () (Poly Int) (PConst d_n0))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_2) let7!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let15!p () (Poly Int) (PConst a_n4))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_3) let7!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let25!p () (Poly Int) (PConst c_n1))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_4) let7!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let25!p))
(define-fun let22!p () (Poly Int) (PConst mul_n5))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let18!p () (Poly Int) (PConst mul_n6))
(define-fun let14!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let7!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let6!p () (Poly Int) (PConst return_n2))
; native part
(assert (>= return_n2 0)) ; native 0
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_n4 0)) ; native 2
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n6 0)) ; native 4
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= d_n0 0)) ; native 6
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n5 0)) ; native 8
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= c_n1 0)) ; native 10
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_n3 0)) ; native 12
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let37) ; native 14
(assert let35) ; native 15
(assert let33) ; native 16
(assert let31) ; native 17
(assert let28) ; native 18
(assert let24) ; native 19
(assert let20) ; native 20
(assert (not let13)) ; native 21
; selector definitions
(assert (= sel_1 (ite let4 1 0))) ; def sel_1
(assert (= sel_2 (ite let2 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let3 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let26!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let21!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let15!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let25!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let27!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let23!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let19!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
