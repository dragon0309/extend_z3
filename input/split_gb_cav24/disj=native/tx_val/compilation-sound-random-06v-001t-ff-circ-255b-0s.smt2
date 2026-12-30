; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-06v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 7/7/7/7 disj 0/0/0/0 neg 1/0/1/0 other 16/0/16/0; selectors 6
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
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun return_n3 () Int)
(declare-fun a_n6 () Int)
(declare-fun d_n1 () Int)
(declare-fun f_n4 () Int)
(declare-fun c_n2 () Int)
(declare-fun b_n5 () Int)
(declare-fun e_n0 () Int)
(declare-fun is_zero_inv_n7 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Bool f)
(define-fun let1 () Bool e)
(define-fun let2 () Bool d)
(define-fun let3 () Bool c)
(define-fun let4 () Bool b)
(define-fun let5 () Bool a)
(define-fun let6 () Bool (and let5 let4 let3 let2 let1 let0))
(define-fun let7 () Int return_n3)
(define-fun let8 () Int 1)
(define-fun let9 () Bool (= (mod (- let8 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Bool (= let9 let6))
(define-fun let11 () Int 0)
(define-fun let12 () Bool (= (mod (- let11 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Bool (or let9 let12))
(define-fun let14 () Bool (and let13 let10))
(define-fun let15 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let16 () Int (* let7 let15))
(define-fun let17 () Int (+ let16 let8))
(define-fun let18 () Int 6)
(define-fun let19 () Int a_n6)
(define-fun let20 () Int (* let19 let15))
(define-fun let21 () Int d_n1)
(define-fun let22 () Int (* let21 let15))
(define-fun let23 () Int f_n4)
(define-fun let24 () Int (* let23 let15))
(define-fun let25 () Int c_n2)
(define-fun let26 () Int (* let25 let15))
(define-fun let27 () Int b_n5)
(define-fun let28 () Int (* let27 let15))
(define-fun let29 () Int e_n0)
(define-fun let30 () Int (* let29 let15))
(define-fun let31 () Int (+ let30 let28 let26 let24 let22 let20 let18))
(define-fun let32 () Int is_zero_inv_n7)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (ite let1 let8 let11))
(define-fun let36 () Bool (= (mod (- let29 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (ite let4 let8 let11))
(define-fun let38 () Bool (= (mod (- let27 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (ite let2 let8 let11))
(define-fun let40 () Bool (= (mod (- let21 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (ite let5 let8 let11))
(define-fun let42 () Bool (= (mod (- let19 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (ite let3 let8 let11))
(define-fun let44 () Bool (= (mod (- let25 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (ite let0 let8 let11))
(define-fun let46 () Bool (= (mod (- let23 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (and let46 let44 let42 let40 let38 let36))
(define-fun let48 () Bool (and let47 let34))
(define-fun let49 () Bool (=> let48 let14))
(define-fun let50 () Bool (not let49))
(define-fun let23!p () (Poly Int) (PConst f_n4))
(define-fun let8!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_1) let8!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let25!p () (Poly Int) (PConst c_n2))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_2) let8!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let19!p () (Poly Int) (PConst a_n6))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_3) let8!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let21!p () (Poly Int) (PConst d_n1))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_4) let8!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let27!p () (Poly Int) (PConst b_n5))
(define-fun let37!p () (Poly Int) (PAdd (PMul (PConst sel_5) let8!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let29!p () (Poly Int) (PConst e_n0))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_6) let8!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let32!p () (Poly Int) (PConst is_zero_inv_n7))
(define-fun let15!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let30!p () (Poly Int) (PMul let29!p let15!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let15!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let15!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let15!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let15!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let15!p))
(define-fun let18!p () (Poly Int) (PConst 6))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let28!p) let26!p) let24!p) let22!p) let20!p) let18!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let7!p () (Poly Int) (PConst return_n3))
(define-fun let16!p () (Poly Int) (PMul let7!p let15!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let8!p))
; native part
(assert (>= return_n3 0)) ; native 0
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_n6 0)) ; native 2
(assert (< a_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n1 0)) ; native 4
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= f_n4 0)) ; native 6
(assert (< f_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= c_n2 0)) ; native 8
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_n5 0)) ; native 10
(assert (< b_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= e_n0 0)) ; native 12
(assert (< e_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= is_zero_inv_n7 0)) ; native 14
(assert (< is_zero_inv_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let46) ; native 16
(assert let44) ; native 17
(assert let42) ; native 18
(assert let40) ; native 19
(assert let38) ; native 20
(assert let36) ; native 21
(assert let34) ; native 22
(assert (not let14)) ; native 23
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let3 1 0))) ; def sel_2
(assert (= sel_3 (ite let5 1 0))) ; def sel_3
(assert (= sel_4 (ite let2 1 0))) ; def sel_4
(assert (= sel_5 (ite let4 1 0))) ; def sel_5
(assert (= sel_6 (ite let1 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let23!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let25!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let19!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let21!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let27!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let29!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let33!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
