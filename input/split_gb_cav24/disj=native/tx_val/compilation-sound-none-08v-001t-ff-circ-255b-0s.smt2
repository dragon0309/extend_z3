; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-08v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/0/1/0 other 20/0/20/0; selectors 8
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
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun return_n5 () Int)
(declare-fun d_n3 () Int)
(declare-fun h_n6 () Int)
(declare-fun e_n2 () Int)
(declare-fun a_n8 () Int)
(declare-fun f_n1 () Int)
(declare-fun c_n4 () Int)
(declare-fun g_n7 () Int)
(declare-fun b_n0 () Int)
(declare-fun is_zero_inv_n9 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool h)
(define-fun let1 () Bool g)
(define-fun let2 () Bool f)
(define-fun let3 () Bool e)
(define-fun let4 () Bool d)
(define-fun let5 () Bool c)
(define-fun let6 () Bool b)
(define-fun let7 () Bool a)
(define-fun let8 () Bool (or let7 let6 let5 let4 let3 let2 let1 let0))
(define-fun let9 () Int return_n5)
(define-fun let10 () Int 1)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Bool (= let11 let8))
(define-fun let13 () Int 0)
(define-fun let14 () Bool (= (mod (- let13 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Bool (or let11 let14))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int d_n3)
(define-fun let18 () Int h_n6)
(define-fun let19 () Int e_n2)
(define-fun let20 () Int a_n8)
(define-fun let21 () Int f_n1)
(define-fun let22 () Int c_n4)
(define-fun let23 () Int g_n7)
(define-fun let24 () Int b_n0)
(define-fun let25 () Int (+ let24 let23 let22 let21 let20 let19 let18 let17))
(define-fun let26 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let27 () Int (* let9 let26))
(define-fun let28 () Int (+ let27 let10))
(define-fun let29 () Int (* let28 let25))
(define-fun let30 () Bool (= (mod (- let29 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int is_zero_inv_n9)
(define-fun let32 () Int (* let31 let25))
(define-fun let33 () Bool (= (mod (- let32 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (and let33 let30))
(define-fun let35 () Int (ite let1 let10 let13))
(define-fun let36 () Bool (= (mod (- let23 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (ite let2 let10 let13))
(define-fun let38 () Bool (= (mod (- let21 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (ite let4 let10 let13))
(define-fun let40 () Bool (= (mod (- let17 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (ite let6 let10 let13))
(define-fun let42 () Bool (= (mod (- let24 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (ite let7 let10 let13))
(define-fun let44 () Bool (= (mod (- let20 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (ite let0 let10 let13))
(define-fun let46 () Bool (= (mod (- let18 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (ite let5 let10 let13))
(define-fun let48 () Bool (= (mod (- let22 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (ite let3 let10 let13))
(define-fun let50 () Bool (= (mod (- let19 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let48 let46 let44 let42 let40 let38 let36))
(define-fun let52 () Bool (and let51 let34))
(define-fun let53 () Bool (=> let52 let16))
(define-fun let54 () Bool (not let53))
(define-fun let19!p () (Poly Int) (PConst e_n2))
(define-fun let10!p () (Poly Int) (PConst 1))
(define-fun let13!p () (Poly Int) (PConst 0))
(define-fun let49!p () (Poly Int) (PAdd (PMul (PConst sel_1) let10!p) (PMul (PSub (PConst 1) (PConst sel_1)) let13!p)))
(define-fun let22!p () (Poly Int) (PConst c_n4))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_2) let10!p) (PMul (PSub (PConst 1) (PConst sel_2)) let13!p)))
(define-fun let18!p () (Poly Int) (PConst h_n6))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_3) let10!p) (PMul (PSub (PConst 1) (PConst sel_3)) let13!p)))
(define-fun let20!p () (Poly Int) (PConst a_n8))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_4) let10!p) (PMul (PSub (PConst 1) (PConst sel_4)) let13!p)))
(define-fun let24!p () (Poly Int) (PConst b_n0))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_5) let10!p) (PMul (PSub (PConst 1) (PConst sel_5)) let13!p)))
(define-fun let17!p () (Poly Int) (PConst d_n3))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_6) let10!p) (PMul (PSub (PConst 1) (PConst sel_6)) let13!p)))
(define-fun let21!p () (Poly Int) (PConst f_n1))
(define-fun let37!p () (Poly Int) (PAdd (PMul (PConst sel_7) let10!p) (PMul (PSub (PConst 1) (PConst sel_7)) let13!p)))
(define-fun let23!p () (Poly Int) (PConst g_n7))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_8) let10!p) (PMul (PSub (PConst 1) (PConst sel_8)) let13!p)))
(define-fun let31!p () (Poly Int) (PConst is_zero_inv_n9))
(define-fun let25!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let24!p let23!p) let22!p) let21!p) let20!p) let19!p) let18!p) let17!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let25!p))
(define-fun let9!p () (Poly Int) (PConst return_n5))
(define-fun let26!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let27!p () (Poly Int) (PMul let9!p let26!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let10!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let25!p))
; native part
(assert (>= return_n5 0)) ; native 0
(assert (< return_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= d_n3 0)) ; native 2
(assert (< d_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= h_n6 0)) ; native 4
(assert (< h_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= e_n2 0)) ; native 6
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_n8 0)) ; native 8
(assert (< a_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= f_n1 0)) ; native 10
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n4 0)) ; native 12
(assert (< c_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= g_n7 0)) ; native 14
(assert (< g_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_n0 0)) ; native 16
(assert (< b_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= is_zero_inv_n9 0)) ; native 18
(assert (< is_zero_inv_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let50) ; native 20
(assert let48) ; native 21
(assert let46) ; native 22
(assert let44) ; native 23
(assert let42) ; native 24
(assert let40) ; native 25
(assert let38) ; native 26
(assert let36) ; native 27
(assert let33) ; native 28
(assert let30) ; native 29
(assert (not let16)) ; native 30
; selector definitions
(assert (= sel_1 (ite let3 1 0))) ; def sel_1
(assert (= sel_2 (ite let5 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let7 1 0))) ; def sel_4
(assert (= sel_5 (ite let6 1 0))) ; def sel_5
(assert (= sel_6 (ite let4 1 0))) ; def sel_6
(assert (= sel_7 (ite let2 1 0))) ; def sel_7
(assert (= sel_8 (ite let1 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let19!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let22!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let18!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let20!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let24!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let17!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let21!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let23!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let32!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let29!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(check-sat)
(exit)
