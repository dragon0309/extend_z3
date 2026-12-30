; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-06v-004t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/0/1/0 other 20/0/20/0; selectors 6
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
(declare-fun c () Bool)
(declare-fun e () Bool)
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun d () Bool)
(declare-fun return_n3 () Int)
(declare-fun d_n1 () Int)
(declare-fun f_n4 () Int)
(declare-fun mul_n7 () Int)
(declare-fun c_n2 () Int)
(declare-fun e_n0 () Int)
(declare-fun mul_n8 () Int)
(declare-fun is_zero_inv_n9 () Int)
(declare-fun a_n6 () Int)
(declare-fun b_n5 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Bool f)
(define-fun let1 () Bool c)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Bool e)
(define-fun let4 () Bool (not let3))
(define-fun let5 () Bool a)
(define-fun let6 () Bool b)
(define-fun let7 () Bool (=> let6 let5))
(define-fun let8 () Bool d)
(define-fun let9 () Bool (and let8 let7 let4 let2))
(define-fun let10 () Int return_n3)
(define-fun let11 () Int 1)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Bool (= let12 let9))
(define-fun let14 () Int 0)
(define-fun let15 () Bool (= (mod (- let14 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (or let12 let15))
(define-fun let17 () Bool (and let16 let13))
(define-fun let18 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let19 () Int d_n1)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int f_n4)
(define-fun let22 () Int mul_n7)
(define-fun let23 () Int (* let22 let18))
(define-fun let24 () Int c_n2)
(define-fun let25 () Int e_n0)
(define-fun let26 () Int mul_n8)
(define-fun let27 () Int (+ let26 let25 let24 let23 let21 let20 let11))
(define-fun let28 () Int (* let10 let27))
(define-fun let29 () Bool (= (mod (- let28 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let10 let18))
(define-fun let31 () Int (+ let30 let11))
(define-fun let32 () Int is_zero_inv_n9)
(define-fun let33 () Int (* let32 let27))
(define-fun let34 () Bool (= (mod (- let33 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int a_n6)
(define-fun let36 () Int (* let35 let18))
(define-fun let37 () Int (+ let36 let11))
(define-fun let38 () Int b_n5)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int 2)
(define-fun let42 () Int (* let24 let41))
(define-fun let43 () Int (* let42 let21))
(define-fun let44 () Bool (= (mod (- let43 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (and let44 let40 let34 let29))
(define-fun let46 () Int (ite let5 let11 let14))
(define-fun let47 () Bool (= (mod (- let35 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (ite let1 let11 let14))
(define-fun let49 () Bool (= (mod (- let24 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (ite let6 let11 let14))
(define-fun let51 () Bool (= (mod (- let38 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (ite let0 let11 let14))
(define-fun let53 () Bool (= (mod (- let21 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (ite let8 let11 let14))
(define-fun let55 () Bool (= (mod (- let19 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (ite let3 let11 let14))
(define-fun let57 () Bool (= (mod (- let25 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Bool (and let57 let55 let53 let51 let49 let47))
(define-fun let59 () Bool (and let58 let45))
(define-fun let60 () Bool (=> let59 let17))
(define-fun let61 () Bool (not let60))
(define-fun let25!p () (Poly Int) (PConst e_n0))
(define-fun let11!p () (Poly Int) (PConst 1))
(define-fun let14!p () (Poly Int) (PConst 0))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_1) let11!p) (PMul (PSub (PConst 1) (PConst sel_1)) let14!p)))
(define-fun let19!p () (Poly Int) (PConst d_n1))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_2) let11!p) (PMul (PSub (PConst 1) (PConst sel_2)) let14!p)))
(define-fun let21!p () (Poly Int) (PConst f_n4))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_3) let11!p) (PMul (PSub (PConst 1) (PConst sel_3)) let14!p)))
(define-fun let38!p () (Poly Int) (PConst b_n5))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_4) let11!p) (PMul (PSub (PConst 1) (PConst sel_4)) let14!p)))
(define-fun let24!p () (Poly Int) (PConst c_n2))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_5) let11!p) (PMul (PSub (PConst 1) (PConst sel_5)) let14!p)))
(define-fun let35!p () (Poly Int) (PConst a_n6))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_6) let11!p) (PMul (PSub (PConst 1) (PConst sel_6)) let14!p)))
(define-fun let41!p () (Poly Int) (PConst 2))
(define-fun let42!p () (Poly Int) (PMul let24!p let41!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let21!p))
(define-fun let22!p () (Poly Int) (PConst mul_n7))
(define-fun let18!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let36!p () (Poly Int) (PMul let35!p let18!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let11!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let26!p () (Poly Int) (PConst mul_n8))
(define-fun let32!p () (Poly Int) (PConst is_zero_inv_n9))
(define-fun let23!p () (Poly Int) (PMul let22!p let18!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let26!p let25!p) let24!p) let23!p) let21!p) let20!p) let11!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let27!p))
(define-fun let10!p () (Poly Int) (PConst return_n3))
(define-fun let30!p () (Poly Int) (PMul let10!p let18!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let11!p))
(define-fun let28!p () (Poly Int) (PMul let10!p let27!p))
; native part
(assert (>= return_n3 0)) ; native 0
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= d_n1 0)) ; native 2
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= f_n4 0)) ; native 4
(assert (< f_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n7 0)) ; native 6
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= c_n2 0)) ; native 8
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= e_n0 0)) ; native 10
(assert (< e_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n8 0)) ; native 12
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= is_zero_inv_n9 0)) ; native 14
(assert (< is_zero_inv_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_n6 0)) ; native 16
(assert (< a_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_n5 0)) ; native 18
(assert (< b_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let57) ; native 20
(assert let55) ; native 21
(assert let53) ; native 22
(assert let51) ; native 23
(assert let49) ; native 24
(assert let47) ; native 25
(assert let44) ; native 26
(assert let40) ; native 27
(assert let34) ; native 28
(assert let29) ; native 29
(assert (not let17)) ; native 30
; selector definitions
(assert (= sel_1 (ite let3 1 0))) ; def sel_1
(assert (= sel_2 (ite let8 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let6 1 0))) ; def sel_4
(assert (= sel_5 (ite let1 1 0))) ; def sel_5
(assert (= sel_6 (ite let5 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let25!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let19!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let21!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let38!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let24!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let35!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let43!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let39!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let33!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let28!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
