; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-08v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun d_n3_alt () Int)
(declare-fun h_n6_alt () Int)
(declare-fun e_n2_alt () Int)
(declare-fun a_n8_alt () Int)
(declare-fun f_n1_alt () Int)
(declare-fun c_n4_alt () Int)
(declare-fun g_n7_alt () Int)
(declare-fun b_n0_alt () Int)
(declare-fun return_n5_alt () Int)
(declare-fun is_zero_inv_n9_alt () Int)
(declare-fun d_n3 () Int)
(declare-fun h_n6 () Int)
(declare-fun e_n2 () Int)
(declare-fun a_n8 () Int)
(declare-fun f_n1 () Int)
(declare-fun c_n4 () Int)
(declare-fun g_n7 () Int)
(declare-fun b_n0 () Int)
(declare-fun return_n5 () Int)
(declare-fun is_zero_inv_n9 () Int)
(define-fun let0 () Int 0)
(define-fun let1 () Int d_n3_alt)
(define-fun let2 () Int h_n6_alt)
(define-fun let3 () Int e_n2_alt)
(define-fun let4 () Int a_n8_alt)
(define-fun let5 () Int f_n1_alt)
(define-fun let6 () Int c_n4_alt)
(define-fun let7 () Int g_n7_alt)
(define-fun let8 () Int b_n0_alt)
(define-fun let9 () Int (+ let8 let7 let6 let5 let4 let3 let2 let1))
(define-fun let10 () Int 1)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let12 () Int return_n5_alt)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Int (+ let13 let10))
(define-fun let15 () Int (* let14 let9))
(define-fun let16 () Bool (= (mod (- let15 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int is_zero_inv_n9_alt)
(define-fun let18 () Int (* let17 let9))
(define-fun let19 () Bool (= (mod (- let18 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Bool (and let19 let16))
(define-fun let21 () Int d_n3)
(define-fun let22 () Int h_n6)
(define-fun let23 () Int e_n2)
(define-fun let24 () Int a_n8)
(define-fun let25 () Int f_n1)
(define-fun let26 () Int c_n4)
(define-fun let27 () Int g_n7)
(define-fun let28 () Int b_n0)
(define-fun let29 () Int (+ let28 let27 let26 let25 let24 let23 let22 let21))
(define-fun let30 () Int return_n5)
(define-fun let31 () Int (* let30 let11))
(define-fun let32 () Int (+ let31 let10))
(define-fun let33 () Int (* let32 let29))
(define-fun let34 () Bool (= (mod (- let33 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int is_zero_inv_n9)
(define-fun let36 () Int (* let35 let29))
(define-fun let37 () Bool (= (mod (- let36 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Bool (and let37 let34))
(define-fun let39 () Bool (= (mod (- let30 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (not let39))
(define-fun let41 () Bool (= (mod (- let28 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (= (mod (- let27 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (= (mod (- let26 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (= (mod (- let23 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (= (mod (- let25 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (= (mod (- let21 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (= (mod (- let22 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Bool (= (mod (- let24 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Bool (and let48 let47 let46 let45 let44 let43 let42 let41))
(define-fun let50 () Bool (and let49 let40 let38 let20))
(define-fun let24!p () (Poly Int) (PConst a_n8))
(define-fun let4!p () (Poly Int) (PConst a_n8_alt))
(define-fun let22!p () (Poly Int) (PConst h_n6))
(define-fun let2!p () (Poly Int) (PConst h_n6_alt))
(define-fun let21!p () (Poly Int) (PConst d_n3))
(define-fun let1!p () (Poly Int) (PConst d_n3_alt))
(define-fun let25!p () (Poly Int) (PConst f_n1))
(define-fun let5!p () (Poly Int) (PConst f_n1_alt))
(define-fun let23!p () (Poly Int) (PConst e_n2))
(define-fun let3!p () (Poly Int) (PConst e_n2_alt))
(define-fun let26!p () (Poly Int) (PConst c_n4))
(define-fun let6!p () (Poly Int) (PConst c_n4_alt))
(define-fun let27!p () (Poly Int) (PConst g_n7))
(define-fun let7!p () (Poly Int) (PConst g_n7_alt))
(define-fun let28!p () (Poly Int) (PConst b_n0))
(define-fun let8!p () (Poly Int) (PConst b_n0_alt))
(define-fun let30!p () (Poly Int) (PConst return_n5))
(define-fun let12!p () (Poly Int) (PConst return_n5_alt))
(define-fun let35!p () (Poly Int) (PConst is_zero_inv_n9))
(define-fun let29!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let28!p let27!p) let26!p) let25!p) let24!p) let23!p) let22!p) let21!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let29!p))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let31!p () (Poly Int) (PMul let30!p let11!p))
(define-fun let10!p () (Poly Int) (PConst 1))
(define-fun let32!p () (Poly Int) (PAdd let31!p let10!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let29!p))
(define-fun let0!p () (Poly Int) (PConst 0))
(define-fun let17!p () (Poly Int) (PConst is_zero_inv_n9_alt))
(define-fun let9!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let8!p let7!p) let6!p) let5!p) let4!p) let3!p) let2!p) let1!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let9!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let14!p () (Poly Int) (PAdd let13!p let10!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let9!p))
; native part
(assert (>= d_n3_alt 0)) ; native 0
(assert (< d_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= h_n6_alt 0)) ; native 2
(assert (< h_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= e_n2_alt 0)) ; native 4
(assert (< e_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_n8_alt 0)) ; native 6
(assert (< a_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= f_n1_alt 0)) ; native 8
(assert (< f_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= c_n4_alt 0)) ; native 10
(assert (< c_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= g_n7_alt 0)) ; native 12
(assert (< g_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_n0_alt 0)) ; native 14
(assert (< b_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= return_n5_alt 0)) ; native 16
(assert (< return_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= is_zero_inv_n9_alt 0)) ; native 18
(assert (< is_zero_inv_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= d_n3 0)) ; native 20
(assert (< d_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= h_n6 0)) ; native 22
(assert (< h_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= e_n2 0)) ; native 24
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_n8 0)) ; native 26
(assert (< a_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= f_n1 0)) ; native 28
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n4 0)) ; native 30
(assert (< c_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= g_n7 0)) ; native 32
(assert (< g_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_n0 0)) ; native 34
(assert (< b_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= return_n5 0)) ; native 36
(assert (< return_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= is_zero_inv_n9 0)) ; native 38
(assert (< is_zero_inv_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let48) ; native 40
(assert let47) ; native 41
(assert let46) ; native 42
(assert let45) ; native 43
(assert let44) ; native 44
(assert let43) ; native 45
(assert let42) ; native 46
(assert let41) ; native 47
(assert let40) ; native 48
(assert let37) ; native 49
(assert let34) ; native 50
(assert let19) ; native 51
(assert let16) ; native 52
; algebraic part
(assert (eqmodP1 let24!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let22!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let21!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let25!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let23!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let26!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let27!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let28!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (not (eqmodP1 let30!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 48
(assert (eqmodP1 let36!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let33!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let18!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let15!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(check-sat)
(exit)
