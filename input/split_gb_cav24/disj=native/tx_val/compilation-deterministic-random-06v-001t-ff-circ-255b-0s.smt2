; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-06v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/1/1/1 other 32/0/32/0; selectors 0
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
(declare-fun return_n3_alt () Int)
(declare-fun a_n6_alt () Int)
(declare-fun d_n1_alt () Int)
(declare-fun f_n4_alt () Int)
(declare-fun c_n2_alt () Int)
(declare-fun b_n5_alt () Int)
(declare-fun e_n0_alt () Int)
(declare-fun is_zero_inv_n7_alt () Int)
(declare-fun return_n3 () Int)
(declare-fun a_n6 () Int)
(declare-fun d_n1 () Int)
(declare-fun f_n4 () Int)
(declare-fun c_n2 () Int)
(declare-fun b_n5 () Int)
(declare-fun e_n0 () Int)
(declare-fun is_zero_inv_n7 () Int)
(define-fun let0 () Int return_n3_alt)
(define-fun let1 () Int a_n6_alt)
(define-fun let2 () Int d_n1_alt)
(define-fun let3 () Int f_n4_alt)
(define-fun let4 () Int c_n2_alt)
(define-fun let5 () Int b_n5_alt)
(define-fun let6 () Int e_n0_alt)
(define-fun let7 () Int (+ let6 let5 let4 let3 let2 let1))
(define-fun let8 () Int is_zero_inv_n7_alt)
(define-fun let9 () Int (* let8 let7))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int return_n3)
(define-fun let12 () Int a_n6)
(define-fun let13 () Int d_n1)
(define-fun let14 () Int f_n4)
(define-fun let15 () Int c_n2)
(define-fun let16 () Int b_n5)
(define-fun let17 () Int e_n0)
(define-fun let18 () Int (+ let17 let16 let15 let14 let13 let12))
(define-fun let19 () Int is_zero_inv_n7)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Bool (= (mod (- let20 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (= (mod (- let11 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (not let22))
(define-fun let24 () Bool (= (mod (- let16 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Bool (= (mod (- let15 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (= (mod (- let17 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Bool (= (mod (- let14 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (= (mod (- let13 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Bool (= (mod (- let12 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (and let29 let28 let27 let26 let25 let24))
(define-fun let31 () Bool (and let30 let23 let21 let10))
(define-fun let12!p () (Poly Int) (PConst a_n6))
(define-fun let1!p () (Poly Int) (PConst a_n6_alt))
(define-fun let13!p () (Poly Int) (PConst d_n1))
(define-fun let2!p () (Poly Int) (PConst d_n1_alt))
(define-fun let14!p () (Poly Int) (PConst f_n4))
(define-fun let3!p () (Poly Int) (PConst f_n4_alt))
(define-fun let17!p () (Poly Int) (PConst e_n0))
(define-fun let6!p () (Poly Int) (PConst e_n0_alt))
(define-fun let15!p () (Poly Int) (PConst c_n2))
(define-fun let4!p () (Poly Int) (PConst c_n2_alt))
(define-fun let16!p () (Poly Int) (PConst b_n5))
(define-fun let5!p () (Poly Int) (PConst b_n5_alt))
(define-fun let11!p () (Poly Int) (PConst return_n3))
(define-fun let0!p () (Poly Int) (PConst return_n3_alt))
(define-fun let19!p () (Poly Int) (PConst is_zero_inv_n7))
(define-fun let18!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let17!p let16!p) let15!p) let14!p) let13!p) let12!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let8!p () (Poly Int) (PConst is_zero_inv_n7_alt))
(define-fun let7!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let6!p let5!p) let4!p) let3!p) let2!p) let1!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let7!p))
; native part
(assert (>= return_n3_alt 0)) ; native 0
(assert (< return_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_n6_alt 0)) ; native 2
(assert (< a_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n1_alt 0)) ; native 4
(assert (< d_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= f_n4_alt 0)) ; native 6
(assert (< f_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= c_n2_alt 0)) ; native 8
(assert (< c_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_n5_alt 0)) ; native 10
(assert (< b_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= e_n0_alt 0)) ; native 12
(assert (< e_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= is_zero_inv_n7_alt 0)) ; native 14
(assert (< is_zero_inv_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= return_n3 0)) ; native 16
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_n6 0)) ; native 18
(assert (< a_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= d_n1 0)) ; native 20
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= f_n4 0)) ; native 22
(assert (< f_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= c_n2 0)) ; native 24
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_n5 0)) ; native 26
(assert (< b_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= e_n0 0)) ; native 28
(assert (< e_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= is_zero_inv_n7 0)) ; native 30
(assert (< is_zero_inv_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let29) ; native 32
(assert let28) ; native 33
(assert let27) ; native 34
(assert let26) ; native 35
(assert let25) ; native 36
(assert let24) ; native 37
(assert let23) ; native 38
(assert let21) ; native 39
(assert let10) ; native 40
; algebraic part
(assert (eqmodP1 let12!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let13!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let14!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let17!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let15!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let16!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (not (eqmodP1 let11!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 38
(assert (eqmodP1 let20!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let9!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(check-sat)
(exit)
