; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-04v-001t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/1/1/1 other 28/0/28/0; selectors 0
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
(declare-fun mul_n6_alt () Int)
(declare-fun c_n1_alt () Int)
(declare-fun mul_n5_alt () Int)
(declare-fun b_n3_alt () Int)
(declare-fun a_n4_alt () Int)
(declare-fun mul_n6 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n5 () Int)
(declare-fun b_n3 () Int)
(declare-fun a_n4 () Int)
(declare-fun return_n2_alt () Int)
(declare-fun return_n2 () Int)
(declare-fun d_n0_alt () Int)
(declare-fun d_n0 () Int)
(define-fun let0 () Int mul_n6_alt)
(define-fun let1 () Int c_n1_alt)
(define-fun let2 () Int mul_n5_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Bool (= (mod (- let3 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let5 () Int b_n3_alt)
(define-fun let6 () Int a_n4_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let4))
(define-fun let10 () Int mul_n6)
(define-fun let11 () Int c_n1)
(define-fun let12 () Int mul_n5)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_n3)
(define-fun let16 () Int a_n4)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Bool (= (mod (- let17 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Bool (and let18 let14))
(define-fun let20 () Int return_n2_alt)
(define-fun let21 () Int return_n2)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (not let22))
(define-fun let24 () Bool (= (mod (- let15 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Bool (= (mod (- let16 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int d_n0_alt)
(define-fun let27 () Int d_n0)
(define-fun let28 () Bool (= (mod (- let27 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Bool (= (mod (- let11 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (and let29 let28 let25 let24))
(define-fun let31 () Bool (and let30 let23 let19 let9))
(define-fun let11!p () (Poly Int) (PConst c_n1))
(define-fun let1!p () (Poly Int) (PConst c_n1_alt))
(define-fun let27!p () (Poly Int) (PConst d_n0))
(define-fun let26!p () (Poly Int) (PConst d_n0_alt))
(define-fun let16!p () (Poly Int) (PConst a_n4))
(define-fun let6!p () (Poly Int) (PConst a_n4_alt))
(define-fun let15!p () (Poly Int) (PConst b_n3))
(define-fun let5!p () (Poly Int) (PConst b_n3_alt))
(define-fun let21!p () (Poly Int) (PConst return_n2))
(define-fun let20!p () (Poly Int) (PConst return_n2_alt))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let12!p () (Poly Int) (PConst mul_n5))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let10!p () (Poly Int) (PConst mul_n6))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let2!p () (Poly Int) (PConst mul_n5_alt))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let0!p () (Poly Int) (PConst mul_n6_alt))
; native part
(assert (>= mul_n6_alt 0)) ; native 0
(assert (< mul_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= c_n1_alt 0)) ; native 2
(assert (< c_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n5_alt 0)) ; native 4
(assert (< mul_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_n3_alt 0)) ; native 6
(assert (< b_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_n4_alt 0)) ; native 8
(assert (< a_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n6 0)) ; native 10
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n1 0)) ; native 12
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n5 0)) ; native 14
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_n3 0)) ; native 16
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_n4 0)) ; native 18
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= return_n2_alt 0)) ; native 20
(assert (< return_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= return_n2 0)) ; native 22
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= d_n0_alt 0)) ; native 24
(assert (< d_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= d_n0 0)) ; native 26
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let29) ; native 28
(assert let28) ; native 29
(assert let25) ; native 30
(assert let24) ; native 31
(assert let23) ; native 32
(assert let18) ; native 33
(assert let14) ; native 34
(assert let8) ; native 35
(assert let4) ; native 36
; algebraic part
(assert (eqmodP1 let11!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let27!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let16!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let15!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (not (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 32
(assert (eqmodP1 let17!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let13!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let7!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let3!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(check-sat)
(exit)
