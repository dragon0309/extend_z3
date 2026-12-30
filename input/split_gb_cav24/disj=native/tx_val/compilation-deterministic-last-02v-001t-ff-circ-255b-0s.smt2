; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-02v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/1/1/1 other 12/0/12/0; selectors 0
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
(declare-fun return_n0_alt () Int)
(declare-fun b_n1_alt () Int)
(declare-fun a_n2_alt () Int)
(declare-fun return_n0 () Int)
(declare-fun b_n1 () Int)
(declare-fun a_n2 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n0_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int b_n1_alt)
(define-fun let6 () Int (* let5 let1))
(define-fun let7 () Int (+ let6 let0))
(define-fun let8 () Int a_n2_alt)
(define-fun let9 () Int (* let8 let1))
(define-fun let10 () Int (+ let9 let0))
(define-fun let11 () Int (* let10 let7))
(define-fun let12 () Bool (= (mod (- let11 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int return_n0)
(define-fun let14 () Int (* let13 let1))
(define-fun let15 () Int (+ let14 let0))
(define-fun let16 () Int b_n1)
(define-fun let17 () Int (* let16 let1))
(define-fun let18 () Int (+ let17 let0))
(define-fun let19 () Int a_n2)
(define-fun let20 () Int (* let19 let1))
(define-fun let21 () Int (+ let20 let0))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Bool (= (mod (- let22 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (= (mod (- let13 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Bool (not let24))
(define-fun let26 () Bool (= (mod (- let16 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Bool (= (mod (- let19 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (and let27 let26))
(define-fun let29 () Bool (and let28 let25 let23 let12))
(define-fun let19!p () (Poly Int) (PConst a_n2))
(define-fun let8!p () (Poly Int) (PConst a_n2_alt))
(define-fun let16!p () (Poly Int) (PConst b_n1))
(define-fun let5!p () (Poly Int) (PConst b_n1_alt))
(define-fun let13!p () (Poly Int) (PConst return_n0))
(define-fun let2!p () (Poly Int) (PConst return_n0_alt))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let20!p () (Poly Int) (PMul let19!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let21!p () (Poly Int) (PAdd let20!p let0!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let1!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let0!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let1!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let0!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let1!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let0!p))
(define-fun let6!p () (Poly Int) (PMul let5!p let1!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let0!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let7!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n0_alt 0)) ; native 0
(assert (< return_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_n1_alt 0)) ; native 2
(assert (< b_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_n2_alt 0)) ; native 4
(assert (< a_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= return_n0 0)) ; native 6
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_n1 0)) ; native 8
(assert (< b_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_n2 0)) ; native 10
(assert (< a_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert let27) ; native 12
(assert let26) ; native 13
(assert let25) ; native 14
(assert let23) ; native 15
(assert let12) ; native 16
; algebraic part
(assert (eqmodP1 let19!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let16!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (not (eqmodP1 let13!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 14
(assert (eqmodP1 let22!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let11!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(check-sat)
(exit)
