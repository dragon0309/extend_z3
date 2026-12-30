; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-02v-002t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/1/1/1 other 20/0/20/0; selectors 0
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
(declare-fun out_alt () Int)
(declare-fun _3_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun out () Int)
(declare-fun _3 () Int)
(declare-fun _2 () Int)
(declare-fun _1 () Int)
(declare-fun _0 () Int)
(define-fun let0 () Int out_alt)
(define-fun let1 () Int _3_alt)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let4 () Int (* let1 let3))
(define-fun let5 () Int _2_alt)
(define-fun let6 () Int _1_alt)
(define-fun let7 () Int (+ let6 let5 let4))
(define-fun let8 () Int (* let5 let6))
(define-fun let9 () Bool (= (mod (- let8 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int (* let6 let6))
(define-fun let11 () Bool (= (mod (- let10 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int _0_alt)
(define-fun let13 () Int (* let12 let12))
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Bool (and let14 let11 let9 let2))
(define-fun let16 () Int out)
(define-fun let17 () Int _3)
(define-fun let18 () Bool (= (mod (- let17 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int (* let17 let3))
(define-fun let20 () Int _2)
(define-fun let21 () Int _1)
(define-fun let22 () Int (+ let21 let20 let19))
(define-fun let23 () Int (* let20 let21))
(define-fun let24 () Bool (= (mod (- let23 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int (* let21 let21))
(define-fun let26 () Bool (= (mod (- let25 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int _0)
(define-fun let28 () Int (* let27 let27))
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (and let29 let26 let24 let18))
(define-fun let31 () Bool (= (mod (- let16 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Bool (not let31))
(define-fun let33 () Bool (= (mod (- let27 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (= (mod (- let21 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Bool (and let34 let33))
(define-fun let36 () Bool (and let35 let32 let30 let15))
(define-fun let21!p () (Poly Int) (PConst _1))
(define-fun let6!p () (Poly Int) (PConst _1_alt))
(define-fun let27!p () (Poly Int) (PConst _0))
(define-fun let12!p () (Poly Int) (PConst _0_alt))
(define-fun let16!p () (Poly Int) (PConst out))
(define-fun let0!p () (Poly Int) (PConst out_alt))
(define-fun let28!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let20!p () (Poly Int) (PConst _2))
(define-fun let23!p () (Poly Int) (PMul let20!p let21!p))
(define-fun let17!p () (Poly Int) (PConst _3))
(define-fun let3!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let19!p () (Poly Int) (PMul let17!p let3!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd let21!p let20!p) let19!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let5!p () (Poly Int) (PConst _2_alt))
(define-fun let8!p () (Poly Int) (PMul let5!p let6!p))
(define-fun let1!p () (Poly Int) (PConst _3_alt))
(define-fun let4!p () (Poly Int) (PMul let1!p let3!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let4!p))
; native part
(assert (>= out_alt 0)) ; native 0
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _3_alt 0)) ; native 2
(assert (< _3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _2_alt 0)) ; native 4
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _1_alt 0)) ; native 6
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _0_alt 0)) ; native 8
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= out 0)) ; native 10
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _3 0)) ; native 12
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _2 0)) ; native 14
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _1 0)) ; native 16
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _0 0)) ; native 18
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let34) ; native 20
(assert let33) ; native 21
(assert let32) ; native 22
(assert let29) ; native 23
(assert let26) ; native 24
(assert let24) ; native 25
(assert let18) ; native 26
(assert let14) ; native 27
(assert let11) ; native 28
(assert let9) ; native 29
(assert let2) ; native 30
; algebraic part
(assert (eqmodP1 let21!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let27!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (not (eqmodP1 let16!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 22
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let25!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let23!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let17!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let10!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let8!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(check-sat)
(exit)
