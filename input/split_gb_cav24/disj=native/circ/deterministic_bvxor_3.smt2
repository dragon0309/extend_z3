; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/1/1/1 other 24/0/24/0; selectors 0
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
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit2)
(define-fun let3 () Int b_def_2_bit2)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int a_def_2_bit1)
(define-fun let9 () Int b_def_2_bit1)
(define-fun let10 () Int (* let9 let8 let1))
(define-fun let11 () Int (- let10))
(define-fun let12 () Int (+ let9 let8 let11))
(define-fun let13 () Int (* let12 let1))
(define-fun let14 () Int a_def_2_bit0)
(define-fun let15 () Int b_def_2_bit0)
(define-fun let16 () Int (* let15 let14 let1))
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let15 let14 let17))
(define-fun let19 () Int (+ let18 let13 let7))
(define-fun let20 () Int a_def_1_bit2)
(define-fun let21 () Int b_def_1_bit2)
(define-fun let22 () Int (* let21 let20 let1))
(define-fun let23 () Int (- let22))
(define-fun let24 () Int (+ let21 let20 let23))
(define-fun let25 () Int (* let24 let0))
(define-fun let26 () Int a_def_1_bit1)
(define-fun let27 () Int b_def_1_bit1)
(define-fun let28 () Int (* let27 let26 let1))
(define-fun let29 () Int (- let28))
(define-fun let30 () Int (+ let27 let26 let29))
(define-fun let31 () Int (* let30 let1))
(define-fun let32 () Int a_def_1_bit0)
(define-fun let33 () Int b_def_1_bit0)
(define-fun let34 () Int (* let33 let32 let1))
(define-fun let35 () Int (- let34))
(define-fun let36 () Int (+ let33 let32 let35))
(define-fun let37 () Int (+ let36 let31 let25))
(define-fun let38 () Bool (= (mod (- let37 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Bool (= (mod (- let21 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (= (mod (- let27 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (= (mod (- let33 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (and let41 let40 let39))
(define-fun let43 () Bool (= (mod (- let20 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (= (mod (- let26 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (= (mod (- let32 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let44 let43))
(define-fun let47 () Bool (and let46 let42))
(define-fun let48 () Bool (=> let47 let38))
(define-fun let49 () Bool (not let48))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let14!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let8!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let20!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let33!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let27!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let21!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let34!p () (Poly Int) (PMul (PMul let33!p let32!p) let1!p))
(define-fun let35!p () (Poly Int) (PNeg let34!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd let33!p let32!p) let35!p))
(define-fun let28!p () (Poly Int) (PMul (PMul let27!p let26!p) let1!p))
(define-fun let29!p () (Poly Int) (PNeg let28!p))
(define-fun let30!p () (Poly Int) (PAdd (PAdd let27!p let26!p) let29!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let1!p))
(define-fun let22!p () (Poly Int) (PMul (PMul let21!p let20!p) let1!p))
(define-fun let23!p () (Poly Int) (PNeg let22!p))
(define-fun let24!p () (Poly Int) (PAdd (PAdd let21!p let20!p) let23!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let25!p () (Poly Int) (PMul let24!p let0!p))
(define-fun let37!p () (Poly Int) (PAdd (PAdd let36!p let31!p) let25!p))
(define-fun let16!p () (Poly Int) (PMul (PMul let15!p let14!p) let1!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd let15!p let14!p) let17!p))
(define-fun let10!p () (Poly Int) (PMul (PMul let9!p let8!p) let1!p))
(define-fun let11!p () (Poly Int) (PNeg let10!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let9!p let8!p) let11!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let1!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd let18!p let13!p) let7!p))
; native part
(assert (>= a_def_2_bit2 0)) ; native 0
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit2 0)) ; native 2
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit1 0)) ; native 4
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit1 0)) ; native 6
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit0 0)) ; native 8
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit0 0)) ; native 10
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_1_bit2 0)) ; native 12
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit2 0)) ; native 14
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_1_bit1 0)) ; native 16
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit1 0)) ; native 18
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_1_bit0 0)) ; native 20
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit0 0)) ; native 22
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let45) ; native 24
(assert let44) ; native 25
(assert let43) ; native 26
(assert let41) ; native 27
(assert let40) ; native 28
(assert let39) ; native 29
(assert (not let38)) ; native 30
; algebraic part
(assert (eqmodP1 let32!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let26!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let20!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let33!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let27!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let21!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (not (eqmodP1 let37!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 30
(check-sat)
(exit)
