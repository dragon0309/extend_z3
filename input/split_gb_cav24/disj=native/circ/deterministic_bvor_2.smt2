; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/1/1/1 other 16/0/16/0; selectors 0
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
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit1)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit1)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int b_def_2_bit0)
(define-fun let13 () Int (- let12))
(define-fun let14 () Int (+ let13 let1))
(define-fun let15 () Int a_def_2_bit0)
(define-fun let16 () Int (- let15))
(define-fun let17 () Int (+ let16 let1))
(define-fun let18 () Int (* let17 let14))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let19 let1))
(define-fun let21 () Int (+ let20 let11))
(define-fun let22 () Int b_def_1_bit1)
(define-fun let23 () Int (- let22))
(define-fun let24 () Int (+ let23 let1))
(define-fun let25 () Int a_def_1_bit1)
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let26 let1))
(define-fun let28 () Int (* let27 let24))
(define-fun let29 () Int (- let28))
(define-fun let30 () Int (+ let29 let1))
(define-fun let31 () Int (* let30 let0))
(define-fun let32 () Int b_def_1_bit0)
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let33 let1))
(define-fun let35 () Int a_def_1_bit0)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int (* let37 let34))
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (+ let40 let31))
(define-fun let42 () Bool (= (mod (- let41 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (= (mod (- let22 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (= (mod (- let32 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (and let44 let43))
(define-fun let46 () Bool (= (mod (- let25 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (= (mod (- let35 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Bool (and let47 let46))
(define-fun let49 () Bool (and let48 let45))
(define-fun let50 () Bool (=> let49 let42))
(define-fun let51 () Bool (not let50))
(define-fun let35!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let15!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let25!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let32!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let37!p () (Poly Int) (PAdd let36!p let1!p))
(define-fun let33!p () (Poly Int) (PNeg let32!p))
(define-fun let34!p () (Poly Int) (PAdd let33!p let1!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let34!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let1!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd let26!p let1!p))
(define-fun let23!p () (Poly Int) (PNeg let22!p))
(define-fun let24!p () (Poly Int) (PAdd let23!p let1!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let24!p))
(define-fun let29!p () (Poly Int) (PNeg let28!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let31!p () (Poly Int) (PMul let30!p let0!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let31!p))
(define-fun let16!p () (Poly Int) (PNeg let15!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let1!p))
(define-fun let13!p () (Poly Int) (PNeg let12!p))
(define-fun let14!p () (Poly Int) (PAdd let13!p let1!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let14!p))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd let19!p let1!p))
(define-fun let6!p () (Poly Int) (PNeg let5!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let1!p))
(define-fun let3!p () (Poly Int) (PNeg let2!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let0!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let11!p))
; native part
(assert (>= b_def_2_bit1 0)) ; native 0
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit1 0)) ; native 2
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit0 0)) ; native 4
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit0 0)) ; native 6
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_1_bit1 0)) ; native 8
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_bit1 0)) ; native 10
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_1_bit0 0)) ; native 12
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_1_bit0 0)) ; native 14
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let47) ; native 16
(assert let46) ; native 17
(assert let44) ; native 18
(assert let43) ; native 19
(assert (not let42)) ; native 20
; algebraic part
(assert (eqmodP1 let35!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let25!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let32!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let22!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (not (eqmodP1 let41!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 20
(check-sat)
(exit)
