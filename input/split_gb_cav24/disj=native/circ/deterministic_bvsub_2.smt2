; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_2.smt2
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
(declare-fun fresh_pf4_sub_bit1 () Int)
(declare-fun fresh_pf3_sub_bit0 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf5_sub_bit2 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int fresh_pf4_sub_bit1)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int fresh_pf3_sub_bit0)
(define-fun let4 () Int (+ let3 let2))
(define-fun let5 () Int fresh_pf1_sub_bit1)
(define-fun let6 () Int (* let5 let0))
(define-fun let7 () Int fresh_pf0_sub_bit0)
(define-fun let8 () Int (+ let7 let6))
(define-fun let9 () Bool (= (mod (- let8 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int b_def_2_uint)
(define-fun let11 () Int b_def_1_uint)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int a_def_2_uint)
(define-fun let14 () Int a_def_1_uint)
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int 4)
(define-fun let18 () Int (- let10))
(define-fun let19 () Int (+ let13 let18 let17))
(define-fun let20 () Int fresh_pf5_sub_bit2)
(define-fun let21 () Int (* let20 let17))
(define-fun let22 () Int (+ let3 let2 let21))
(define-fun let23 () Bool (= (mod (- let22 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int (* let20 let20))
(define-fun let25 () Bool (= (mod (- let24 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let1 let1))
(define-fun let27 () Bool (= (mod (- let26 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let3 let3))
(define-fun let29 () Bool (= (mod (- let28 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (and let29 let27 let25 let23))
(define-fun let31 () Int (- let11))
(define-fun let32 () Int (+ let14 let31 let17))
(define-fun let33 () Int fresh_pf2_sub_bit2)
(define-fun let34 () Int (* let33 let17))
(define-fun let35 () Int (+ let7 let6 let34))
(define-fun let36 () Bool (= (mod (- let35 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let33 let33))
(define-fun let38 () Bool (= (mod (- let37 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let5 let5))
(define-fun let40 () Bool (= (mod (- let39 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let7 let7))
(define-fun let42 () Bool (= (mod (- let41 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (and let42 let40 let38 let36))
(define-fun let44 () Bool (and let43 let30 let16))
(define-fun let45 () Bool (=> let44 let9))
(define-fun let46 () Bool (not let45))
(define-fun let7!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let41!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let5!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let39!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let37!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let6!p () (Poly Int) (PMul let5!p let0!p))
(define-fun let17!p () (Poly Int) (PConst 4))
(define-fun let34!p () (Poly Int) (PMul let33!p let17!p))
(define-fun let35!p () (Poly Int) (PAdd (PAdd let7!p let6!p) let34!p))
(define-fun let14!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let11!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let31!p () (Poly Int) (PNeg let11!p))
(define-fun let32!p () (Poly Int) (PAdd (PAdd let14!p let31!p) let17!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf3_sub_bit0))
(define-fun let28!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf4_sub_bit1))
(define-fun let26!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf5_sub_bit2))
(define-fun let24!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let17!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let21!p))
(define-fun let13!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let10!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let18!p () (Poly Int) (PNeg let10!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd let13!p let18!p) let17!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let6!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let2!p))
; native part
(assert (>= fresh_pf4_sub_bit1 0)) ; native 0
(assert (< fresh_pf4_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_sub_bit0 0)) ; native 2
(assert (< fresh_pf3_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_sub_bit1 0)) ; native 4
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_sub_bit0 0)) ; native 6
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_uint 0)) ; native 8
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_uint 0)) ; native 10
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_uint 0)) ; native 12
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_1_uint 0)) ; native 14
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf5_sub_bit2 0)) ; native 16
(assert (< fresh_pf5_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_sub_bit2 0)) ; native 18
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let42) ; native 20
(assert let40) ; native 21
(assert let38) ; native 22
(assert let36) ; native 23
(assert let29) ; native 24
(assert let27) ; native 25
(assert let25) ; native 26
(assert let23) ; native 27
(assert let15) ; native 28
(assert let12) ; native 29
(assert (not let9)) ; native 30
; algebraic part
(assert (eqmodP1 let41!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let39!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let37!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let35!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let28!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let26!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let24!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let22!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let11!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (not (eqmodP1 let8!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 30
(check-sat)
(exit)
