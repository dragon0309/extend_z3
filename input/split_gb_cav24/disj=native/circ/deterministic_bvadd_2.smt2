; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvadd_2.smt2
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
(declare-fun fresh_pf4_sum_bit1 () Int)
(declare-fun fresh_pf3_sum_bit0 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf5_sum_bit2 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int fresh_pf4_sum_bit1)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int fresh_pf3_sum_bit0)
(define-fun let4 () Int (+ let3 let2))
(define-fun let5 () Int fresh_pf1_sum_bit1)
(define-fun let6 () Int (* let5 let0))
(define-fun let7 () Int fresh_pf0_sum_bit0)
(define-fun let8 () Int (+ let7 let6))
(define-fun let9 () Bool (= (mod (- let8 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int b_def_2_uint)
(define-fun let11 () Int b_def_1_uint)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int a_def_2_uint)
(define-fun let14 () Int a_def_1_uint)
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int (+ let13 let10))
(define-fun let18 () Int 4)
(define-fun let19 () Int fresh_pf5_sum_bit2)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int (+ let3 let2 let20))
(define-fun let22 () Bool (= (mod (- let21 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int (* let19 let19))
(define-fun let24 () Bool (= (mod (- let23 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int (* let1 let1))
(define-fun let26 () Bool (= (mod (- let25 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int (* let3 let3))
(define-fun let28 () Bool (= (mod (- let27 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Bool (and let28 let26 let24 let22))
(define-fun let30 () Int (+ let14 let11))
(define-fun let31 () Int fresh_pf2_sum_bit2)
(define-fun let32 () Int (* let31 let18))
(define-fun let33 () Int (+ let7 let6 let32))
(define-fun let34 () Bool (= (mod (- let33 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let31 let31))
(define-fun let36 () Bool (= (mod (- let35 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let5 let5))
(define-fun let38 () Bool (= (mod (- let37 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let7 let7))
(define-fun let40 () Bool (= (mod (- let39 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let38 let36 let34))
(define-fun let42 () Bool (and let41 let29 let16))
(define-fun let43 () Bool (=> let42 let9))
(define-fun let44 () Bool (not let43))
(define-fun let7!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let39!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let5!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let37!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let35!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let6!p () (Poly Int) (PMul let5!p let0!p))
(define-fun let18!p () (Poly Int) (PConst 4))
(define-fun let32!p () (Poly Int) (PMul let31!p let18!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let7!p let6!p) let32!p))
(define-fun let14!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let11!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let30!p () (Poly Int) (PAdd let14!p let11!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf3_sum_bit0))
(define-fun let27!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf4_sum_bit1))
(define-fun let25!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf5_sum_bit2))
(define-fun let23!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let21!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let20!p))
(define-fun let13!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let10!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let17!p () (Poly Int) (PAdd let13!p let10!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let6!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let2!p))
; native part
(assert (>= fresh_pf4_sum_bit1 0)) ; native 0
(assert (< fresh_pf4_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_sum_bit0 0)) ; native 2
(assert (< fresh_pf3_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_sum_bit1 0)) ; native 4
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_sum_bit0 0)) ; native 6
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_uint 0)) ; native 8
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_uint 0)) ; native 10
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_uint 0)) ; native 12
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_1_uint 0)) ; native 14
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf5_sum_bit2 0)) ; native 16
(assert (< fresh_pf5_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_sum_bit2 0)) ; native 18
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let40) ; native 20
(assert let38) ; native 21
(assert let36) ; native 22
(assert let34) ; native 23
(assert let28) ; native 24
(assert let26) ; native 25
(assert let24) ; native 26
(assert let22) ; native 27
(assert let15) ; native 28
(assert let12) ; native 29
(assert (not let9)) ; native 30
; algebraic part
(assert (eqmodP1 let39!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let37!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let35!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let33!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let27!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let25!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let23!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let21!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let11!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (not (eqmodP1 let8!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 30
(check-sat)
(exit)
