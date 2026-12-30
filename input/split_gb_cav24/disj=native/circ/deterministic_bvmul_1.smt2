; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/1/1/1 other 16/0/16/0; selectors 0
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
(declare-fun fresh_pf2_sum_bit0 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf3_sum_bit1 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(define-fun let0 () Int fresh_pf2_sum_bit0)
(define-fun let1 () Int fresh_pf0_sum_bit0)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int (* let6 let3))
(define-fun let11 () Int 2)
(define-fun let12 () Int fresh_pf3_sum_bit1)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Int (+ let0 let13))
(define-fun let15 () Bool (= (mod (- let14 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int (* let12 let12))
(define-fun let17 () Bool (= (mod (- let16 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int (* let0 let0))
(define-fun let19 () Bool (= (mod (- let18 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Bool (and let19 let17 let15))
(define-fun let21 () Int (* let7 let4))
(define-fun let22 () Int fresh_pf1_sum_bit1)
(define-fun let23 () Int (* let22 let11))
(define-fun let24 () Int (+ let1 let23))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let22 let22))
(define-fun let27 () Bool (= (mod (- let26 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let1 let1))
(define-fun let29 () Bool (= (mod (- let28 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Bool (and let29 let27 let25))
(define-fun let31 () Bool (and let30 let20 let9))
(define-fun let32 () Bool (=> let31 let2))
(define-fun let33 () Bool (not let32))
(define-fun let1!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let28!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let26!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let11!p () (Poly Int) (PConst 2))
(define-fun let23!p () (Poly Int) (PMul let22!p let11!p))
(define-fun let24!p () (Poly Int) (PAdd let1!p let23!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let21!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_sum_bit0))
(define-fun let18!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf3_sum_bit1))
(define-fun let16!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let14!p () (Poly Int) (PAdd let0!p let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let10!p () (Poly Int) (PMul let6!p let3!p))
; native part
(assert (>= fresh_pf2_sum_bit0 0)) ; native 0
(assert (< fresh_pf2_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_sum_bit0 0)) ; native 2
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_sum_bit1 0)) ; native 12
(assert (< fresh_pf3_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf1_sum_bit1 0)) ; native 14
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let29) ; native 16
(assert let27) ; native 17
(assert let25) ; native 18
(assert let19) ; native 19
(assert let17) ; native 20
(assert let15) ; native 21
(assert let8) ; native 22
(assert let5) ; native 23
(assert (not let2)) ; native 24
; algebraic part
(assert (eqmodP1 let28!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let26!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let24!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let18!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let16!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let14!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 24
(check-sat)
(exit)
