; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvult_1.smt2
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
(declare-fun fresh_pf3_cmp_bit1 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf2_cmp_bit0 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf3_cmp_bit1)
(define-fun let1 () Int fresh_pf1_cmp_bit1)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 1)
(define-fun let11 () Int (- let6))
(define-fun let12 () Int (+ let3 let11 let10))
(define-fun let13 () Int 2)
(define-fun let14 () Int (* let0 let13))
(define-fun let15 () Int fresh_pf2_cmp_bit0)
(define-fun let16 () Int (+ let15 let14))
(define-fun let17 () Bool (= (mod (- let16 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int (* let0 let0))
(define-fun let19 () Bool (= (mod (- let18 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int (* let15 let15))
(define-fun let21 () Bool (= (mod (- let20 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (and let21 let19 let17))
(define-fun let23 () Int (- let7))
(define-fun let24 () Int (+ let4 let23 let10))
(define-fun let25 () Int (* let1 let13))
(define-fun let26 () Int fresh_pf0_cmp_bit0)
(define-fun let27 () Int (+ let26 let25))
(define-fun let28 () Bool (= (mod (- let27 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int (* let1 let1))
(define-fun let30 () Bool (= (mod (- let29 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int (* let26 let26))
(define-fun let32 () Bool (= (mod (- let31 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Bool (and let32 let30 let28))
(define-fun let34 () Bool (and let33 let22 let9))
(define-fun let35 () Bool (=> let34 let2))
(define-fun let36 () Bool (not let35))
(define-fun let26!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let31!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let29!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let13!p () (Poly Int) (PConst 2))
(define-fun let25!p () (Poly Int) (PMul let1!p let13!p))
(define-fun let27!p () (Poly Int) (PAdd let26!p let25!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let23!p () (Poly Int) (PNeg let7!p))
(define-fun let10!p () (Poly Int) (PConst 1))
(define-fun let24!p () (Poly Int) (PAdd (PAdd let4!p let23!p) let10!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf2_cmp_bit0))
(define-fun let20!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf3_cmp_bit1))
(define-fun let18!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let14!p () (Poly Int) (PMul let0!p let13!p))
(define-fun let16!p () (Poly Int) (PAdd let15!p let14!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let6!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let3!p let11!p) let10!p))
; native part
(assert (>= fresh_pf3_cmp_bit1 0)) ; native 0
(assert (< fresh_pf3_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 2
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf2_cmp_bit0 0)) ; native 12
(assert (< fresh_pf2_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 14
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let32) ; native 16
(assert let30) ; native 17
(assert let28) ; native 18
(assert let21) ; native 19
(assert let19) ; native 20
(assert let17) ; native 21
(assert let8) ; native 22
(assert let5) ; native 23
(assert (not let2)) ; native 24
; algebraic part
(assert (eqmodP1 let31!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let29!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let27!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let20!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let18!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let16!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 24
(check-sat)
(exit)
