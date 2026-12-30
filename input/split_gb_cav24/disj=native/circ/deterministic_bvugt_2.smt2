; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvugt_2.smt2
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
(declare-fun fresh_pf5_cmp_bit2 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf4_cmp_bit1 () Int)
(declare-fun fresh_pf3_cmp_bit0 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf5_cmp_bit2)
(define-fun let1 () Int fresh_pf2_cmp_bit2)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 3)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int 4)
(define-fun let14 () Int (* let0 let13))
(define-fun let15 () Int 2)
(define-fun let16 () Int fresh_pf4_cmp_bit1)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int fresh_pf3_cmp_bit0)
(define-fun let19 () Int (+ let18 let17 let14))
(define-fun let20 () Bool (= (mod (- let19 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int (* let0 let0))
(define-fun let22 () Bool (= (mod (- let21 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int (* let16 let16))
(define-fun let24 () Bool (= (mod (- let23 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int (* let18 let18))
(define-fun let26 () Bool (= (mod (- let25 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Bool (and let26 let24 let22 let20))
(define-fun let28 () Int (- let4))
(define-fun let29 () Int (+ let7 let28 let10))
(define-fun let30 () Int (* let1 let13))
(define-fun let31 () Int fresh_pf1_cmp_bit1)
(define-fun let32 () Int (* let31 let15))
(define-fun let33 () Int fresh_pf0_cmp_bit0)
(define-fun let34 () Int (+ let33 let32 let30))
(define-fun let35 () Bool (= (mod (- let34 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int (* let1 let1))
(define-fun let37 () Bool (= (mod (- let36 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let31 let31))
(define-fun let39 () Bool (= (mod (- let38 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let33 let33))
(define-fun let41 () Bool (= (mod (- let40 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (and let41 let39 let37 let35))
(define-fun let43 () Bool (and let42 let27 let9))
(define-fun let44 () Bool (=> let43 let2))
(define-fun let45 () Bool (not let44))
(define-fun let33!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let40!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let38!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let36!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let15!p () (Poly Int) (PConst 2))
(define-fun let32!p () (Poly Int) (PMul let31!p let15!p))
(define-fun let13!p () (Poly Int) (PConst 4))
(define-fun let30!p () (Poly Int) (PMul let1!p let13!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let33!p let32!p) let30!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let28!p () (Poly Int) (PNeg let4!p))
(define-fun let10!p () (Poly Int) (PConst 3))
(define-fun let29!p () (Poly Int) (PAdd (PAdd let7!p let28!p) let10!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf3_cmp_bit0))
(define-fun let25!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_cmp_bit1))
(define-fun let23!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf5_cmp_bit2))
(define-fun let21!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let0!p let13!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd let18!p let17!p) let14!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf5_cmp_bit2 0)) ; native 0
(assert (< fresh_pf5_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 2
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf4_cmp_bit1 0)) ; native 12
(assert (< fresh_pf4_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_cmp_bit0 0)) ; native 14
(assert (< fresh_pf3_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 16
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 18
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let41) ; native 20
(assert let39) ; native 21
(assert let37) ; native 22
(assert let35) ; native 23
(assert let26) ; native 24
(assert let24) ; native 25
(assert let22) ; native 26
(assert let20) ; native 27
(assert let8) ; native 28
(assert let5) ; native 29
(assert (not let2)) ; native 30
; algebraic part
(assert (eqmodP1 let40!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let38!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let36!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let34!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let25!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let23!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let21!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let19!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 30
(check-sat)
(exit)
