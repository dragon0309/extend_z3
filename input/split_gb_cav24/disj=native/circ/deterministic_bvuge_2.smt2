; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_2.smt2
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
(define-fun let10 () Int 4)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 2)
(define-fun let15 () Int fresh_pf4_cmp_bit1)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int fresh_pf3_cmp_bit0)
(define-fun let18 () Int (+ let17 let16 let13))
(define-fun let19 () Bool (= (mod (- let18 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int (* let0 let0))
(define-fun let21 () Bool (= (mod (- let20 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int (* let15 let15))
(define-fun let23 () Bool (= (mod (- let22 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int (* let17 let17))
(define-fun let25 () Bool (= (mod (- let24 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let23 let21 let19))
(define-fun let27 () Int (- let4))
(define-fun let28 () Int (+ let7 let27 let10))
(define-fun let29 () Int (* let1 let10))
(define-fun let30 () Int fresh_pf1_cmp_bit1)
(define-fun let31 () Int (* let30 let14))
(define-fun let32 () Int fresh_pf0_cmp_bit0)
(define-fun let33 () Int (+ let32 let31 let29))
(define-fun let34 () Bool (= (mod (- let33 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let1 let1))
(define-fun let36 () Bool (= (mod (- let35 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let30 let30))
(define-fun let38 () Bool (= (mod (- let37 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let32 let32))
(define-fun let40 () Bool (= (mod (- let39 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let38 let36 let34))
(define-fun let42 () Bool (and let41 let26 let9))
(define-fun let43 () Bool (=> let42 let2))
(define-fun let44 () Bool (not let43))
(define-fun let32!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let39!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let37!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let35!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let14!p () (Poly Int) (PConst 2))
(define-fun let31!p () (Poly Int) (PMul let30!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 4))
(define-fun let29!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let32!p let31!p) let29!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let27!p () (Poly Int) (PNeg let4!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd let7!p let27!p) let10!p))
(define-fun let17!p () (Poly Int) (PConst fresh_pf3_cmp_bit0))
(define-fun let24!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf4_cmp_bit1))
(define-fun let22!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf5_cmp_bit2))
(define-fun let20!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd let17!p let16!p) let13!p))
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
(assert let40) ; native 20
(assert let38) ; native 21
(assert let36) ; native 22
(assert let34) ; native 23
(assert let25) ; native 24
(assert let23) ; native 25
(assert let21) ; native 26
(assert let19) ; native 27
(assert let8) ; native 28
(assert let5) ; native 29
(assert (not let2)) ; native 30
; algebraic part
(assert (eqmodP1 let39!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let37!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let35!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let33!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let24!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let22!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let20!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let18!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 30
(check-sat)
(exit)
