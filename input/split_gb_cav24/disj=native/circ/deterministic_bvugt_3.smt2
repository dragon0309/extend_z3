; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvugt_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/1/1/1 other 24/0/24/0; selectors 0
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
(declare-fun fresh_pf7_cmp_bit3 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf6_cmp_bit2 () Int)
(declare-fun fresh_pf5_cmp_bit1 () Int)
(declare-fun fresh_pf4_cmp_bit0 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf7_cmp_bit3)
(define-fun let1 () Int fresh_pf3_cmp_bit3)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 7)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int 8)
(define-fun let14 () Int (* let0 let13))
(define-fun let15 () Int 4)
(define-fun let16 () Int fresh_pf6_cmp_bit2)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2)
(define-fun let19 () Int fresh_pf5_cmp_bit1)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int fresh_pf4_cmp_bit0)
(define-fun let22 () Int (+ let21 let20 let17 let14))
(define-fun let23 () Bool (= (mod (- let22 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int (* let0 let0))
(define-fun let25 () Bool (= (mod (- let24 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let16 let16))
(define-fun let27 () Bool (= (mod (- let26 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let19 let19))
(define-fun let29 () Bool (= (mod (- let28 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let21 let21))
(define-fun let31 () Bool (= (mod (- let30 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Bool (and let31 let29 let27 let25 let23))
(define-fun let33 () Int (- let4))
(define-fun let34 () Int (+ let7 let33 let10))
(define-fun let35 () Int (* let1 let13))
(define-fun let36 () Int fresh_pf2_cmp_bit2)
(define-fun let37 () Int (* let36 let15))
(define-fun let38 () Int fresh_pf1_cmp_bit1)
(define-fun let39 () Int (* let38 let18))
(define-fun let40 () Int fresh_pf0_cmp_bit0)
(define-fun let41 () Int (+ let40 let39 let37 let35))
(define-fun let42 () Bool (= (mod (- let41 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let1 let1))
(define-fun let44 () Bool (= (mod (- let43 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let36 let36))
(define-fun let46 () Bool (= (mod (- let45 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let38 let38))
(define-fun let48 () Bool (= (mod (- let47 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let40 let40))
(define-fun let50 () Bool (= (mod (- let49 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let48 let46 let44 let42))
(define-fun let52 () Bool (and let51 let32 let9))
(define-fun let53 () Bool (=> let52 let2))
(define-fun let54 () Bool (not let53))
(define-fun let40!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let49!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let47!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let45!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let43!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let39!p () (Poly Int) (PMul let38!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 4))
(define-fun let37!p () (Poly Int) (PMul let36!p let15!p))
(define-fun let13!p () (Poly Int) (PConst 8))
(define-fun let35!p () (Poly Int) (PMul let1!p let13!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd (PAdd let40!p let39!p) let37!p) let35!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let33!p () (Poly Int) (PNeg let4!p))
(define-fun let10!p () (Poly Int) (PConst 7))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let7!p let33!p) let10!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf4_cmp_bit0))
(define-fun let30!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf5_cmp_bit1))
(define-fun let28!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf6_cmp_bit2))
(define-fun let26!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf7_cmp_bit3))
(define-fun let24!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let0!p let13!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf7_cmp_bit3 0)) ; native 0
(assert (< fresh_pf7_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 2
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf6_cmp_bit2 0)) ; native 12
(assert (< fresh_pf6_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf5_cmp_bit1 0)) ; native 14
(assert (< fresh_pf5_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf4_cmp_bit0 0)) ; native 16
(assert (< fresh_pf4_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 18
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 20
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 22
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let50) ; native 24
(assert let48) ; native 25
(assert let46) ; native 26
(assert let44) ; native 27
(assert let42) ; native 28
(assert let31) ; native 29
(assert let29) ; native 30
(assert let27) ; native 31
(assert let25) ; native 32
(assert let23) ; native 33
(assert let8) ; native 34
(assert let5) ; native 35
(assert (not let2)) ; native 36
; algebraic part
(assert (eqmodP1 let49!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let47!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let45!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let43!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let41!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let30!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let28!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let26!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let24!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let22!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 36
(check-sat)
(exit)
