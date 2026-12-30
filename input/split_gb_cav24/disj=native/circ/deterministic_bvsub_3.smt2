; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_3.smt2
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
(declare-fun fresh_pf6_sub_bit2 () Int)
(declare-fun fresh_pf5_sub_bit1 () Int)
(declare-fun fresh_pf4_sub_bit0 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf7_sub_bit3 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int fresh_pf6_sub_bit2)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 2)
(define-fun let4 () Int fresh_pf5_sub_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int fresh_pf4_sub_bit0)
(define-fun let7 () Int (+ let6 let5 let2))
(define-fun let8 () Int fresh_pf2_sub_bit2)
(define-fun let9 () Int (* let8 let0))
(define-fun let10 () Int fresh_pf1_sub_bit1)
(define-fun let11 () Int (* let10 let3))
(define-fun let12 () Int fresh_pf0_sub_bit0)
(define-fun let13 () Int (+ let12 let11 let9))
(define-fun let14 () Bool (= (mod (- let13 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_uint)
(define-fun let16 () Int b_def_1_uint)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int a_def_2_uint)
(define-fun let19 () Int a_def_1_uint)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let17))
(define-fun let22 () Int 8)
(define-fun let23 () Int (- let15))
(define-fun let24 () Int (+ let18 let23 let22))
(define-fun let25 () Int fresh_pf7_sub_bit3)
(define-fun let26 () Int (* let25 let22))
(define-fun let27 () Int (+ let6 let5 let2 let26))
(define-fun let28 () Bool (= (mod (- let27 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int (* let25 let25))
(define-fun let30 () Bool (= (mod (- let29 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int (* let1 let1))
(define-fun let32 () Bool (= (mod (- let31 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int (* let4 let4))
(define-fun let34 () Bool (= (mod (- let33 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let6 let6))
(define-fun let36 () Bool (= (mod (- let35 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Bool (and let36 let34 let32 let30 let28))
(define-fun let38 () Int (- let16))
(define-fun let39 () Int (+ let19 let38 let22))
(define-fun let40 () Int fresh_pf3_sub_bit3)
(define-fun let41 () Int (* let40 let22))
(define-fun let42 () Int (+ let12 let11 let9 let41))
(define-fun let43 () Bool (= (mod (- let42 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let40 let40))
(define-fun let45 () Bool (= (mod (- let44 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let8 let8))
(define-fun let47 () Bool (= (mod (- let46 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let10 let10))
(define-fun let49 () Bool (= (mod (- let48 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let12 let12))
(define-fun let51 () Bool (= (mod (- let50 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Bool (and let51 let49 let47 let45 let43))
(define-fun let53 () Bool (and let52 let37 let21))
(define-fun let54 () Bool (=> let53 let14))
(define-fun let55 () Bool (not let54))
(define-fun let12!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let50!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let48!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let8!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let46!p () (Poly Int) (PMul let8!p let8!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let44!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let3!p () (Poly Int) (PConst 2))
(define-fun let11!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let9!p () (Poly Int) (PMul let8!p let0!p))
(define-fun let22!p () (Poly Int) (PConst 8))
(define-fun let41!p () (Poly Int) (PMul let40!p let22!p))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd let12!p let11!p) let9!p) let41!p))
(define-fun let19!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let16!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let38!p () (Poly Int) (PNeg let16!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd let19!p let38!p) let22!p))
(define-fun let6!p () (Poly Int) (PConst fresh_pf4_sub_bit0))
(define-fun let35!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf5_sub_bit1))
(define-fun let33!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf6_sub_bit2))
(define-fun let31!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf7_sub_bit3))
(define-fun let29!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let22!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd (PAdd let6!p let5!p) let2!p) let26!p))
(define-fun let18!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let15!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let23!p () (Poly Int) (PNeg let15!p))
(define-fun let24!p () (Poly Int) (PAdd (PAdd let18!p let23!p) let22!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let9!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let2!p))
; native part
(assert (>= fresh_pf6_sub_bit2 0)) ; native 0
(assert (< fresh_pf6_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf5_sub_bit1 0)) ; native 2
(assert (< fresh_pf5_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf4_sub_bit0 0)) ; native 4
(assert (< fresh_pf4_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_sub_bit2 0)) ; native 6
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_sub_bit1 0)) ; native 8
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_sub_bit0 0)) ; native 10
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_uint 0)) ; native 12
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_uint 0)) ; native 14
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_uint 0)) ; native 16
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_uint 0)) ; native 18
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_sub_bit3 0)) ; native 20
(assert (< fresh_pf7_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf3_sub_bit3 0)) ; native 22
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let51) ; native 24
(assert let49) ; native 25
(assert let47) ; native 26
(assert let45) ; native 27
(assert let43) ; native 28
(assert let36) ; native 29
(assert let34) ; native 30
(assert let32) ; native 31
(assert let30) ; native 32
(assert let28) ; native 33
(assert let20) ; native 34
(assert let17) ; native 35
(assert (not let14)) ; native 36
; algebraic part
(assert (eqmodP1 let50!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let48!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let46!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let44!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let42!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let35!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let33!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let31!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let29!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let27!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (not (eqmodP1 let13!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 36
(check-sat)
(exit)
