; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvadd_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/1/1/1 other 28/0/28/0; selectors 0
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
(declare-fun fresh_pf8_sum_bit3 () Int)
(declare-fun fresh_pf7_sum_bit2 () Int)
(declare-fun fresh_pf6_sum_bit1 () Int)
(declare-fun fresh_pf5_sum_bit0 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf9_sum_bit4 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int fresh_pf8_sum_bit3)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 4)
(define-fun let4 () Int fresh_pf7_sum_bit2)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 2)
(define-fun let7 () Int fresh_pf6_sum_bit1)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int fresh_pf5_sum_bit0)
(define-fun let10 () Int (+ let9 let8 let5 let2))
(define-fun let11 () Int fresh_pf3_sum_bit3)
(define-fun let12 () Int (* let11 let0))
(define-fun let13 () Int fresh_pf2_sum_bit2)
(define-fun let14 () Int (* let13 let3))
(define-fun let15 () Int fresh_pf1_sum_bit1)
(define-fun let16 () Int (* let15 let6))
(define-fun let17 () Int fresh_pf0_sum_bit0)
(define-fun let18 () Int (+ let17 let16 let14 let12))
(define-fun let19 () Bool (= (mod (- let18 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int b_def_2_uint)
(define-fun let21 () Int b_def_1_uint)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int a_def_2_uint)
(define-fun let24 () Int a_def_1_uint)
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let22))
(define-fun let27 () Int (+ let23 let20))
(define-fun let28 () Int 16)
(define-fun let29 () Int fresh_pf9_sum_bit4)
(define-fun let30 () Int (* let29 let28))
(define-fun let31 () Int (+ let9 let8 let5 let2 let30))
(define-fun let32 () Bool (= (mod (- let31 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int (* let29 let29))
(define-fun let34 () Bool (= (mod (- let33 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let1 let1))
(define-fun let36 () Bool (= (mod (- let35 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let4 let4))
(define-fun let38 () Bool (= (mod (- let37 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let7 let7))
(define-fun let40 () Bool (= (mod (- let39 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let9 let9))
(define-fun let42 () Bool (= (mod (- let41 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (and let42 let40 let38 let36 let34 let32))
(define-fun let44 () Int (+ let24 let21))
(define-fun let45 () Int fresh_pf4_sum_bit4)
(define-fun let46 () Int (* let45 let28))
(define-fun let47 () Int (+ let17 let16 let14 let12 let46))
(define-fun let48 () Bool (= (mod (- let47 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let45 let45))
(define-fun let50 () Bool (= (mod (- let49 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let11 let11))
(define-fun let52 () Bool (= (mod (- let51 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let13 let13))
(define-fun let54 () Bool (= (mod (- let53 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let15 let15))
(define-fun let56 () Bool (= (mod (- let55 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let17 let17))
(define-fun let58 () Bool (= (mod (- let57 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Bool (and let58 let56 let54 let52 let50 let48))
(define-fun let60 () Bool (and let59 let43 let26))
(define-fun let61 () Bool (=> let60 let19))
(define-fun let62 () Bool (not let61))
(define-fun let17!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let57!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let55!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let53!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let51!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let49!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let6!p () (Poly Int) (PConst 2))
(define-fun let16!p () (Poly Int) (PMul let15!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4))
(define-fun let14!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let12!p () (Poly Int) (PMul let11!p let0!p))
(define-fun let28!p () (Poly Int) (PConst 16))
(define-fun let46!p () (Poly Int) (PMul let45!p let28!p))
(define-fun let47!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p) let46!p))
(define-fun let24!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let21!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let44!p () (Poly Int) (PAdd let24!p let21!p))
(define-fun let9!p () (Poly Int) (PConst fresh_pf5_sum_bit0))
(define-fun let41!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf6_sum_bit1))
(define-fun let39!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf7_sum_bit2))
(define-fun let37!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf8_sum_bit3))
(define-fun let35!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf9_sum_bit4))
(define-fun let33!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let28!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p) let30!p))
(define-fun let23!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let20!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let27!p () (Poly Int) (PAdd let23!p let20!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf8_sum_bit3 0)) ; native 0
(assert (< fresh_pf8_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_sum_bit2 0)) ; native 2
(assert (< fresh_pf7_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf6_sum_bit1 0)) ; native 4
(assert (< fresh_pf6_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf5_sum_bit0 0)) ; native 6
(assert (< fresh_pf5_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf3_sum_bit3 0)) ; native 8
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_sum_bit2 0)) ; native 10
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_sum_bit1 0)) ; native 12
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_sum_bit0 0)) ; native 14
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_uint 0)) ; native 16
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_uint 0)) ; native 18
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_uint 0)) ; native 20
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_uint 0)) ; native 22
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_sum_bit4 0)) ; native 24
(assert (< fresh_pf9_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_sum_bit4 0)) ; native 26
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let58) ; native 28
(assert let56) ; native 29
(assert let54) ; native 30
(assert let52) ; native 31
(assert let50) ; native 32
(assert let48) ; native 33
(assert let42) ; native 34
(assert let40) ; native 35
(assert let38) ; native 36
(assert let36) ; native 37
(assert let34) ; native 38
(assert let32) ; native 39
(assert let25) ; native 40
(assert let22) ; native 41
(assert (not let19)) ; native 42
; algebraic part
(assert (eqmodP1 let57!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let55!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let53!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let51!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let49!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let47!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let41!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let39!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let37!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let35!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let33!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let31!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let24!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (not (eqmodP1 let18!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 42
(check-sat)
(exit)
