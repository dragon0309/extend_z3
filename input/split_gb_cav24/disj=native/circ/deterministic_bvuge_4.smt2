; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_4.smt2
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
(declare-fun fresh_pf9_cmp_bit4 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf8_cmp_bit3 () Int)
(declare-fun fresh_pf7_cmp_bit2 () Int)
(declare-fun fresh_pf6_cmp_bit1 () Int)
(declare-fun fresh_pf5_cmp_bit0 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf9_cmp_bit4)
(define-fun let1 () Int fresh_pf4_cmp_bit4)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 16)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 8)
(define-fun let15 () Int fresh_pf8_cmp_bit3)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 4)
(define-fun let18 () Int fresh_pf7_cmp_bit2)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 2)
(define-fun let21 () Int fresh_pf6_cmp_bit1)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int fresh_pf5_cmp_bit0)
(define-fun let24 () Int (+ let23 let22 let19 let16 let13))
(define-fun let25 () Bool (= (mod (- let24 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let0 let0))
(define-fun let27 () Bool (= (mod (- let26 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let15 let15))
(define-fun let29 () Bool (= (mod (- let28 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let18 let18))
(define-fun let31 () Bool (= (mod (- let30 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int (* let21 let21))
(define-fun let33 () Bool (= (mod (- let32 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (* let23 let23))
(define-fun let35 () Bool (= (mod (- let34 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let33 let31 let29 let27 let25))
(define-fun let37 () Int (- let4))
(define-fun let38 () Int (+ let7 let37 let10))
(define-fun let39 () Int (* let1 let10))
(define-fun let40 () Int fresh_pf3_cmp_bit3)
(define-fun let41 () Int (* let40 let14))
(define-fun let42 () Int fresh_pf2_cmp_bit2)
(define-fun let43 () Int (* let42 let17))
(define-fun let44 () Int fresh_pf1_cmp_bit1)
(define-fun let45 () Int (* let44 let20))
(define-fun let46 () Int fresh_pf0_cmp_bit0)
(define-fun let47 () Int (+ let46 let45 let43 let41 let39))
(define-fun let48 () Bool (= (mod (- let47 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let1 let1))
(define-fun let50 () Bool (= (mod (- let49 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let40 let40))
(define-fun let52 () Bool (= (mod (- let51 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let42 let42))
(define-fun let54 () Bool (= (mod (- let53 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let44 let44))
(define-fun let56 () Bool (= (mod (- let55 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let46 let46))
(define-fun let58 () Bool (= (mod (- let57 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Bool (and let58 let56 let54 let52 let50 let48))
(define-fun let60 () Bool (and let59 let36 let9))
(define-fun let61 () Bool (=> let60 let2))
(define-fun let62 () Bool (not let61))
(define-fun let46!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let57!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let44!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let55!p () (Poly Int) (PMul let44!p let44!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let53!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let51!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let49!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let20!p () (Poly Int) (PConst 2))
(define-fun let45!p () (Poly Int) (PMul let44!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 4))
(define-fun let43!p () (Poly Int) (PMul let42!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 8))
(define-fun let41!p () (Poly Int) (PMul let40!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 16))
(define-fun let39!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let47!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let46!p let45!p) let43!p) let41!p) let39!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let37!p () (Poly Int) (PNeg let4!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd let7!p let37!p) let10!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf5_cmp_bit0))
(define-fun let34!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf6_cmp_bit1))
(define-fun let32!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf7_cmp_bit2))
(define-fun let30!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf8_cmp_bit3))
(define-fun let28!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf9_cmp_bit4))
(define-fun let26!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let24!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let23!p let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf9_cmp_bit4 0)) ; native 0
(assert (< fresh_pf9_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 2
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_cmp_bit3 0)) ; native 12
(assert (< fresh_pf8_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf7_cmp_bit2 0)) ; native 14
(assert (< fresh_pf7_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf6_cmp_bit1 0)) ; native 16
(assert (< fresh_pf6_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf5_cmp_bit0 0)) ; native 18
(assert (< fresh_pf5_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 20
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 22
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 24
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 26
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let58) ; native 28
(assert let56) ; native 29
(assert let54) ; native 30
(assert let52) ; native 31
(assert let50) ; native 32
(assert let48) ; native 33
(assert let35) ; native 34
(assert let33) ; native 35
(assert let31) ; native 36
(assert let29) ; native 37
(assert let27) ; native 38
(assert let25) ; native 39
(assert let8) ; native 40
(assert let5) ; native 41
(assert (not let2)) ; native 42
; algebraic part
(assert (eqmodP1 let57!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let55!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let53!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let51!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let49!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let47!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let34!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let32!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let30!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let28!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let26!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let24!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 42
(check-sat)
(exit)
