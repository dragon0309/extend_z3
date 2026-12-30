; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvadd_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 36/0/36/0; selectors 0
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
(declare-fun fresh_pf12_sum_bit5 () Int)
(declare-fun fresh_pf11_sum_bit4 () Int)
(declare-fun fresh_pf10_sum_bit3 () Int)
(declare-fun fresh_pf9_sum_bit2 () Int)
(declare-fun fresh_pf8_sum_bit1 () Int)
(declare-fun fresh_pf7_sum_bit0 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf13_sum_bit6 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(define-fun let0 () Int 32)
(define-fun let1 () Int fresh_pf12_sum_bit5)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 16)
(define-fun let4 () Int fresh_pf11_sum_bit4)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 8)
(define-fun let7 () Int fresh_pf10_sum_bit3)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 4)
(define-fun let10 () Int fresh_pf9_sum_bit2)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 2)
(define-fun let13 () Int fresh_pf8_sum_bit1)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int fresh_pf7_sum_bit0)
(define-fun let16 () Int (+ let15 let14 let11 let8 let5 let2))
(define-fun let17 () Int fresh_pf5_sum_bit5)
(define-fun let18 () Int (* let17 let0))
(define-fun let19 () Int fresh_pf4_sum_bit4)
(define-fun let20 () Int (* let19 let3))
(define-fun let21 () Int fresh_pf3_sum_bit3)
(define-fun let22 () Int (* let21 let6))
(define-fun let23 () Int fresh_pf2_sum_bit2)
(define-fun let24 () Int (* let23 let9))
(define-fun let25 () Int fresh_pf1_sum_bit1)
(define-fun let26 () Int (* let25 let12))
(define-fun let27 () Int fresh_pf0_sum_bit0)
(define-fun let28 () Int (+ let27 let26 let24 let22 let20 let18))
(define-fun let29 () Bool (= (mod (- let28 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_uint)
(define-fun let31 () Int b_def_1_uint)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int a_def_2_uint)
(define-fun let34 () Int a_def_1_uint)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let32))
(define-fun let37 () Int (+ let33 let30))
(define-fun let38 () Int 64)
(define-fun let39 () Int fresh_pf13_sum_bit6)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int (+ let15 let14 let11 let8 let5 let2 let40))
(define-fun let42 () Bool (= (mod (- let41 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let39 let39))
(define-fun let44 () Bool (= (mod (- let43 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let1 let1))
(define-fun let46 () Bool (= (mod (- let45 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let4 let4))
(define-fun let48 () Bool (= (mod (- let47 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let7 let7))
(define-fun let50 () Bool (= (mod (- let49 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let10 let10))
(define-fun let52 () Bool (= (mod (- let51 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let13 let13))
(define-fun let54 () Bool (= (mod (- let53 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let15 let15))
(define-fun let56 () Bool (= (mod (- let55 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Bool (and let56 let54 let52 let50 let48 let46 let44 let42))
(define-fun let58 () Int (+ let34 let31))
(define-fun let59 () Int fresh_pf6_sum_bit6)
(define-fun let60 () Int (* let59 let38))
(define-fun let61 () Int (+ let27 let26 let24 let22 let20 let18 let60))
(define-fun let62 () Bool (= (mod (- let61 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let59 let59))
(define-fun let64 () Bool (= (mod (- let63 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let17 let17))
(define-fun let66 () Bool (= (mod (- let65 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let19 let19))
(define-fun let68 () Bool (= (mod (- let67 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let21 let21))
(define-fun let70 () Bool (= (mod (- let69 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let23 let23))
(define-fun let72 () Bool (= (mod (- let71 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let25 let25))
(define-fun let74 () Bool (= (mod (- let73 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let27 let27))
(define-fun let76 () Bool (= (mod (- let75 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Bool (and let76 let74 let72 let70 let68 let66 let64 let62))
(define-fun let78 () Bool (and let77 let57 let36))
(define-fun let79 () Bool (=> let78 let29))
(define-fun let80 () Bool (not let79))
(define-fun let27!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let75!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let73!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let71!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let69!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let67!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let17!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let65!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let63!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let12!p () (Poly Int) (PConst 2))
(define-fun let26!p () (Poly Int) (PMul let25!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 4))
(define-fun let24!p () (Poly Int) (PMul let23!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 8))
(define-fun let22!p () (Poly Int) (PMul let21!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 16))
(define-fun let20!p () (Poly Int) (PMul let19!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 32))
(define-fun let18!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let38!p () (Poly Int) (PConst 64))
(define-fun let60!p () (Poly Int) (PMul let59!p let38!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let26!p) let24!p) let22!p) let20!p) let18!p) let60!p))
(define-fun let34!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let31!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let58!p () (Poly Int) (PAdd let34!p let31!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf7_sum_bit0))
(define-fun let55!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf8_sum_bit1))
(define-fun let53!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf9_sum_bit2))
(define-fun let51!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf10_sum_bit3))
(define-fun let49!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf11_sum_bit4))
(define-fun let47!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf12_sum_bit5))
(define-fun let45!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf13_sum_bit6))
(define-fun let43!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let15!p let14!p) let11!p) let8!p) let5!p) let2!p) let40!p))
(define-fun let33!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let30!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let37!p () (Poly Int) (PAdd let33!p let30!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let26!p) let24!p) let22!p) let20!p) let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let15!p let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf12_sum_bit5 0)) ; native 0
(assert (< fresh_pf12_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf11_sum_bit4 0)) ; native 2
(assert (< fresh_pf11_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf10_sum_bit3 0)) ; native 4
(assert (< fresh_pf10_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf9_sum_bit2 0)) ; native 6
(assert (< fresh_pf9_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf8_sum_bit1 0)) ; native 8
(assert (< fresh_pf8_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf7_sum_bit0 0)) ; native 10
(assert (< fresh_pf7_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf5_sum_bit5 0)) ; native 12
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf4_sum_bit4 0)) ; native 14
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_sum_bit3 0)) ; native 16
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_sum_bit2 0)) ; native 18
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf1_sum_bit1 0)) ; native 20
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf0_sum_bit0 0)) ; native 22
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_uint 0)) ; native 24
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_uint 0)) ; native 26
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_uint 0)) ; native 28
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_uint 0)) ; native 30
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf13_sum_bit6 0)) ; native 32
(assert (< fresh_pf13_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf6_sum_bit6 0)) ; native 34
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert let76) ; native 36
(assert let74) ; native 37
(assert let72) ; native 38
(assert let70) ; native 39
(assert let68) ; native 40
(assert let66) ; native 41
(assert let64) ; native 42
(assert let62) ; native 43
(assert let56) ; native 44
(assert let54) ; native 45
(assert let52) ; native 46
(assert let50) ; native 47
(assert let48) ; native 48
(assert let46) ; native 49
(assert let44) ; native 50
(assert let42) ; native 51
(assert let35) ; native 52
(assert let32) ; native 53
(assert (not let29)) ; native 54
; algebraic part
(assert (eqmodP1 let75!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let73!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let71!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let69!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let67!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let65!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let63!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let61!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let55!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let53!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let51!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let49!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let47!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let45!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let43!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let41!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (not (eqmodP1 let28!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 54
(check-sat)
(exit)
