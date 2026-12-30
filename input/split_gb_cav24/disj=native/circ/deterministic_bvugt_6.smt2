; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvugt_6.smt2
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
(declare-fun fresh_pf13_cmp_bit6 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf12_cmp_bit5 () Int)
(declare-fun fresh_pf11_cmp_bit4 () Int)
(declare-fun fresh_pf10_cmp_bit3 () Int)
(declare-fun fresh_pf9_cmp_bit2 () Int)
(declare-fun fresh_pf8_cmp_bit1 () Int)
(declare-fun fresh_pf7_cmp_bit0 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf13_cmp_bit6)
(define-fun let1 () Int fresh_pf6_cmp_bit6)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 63)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int 64)
(define-fun let14 () Int (* let0 let13))
(define-fun let15 () Int 32)
(define-fun let16 () Int fresh_pf12_cmp_bit5)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 16)
(define-fun let19 () Int fresh_pf11_cmp_bit4)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 8)
(define-fun let22 () Int fresh_pf10_cmp_bit3)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 4)
(define-fun let25 () Int fresh_pf9_cmp_bit2)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 2)
(define-fun let28 () Int fresh_pf8_cmp_bit1)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int fresh_pf7_cmp_bit0)
(define-fun let31 () Int (+ let30 let29 let26 let23 let20 let17 let14))
(define-fun let32 () Bool (= (mod (- let31 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int (* let0 let0))
(define-fun let34 () Bool (= (mod (- let33 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let16 let16))
(define-fun let36 () Bool (= (mod (- let35 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let19 let19))
(define-fun let38 () Bool (= (mod (- let37 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let22 let22))
(define-fun let40 () Bool (= (mod (- let39 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let25 let25))
(define-fun let42 () Bool (= (mod (- let41 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let28 let28))
(define-fun let44 () Bool (= (mod (- let43 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let30 let30))
(define-fun let46 () Bool (= (mod (- let45 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (and let46 let44 let42 let40 let38 let36 let34 let32))
(define-fun let48 () Int (- let4))
(define-fun let49 () Int (+ let7 let48 let10))
(define-fun let50 () Int (* let1 let13))
(define-fun let51 () Int fresh_pf5_cmp_bit5)
(define-fun let52 () Int (* let51 let15))
(define-fun let53 () Int fresh_pf4_cmp_bit4)
(define-fun let54 () Int (* let53 let18))
(define-fun let55 () Int fresh_pf3_cmp_bit3)
(define-fun let56 () Int (* let55 let21))
(define-fun let57 () Int fresh_pf2_cmp_bit2)
(define-fun let58 () Int (* let57 let24))
(define-fun let59 () Int fresh_pf1_cmp_bit1)
(define-fun let60 () Int (* let59 let27))
(define-fun let61 () Int fresh_pf0_cmp_bit0)
(define-fun let62 () Int (+ let61 let60 let58 let56 let54 let52 let50))
(define-fun let63 () Bool (= (mod (- let62 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let1 let1))
(define-fun let65 () Bool (= (mod (- let64 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let51 let51))
(define-fun let67 () Bool (= (mod (- let66 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let53 let53))
(define-fun let69 () Bool (= (mod (- let68 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let55 let55))
(define-fun let71 () Bool (= (mod (- let70 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let57 let57))
(define-fun let73 () Bool (= (mod (- let72 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let59 let59))
(define-fun let75 () Bool (= (mod (- let74 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let61 let61))
(define-fun let77 () Bool (= (mod (- let76 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Bool (and let77 let75 let73 let71 let69 let67 let65 let63))
(define-fun let79 () Bool (and let78 let47 let9))
(define-fun let80 () Bool (=> let79 let2))
(define-fun let81 () Bool (not let80))
(define-fun let61!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let76!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let74!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let72!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let70!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let68!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let66!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let64!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let27!p () (Poly Int) (PConst 2))
(define-fun let60!p () (Poly Int) (PMul let59!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 4))
(define-fun let58!p () (Poly Int) (PMul let57!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 8))
(define-fun let56!p () (Poly Int) (PMul let55!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 16))
(define-fun let54!p () (Poly Int) (PMul let53!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 32))
(define-fun let52!p () (Poly Int) (PMul let51!p let15!p))
(define-fun let13!p () (Poly Int) (PConst 64))
(define-fun let50!p () (Poly Int) (PMul let1!p let13!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let60!p) let58!p) let56!p) let54!p) let52!p) let50!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let48!p () (Poly Int) (PNeg let4!p))
(define-fun let10!p () (Poly Int) (PConst 63))
(define-fun let49!p () (Poly Int) (PAdd (PAdd let7!p let48!p) let10!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf7_cmp_bit0))
(define-fun let45!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf8_cmp_bit1))
(define-fun let43!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf9_cmp_bit2))
(define-fun let41!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf10_cmp_bit3))
(define-fun let39!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf11_cmp_bit4))
(define-fun let37!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf12_cmp_bit5))
(define-fun let35!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf13_cmp_bit6))
(define-fun let33!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let24!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let0!p let13!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let29!p) let26!p) let23!p) let20!p) let17!p) let14!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf13_cmp_bit6 0)) ; native 0
(assert (< fresh_pf13_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 2
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf12_cmp_bit5 0)) ; native 12
(assert (< fresh_pf12_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf11_cmp_bit4 0)) ; native 14
(assert (< fresh_pf11_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf10_cmp_bit3 0)) ; native 16
(assert (< fresh_pf10_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf9_cmp_bit2 0)) ; native 18
(assert (< fresh_pf9_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf8_cmp_bit1 0)) ; native 20
(assert (< fresh_pf8_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf7_cmp_bit0 0)) ; native 22
(assert (< fresh_pf7_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 24
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 26
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 28
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 30
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 32
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 34
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert let77) ; native 36
(assert let75) ; native 37
(assert let73) ; native 38
(assert let71) ; native 39
(assert let69) ; native 40
(assert let67) ; native 41
(assert let65) ; native 42
(assert let63) ; native 43
(assert let46) ; native 44
(assert let44) ; native 45
(assert let42) ; native 46
(assert let40) ; native 47
(assert let38) ; native 48
(assert let36) ; native 49
(assert let34) ; native 50
(assert let32) ; native 51
(assert let8) ; native 52
(assert let5) ; native 53
(assert (not let2)) ; native 54
; algebraic part
(assert (eqmodP1 let76!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let74!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let72!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let70!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let68!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let66!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let64!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let62!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let45!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let43!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let41!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let39!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let37!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let35!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let33!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let31!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 54
(check-sat)
(exit)
