; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvule_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun fresh_pf15_cmp_bit7 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf14_cmp_bit6 () Int)
(declare-fun fresh_pf13_cmp_bit5 () Int)
(declare-fun fresh_pf12_cmp_bit4 () Int)
(declare-fun fresh_pf11_cmp_bit3 () Int)
(declare-fun fresh_pf10_cmp_bit2 () Int)
(declare-fun fresh_pf9_cmp_bit1 () Int)
(declare-fun fresh_pf8_cmp_bit0 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf15_cmp_bit7)
(define-fun let1 () Int fresh_pf7_cmp_bit7)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 128)
(define-fun let11 () Int (- let6))
(define-fun let12 () Int (+ let3 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 64)
(define-fun let15 () Int fresh_pf14_cmp_bit6)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 32)
(define-fun let18 () Int fresh_pf13_cmp_bit5)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 16)
(define-fun let21 () Int fresh_pf12_cmp_bit4)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 8)
(define-fun let24 () Int fresh_pf11_cmp_bit3)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 4)
(define-fun let27 () Int fresh_pf10_cmp_bit2)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 2)
(define-fun let30 () Int fresh_pf9_cmp_bit1)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int fresh_pf8_cmp_bit0)
(define-fun let33 () Int (+ let32 let31 let28 let25 let22 let19 let16 let13))
(define-fun let34 () Bool (= (mod (- let33 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let0 let0))
(define-fun let36 () Bool (= (mod (- let35 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let15 let15))
(define-fun let38 () Bool (= (mod (- let37 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let18 let18))
(define-fun let40 () Bool (= (mod (- let39 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let21 let21))
(define-fun let42 () Bool (= (mod (- let41 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let24 let24))
(define-fun let44 () Bool (= (mod (- let43 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let27 let27))
(define-fun let46 () Bool (= (mod (- let45 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let30 let30))
(define-fun let48 () Bool (= (mod (- let47 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let32 let32))
(define-fun let50 () Bool (= (mod (- let49 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let48 let46 let44 let42 let40 let38 let36 let34))
(define-fun let52 () Int (- let7))
(define-fun let53 () Int (+ let4 let52 let10))
(define-fun let54 () Int (* let1 let10))
(define-fun let55 () Int fresh_pf6_cmp_bit6)
(define-fun let56 () Int (* let55 let14))
(define-fun let57 () Int fresh_pf5_cmp_bit5)
(define-fun let58 () Int (* let57 let17))
(define-fun let59 () Int fresh_pf4_cmp_bit4)
(define-fun let60 () Int (* let59 let20))
(define-fun let61 () Int fresh_pf3_cmp_bit3)
(define-fun let62 () Int (* let61 let23))
(define-fun let63 () Int fresh_pf2_cmp_bit2)
(define-fun let64 () Int (* let63 let26))
(define-fun let65 () Int fresh_pf1_cmp_bit1)
(define-fun let66 () Int (* let65 let29))
(define-fun let67 () Int fresh_pf0_cmp_bit0)
(define-fun let68 () Int (+ let67 let66 let64 let62 let60 let58 let56 let54))
(define-fun let69 () Bool (= (mod (- let68 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let1 let1))
(define-fun let71 () Bool (= (mod (- let70 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let55 let55))
(define-fun let73 () Bool (= (mod (- let72 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let57 let57))
(define-fun let75 () Bool (= (mod (- let74 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let59 let59))
(define-fun let77 () Bool (= (mod (- let76 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let61 let61))
(define-fun let79 () Bool (= (mod (- let78 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let63 let63))
(define-fun let81 () Bool (= (mod (- let80 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let65 let65))
(define-fun let83 () Bool (= (mod (- let82 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let67 let67))
(define-fun let85 () Bool (= (mod (- let84 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (and let85 let83 let81 let79 let77 let75 let73 let71 let69))
(define-fun let87 () Bool (and let86 let51 let9))
(define-fun let88 () Bool (=> let87 let2))
(define-fun let89 () Bool (not let88))
(define-fun let67!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let84!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let82!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let80!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let78!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let76!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let74!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let72!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let70!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let29!p () (Poly Int) (PConst 2))
(define-fun let66!p () (Poly Int) (PMul let65!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 4))
(define-fun let64!p () (Poly Int) (PMul let63!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 8))
(define-fun let62!p () (Poly Int) (PMul let61!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 16))
(define-fun let60!p () (Poly Int) (PMul let59!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 32))
(define-fun let58!p () (Poly Int) (PMul let57!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 64))
(define-fun let56!p () (Poly Int) (PMul let55!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 128))
(define-fun let54!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let67!p let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let52!p () (Poly Int) (PNeg let7!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let4!p let52!p) let10!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf8_cmp_bit0))
(define-fun let49!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf9_cmp_bit1))
(define-fun let47!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf10_cmp_bit2))
(define-fun let45!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf11_cmp_bit3))
(define-fun let43!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf12_cmp_bit4))
(define-fun let41!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf13_cmp_bit5))
(define-fun let39!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf14_cmp_bit6))
(define-fun let37!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf15_cmp_bit7))
(define-fun let35!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let6!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let3!p let11!p) let10!p))
; native part
(assert (>= fresh_pf15_cmp_bit7 0)) ; native 0
(assert (< fresh_pf15_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 2
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf14_cmp_bit6 0)) ; native 12
(assert (< fresh_pf14_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf13_cmp_bit5 0)) ; native 14
(assert (< fresh_pf13_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf12_cmp_bit4 0)) ; native 16
(assert (< fresh_pf12_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf11_cmp_bit3 0)) ; native 18
(assert (< fresh_pf11_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf10_cmp_bit2 0)) ; native 20
(assert (< fresh_pf10_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf9_cmp_bit1 0)) ; native 22
(assert (< fresh_pf9_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf8_cmp_bit0 0)) ; native 24
(assert (< fresh_pf8_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 26
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 28
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 30
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 32
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 34
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 36
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 38
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let85) ; native 40
(assert let83) ; native 41
(assert let81) ; native 42
(assert let79) ; native 43
(assert let77) ; native 44
(assert let75) ; native 45
(assert let73) ; native 46
(assert let71) ; native 47
(assert let69) ; native 48
(assert let50) ; native 49
(assert let48) ; native 50
(assert let46) ; native 51
(assert let44) ; native 52
(assert let42) ; native 53
(assert let40) ; native 54
(assert let38) ; native 55
(assert let36) ; native 56
(assert let34) ; native 57
(assert let8) ; native 58
(assert let5) ; native 59
(assert (not let2)) ; native 60
; algebraic part
(assert (eqmodP1 let84!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let82!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let80!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let78!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let76!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let74!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let72!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let70!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let68!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let49!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let47!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let45!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let43!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let41!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let39!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let37!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let35!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let33!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 60
(check-sat)
(exit)
