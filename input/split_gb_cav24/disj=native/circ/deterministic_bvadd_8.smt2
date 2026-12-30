; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvadd_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 22/22/22/22 disj 0/0/0/0 neg 1/1/1/1 other 44/0/44/0; selectors 0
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
(declare-fun fresh_pf16_sum_bit7 () Int)
(declare-fun fresh_pf15_sum_bit6 () Int)
(declare-fun fresh_pf14_sum_bit5 () Int)
(declare-fun fresh_pf13_sum_bit4 () Int)
(declare-fun fresh_pf12_sum_bit3 () Int)
(declare-fun fresh_pf11_sum_bit2 () Int)
(declare-fun fresh_pf10_sum_bit1 () Int)
(declare-fun fresh_pf9_sum_bit0 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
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
(declare-fun fresh_pf17_sum_bit8 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int fresh_pf16_sum_bit7)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 64)
(define-fun let4 () Int fresh_pf15_sum_bit6)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 32)
(define-fun let7 () Int fresh_pf14_sum_bit5)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 16)
(define-fun let10 () Int fresh_pf13_sum_bit4)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 8)
(define-fun let13 () Int fresh_pf12_sum_bit3)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 4)
(define-fun let16 () Int fresh_pf11_sum_bit2)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2)
(define-fun let19 () Int fresh_pf10_sum_bit1)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int fresh_pf9_sum_bit0)
(define-fun let22 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2))
(define-fun let23 () Int fresh_pf7_sum_bit7)
(define-fun let24 () Int (* let23 let0))
(define-fun let25 () Int fresh_pf6_sum_bit6)
(define-fun let26 () Int (* let25 let3))
(define-fun let27 () Int fresh_pf5_sum_bit5)
(define-fun let28 () Int (* let27 let6))
(define-fun let29 () Int fresh_pf4_sum_bit4)
(define-fun let30 () Int (* let29 let9))
(define-fun let31 () Int fresh_pf3_sum_bit3)
(define-fun let32 () Int (* let31 let12))
(define-fun let33 () Int fresh_pf2_sum_bit2)
(define-fun let34 () Int (* let33 let15))
(define-fun let35 () Int fresh_pf1_sum_bit1)
(define-fun let36 () Int (* let35 let18))
(define-fun let37 () Int fresh_pf0_sum_bit0)
(define-fun let38 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24))
(define-fun let39 () Bool (= (mod (- let38 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int b_def_2_uint)
(define-fun let41 () Int b_def_1_uint)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int a_def_2_uint)
(define-fun let44 () Int a_def_1_uint)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let42))
(define-fun let47 () Int (+ let43 let40))
(define-fun let48 () Int 256)
(define-fun let49 () Int fresh_pf17_sum_bit8)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2 let50))
(define-fun let52 () Bool (= (mod (- let51 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let49 let49))
(define-fun let54 () Bool (= (mod (- let53 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let1 let1))
(define-fun let56 () Bool (= (mod (- let55 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let4 let4))
(define-fun let58 () Bool (= (mod (- let57 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let7 let7))
(define-fun let60 () Bool (= (mod (- let59 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let10 let10))
(define-fun let62 () Bool (= (mod (- let61 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let13 let13))
(define-fun let64 () Bool (= (mod (- let63 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let16 let16))
(define-fun let66 () Bool (= (mod (- let65 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let19 let19))
(define-fun let68 () Bool (= (mod (- let67 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let21 let21))
(define-fun let70 () Bool (= (mod (- let69 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Bool (and let70 let68 let66 let64 let62 let60 let58 let56 let54 let52))
(define-fun let72 () Int (+ let44 let41))
(define-fun let73 () Int fresh_pf8_sum_bit8)
(define-fun let74 () Int (* let73 let48))
(define-fun let75 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24 let74))
(define-fun let76 () Bool (= (mod (- let75 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let73 let73))
(define-fun let78 () Bool (= (mod (- let77 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let23 let23))
(define-fun let80 () Bool (= (mod (- let79 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let25 let25))
(define-fun let82 () Bool (= (mod (- let81 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let27 let27))
(define-fun let84 () Bool (= (mod (- let83 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let29 let29))
(define-fun let86 () Bool (= (mod (- let85 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let31 let31))
(define-fun let88 () Bool (= (mod (- let87 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let33 let33))
(define-fun let90 () Bool (= (mod (- let89 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let35 let35))
(define-fun let92 () Bool (= (mod (- let91 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let37 let37))
(define-fun let94 () Bool (= (mod (- let93 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Bool (and let94 let92 let90 let88 let86 let84 let82 let80 let78 let76))
(define-fun let96 () Bool (and let95 let71 let46))
(define-fun let97 () Bool (=> let96 let39))
(define-fun let98 () Bool (not let97))
(define-fun let37!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let93!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let91!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let89!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let87!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let85!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let83!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let81!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let79!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let77!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let36!p () (Poly Int) (PMul let35!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 4))
(define-fun let34!p () (Poly Int) (PMul let33!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 8))
(define-fun let32!p () (Poly Int) (PMul let31!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 16))
(define-fun let30!p () (Poly Int) (PMul let29!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 32))
(define-fun let28!p () (Poly Int) (PMul let27!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 64))
(define-fun let26!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 128))
(define-fun let24!p () (Poly Int) (PMul let23!p let0!p))
(define-fun let48!p () (Poly Int) (PConst 256))
(define-fun let74!p () (Poly Int) (PMul let73!p let48!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p) let74!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let41!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let72!p () (Poly Int) (PAdd let44!p let41!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf9_sum_bit0))
(define-fun let69!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf10_sum_bit1))
(define-fun let67!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf11_sum_bit2))
(define-fun let65!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf12_sum_bit3))
(define-fun let63!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf13_sum_bit4))
(define-fun let61!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf14_sum_bit5))
(define-fun let59!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf15_sum_bit6))
(define-fun let57!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf16_sum_bit7))
(define-fun let55!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf17_sum_bit8))
(define-fun let53!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let50!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let40!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let47!p () (Poly Int) (PAdd let43!p let40!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf16_sum_bit7 0)) ; native 0
(assert (< fresh_pf16_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf15_sum_bit6 0)) ; native 2
(assert (< fresh_pf15_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf14_sum_bit5 0)) ; native 4
(assert (< fresh_pf14_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf13_sum_bit4 0)) ; native 6
(assert (< fresh_pf13_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf12_sum_bit3 0)) ; native 8
(assert (< fresh_pf12_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf11_sum_bit2 0)) ; native 10
(assert (< fresh_pf11_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf10_sum_bit1 0)) ; native 12
(assert (< fresh_pf10_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_sum_bit0 0)) ; native 14
(assert (< fresh_pf9_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf7_sum_bit7 0)) ; native 16
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf6_sum_bit6 0)) ; native 18
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf5_sum_bit5 0)) ; native 20
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf4_sum_bit4 0)) ; native 22
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf3_sum_bit3 0)) ; native 24
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_sum_bit2 0)) ; native 26
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf1_sum_bit1 0)) ; native 28
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf0_sum_bit0 0)) ; native 30
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_uint 0)) ; native 32
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_uint 0)) ; native 34
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_uint 0)) ; native 36
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_uint 0)) ; native 38
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf17_sum_bit8 0)) ; native 40
(assert (< fresh_pf17_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf8_sum_bit8 0)) ; native 42
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert let94) ; native 44
(assert let92) ; native 45
(assert let90) ; native 46
(assert let88) ; native 47
(assert let86) ; native 48
(assert let84) ; native 49
(assert let82) ; native 50
(assert let80) ; native 51
(assert let78) ; native 52
(assert let76) ; native 53
(assert let70) ; native 54
(assert let68) ; native 55
(assert let66) ; native 56
(assert let64) ; native 57
(assert let62) ; native 58
(assert let60) ; native 59
(assert let58) ; native 60
(assert let56) ; native 61
(assert let54) ; native 62
(assert let52) ; native 63
(assert let45) ; native 64
(assert let42) ; native 65
(assert (not let39)) ; native 66
; algebraic part
(assert (eqmodP1 let93!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let91!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let89!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let87!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let85!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let83!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let81!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let79!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let77!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let75!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let69!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let67!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let65!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let63!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let61!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let59!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let57!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let55!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let53!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let51!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (not (eqmodP1 let38!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 66
(check-sat)
(exit)
