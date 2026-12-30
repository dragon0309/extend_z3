; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun fresh_pf14_sum_bit4 () Int)
(declare-fun fresh_pf13_sum_bit3 () Int)
(declare-fun fresh_pf12_sum_bit2 () Int)
(declare-fun fresh_pf11_sum_bit1 () Int)
(declare-fun fresh_pf10_sum_bit0 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf19_sum_bit9 () Int)
(declare-fun fresh_pf18_sum_bit8 () Int)
(declare-fun fresh_pf17_sum_bit7 () Int)
(declare-fun fresh_pf16_sum_bit6 () Int)
(declare-fun fresh_pf15_sum_bit5 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(define-fun let0 () Int 16)
(define-fun let1 () Int fresh_pf14_sum_bit4)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 8)
(define-fun let4 () Int fresh_pf13_sum_bit3)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 4)
(define-fun let7 () Int fresh_pf12_sum_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 2)
(define-fun let10 () Int fresh_pf11_sum_bit1)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int fresh_pf10_sum_bit0)
(define-fun let13 () Int (+ let12 let11 let8 let5 let2))
(define-fun let14 () Int fresh_pf4_sum_bit4)
(define-fun let15 () Int (* let14 let0))
(define-fun let16 () Int fresh_pf3_sum_bit3)
(define-fun let17 () Int (* let16 let3))
(define-fun let18 () Int fresh_pf2_sum_bit2)
(define-fun let19 () Int (* let18 let6))
(define-fun let20 () Int fresh_pf1_sum_bit1)
(define-fun let21 () Int (* let20 let9))
(define-fun let22 () Int fresh_pf0_sum_bit0)
(define-fun let23 () Int (+ let22 let21 let19 let17 let15))
(define-fun let24 () Bool (= (mod (- let23 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int b_def_2_uint)
(define-fun let26 () Int b_def_1_uint)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_uint)
(define-fun let29 () Int a_def_1_uint)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let27))
(define-fun let32 () Int (* let28 let25))
(define-fun let33 () Int 512)
(define-fun let34 () Int fresh_pf19_sum_bit9)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Int 256)
(define-fun let37 () Int fresh_pf18_sum_bit8)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int 128)
(define-fun let40 () Int fresh_pf17_sum_bit7)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Int 64)
(define-fun let43 () Int fresh_pf16_sum_bit6)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int 32)
(define-fun let46 () Int fresh_pf15_sum_bit5)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int (+ let12 let11 let8 let5 let2 let47 let44 let41 let38 let35))
(define-fun let49 () Bool (= (mod (- let48 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let34 let34))
(define-fun let51 () Bool (= (mod (- let50 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let37 let37))
(define-fun let53 () Bool (= (mod (- let52 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let40 let40))
(define-fun let55 () Bool (= (mod (- let54 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let43 let43))
(define-fun let57 () Bool (= (mod (- let56 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let46 let46))
(define-fun let59 () Bool (= (mod (- let58 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let1 let1))
(define-fun let61 () Bool (= (mod (- let60 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let4 let4))
(define-fun let63 () Bool (= (mod (- let62 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let7 let7))
(define-fun let65 () Bool (= (mod (- let64 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let10 let10))
(define-fun let67 () Bool (= (mod (- let66 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let12 let12))
(define-fun let69 () Bool (= (mod (- let68 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (and let69 let67 let65 let63 let61 let59 let57 let55 let53 let51 let49))
(define-fun let71 () Int (* let29 let26))
(define-fun let72 () Int fresh_pf9_sum_bit9)
(define-fun let73 () Int (* let72 let33))
(define-fun let74 () Int fresh_pf8_sum_bit8)
(define-fun let75 () Int (* let74 let36))
(define-fun let76 () Int fresh_pf7_sum_bit7)
(define-fun let77 () Int (* let76 let39))
(define-fun let78 () Int fresh_pf6_sum_bit6)
(define-fun let79 () Int (* let78 let42))
(define-fun let80 () Int fresh_pf5_sum_bit5)
(define-fun let81 () Int (* let80 let45))
(define-fun let82 () Int (+ let22 let21 let19 let17 let15 let81 let79 let77 let75 let73))
(define-fun let83 () Bool (= (mod (- let82 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let72 let72))
(define-fun let85 () Bool (= (mod (- let84 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let74 let74))
(define-fun let87 () Bool (= (mod (- let86 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let76 let76))
(define-fun let89 () Bool (= (mod (- let88 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let78 let78))
(define-fun let91 () Bool (= (mod (- let90 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let80 let80))
(define-fun let93 () Bool (= (mod (- let92 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let14 let14))
(define-fun let95 () Bool (= (mod (- let94 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let16 let16))
(define-fun let97 () Bool (= (mod (- let96 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let18 let18))
(define-fun let99 () Bool (= (mod (- let98 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let20 let20))
(define-fun let101 () Bool (= (mod (- let100 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let22 let22))
(define-fun let103 () Bool (= (mod (- let102 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Bool (and let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83))
(define-fun let105 () Bool (and let104 let70 let31))
(define-fun let106 () Bool (=> let105 let24))
(define-fun let107 () Bool (not let106))
(define-fun let22!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let102!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let100!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let98!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let96!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let14!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let94!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let80!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let92!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let90!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let88!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let86!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let84!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let9!p () (Poly Int) (PConst 2))
(define-fun let21!p () (Poly Int) (PMul let20!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 4))
(define-fun let19!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 8))
(define-fun let17!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let15!p () (Poly Int) (PMul let14!p let0!p))
(define-fun let45!p () (Poly Int) (PConst 32))
(define-fun let81!p () (Poly Int) (PMul let80!p let45!p))
(define-fun let42!p () (Poly Int) (PConst 64))
(define-fun let79!p () (Poly Int) (PMul let78!p let42!p))
(define-fun let39!p () (Poly Int) (PConst 128))
(define-fun let77!p () (Poly Int) (PMul let76!p let39!p))
(define-fun let36!p () (Poly Int) (PConst 256))
(define-fun let75!p () (Poly Int) (PMul let74!p let36!p))
(define-fun let33!p () (Poly Int) (PConst 512))
(define-fun let73!p () (Poly Int) (PMul let72!p let33!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p) let81!p) let79!p) let77!p) let75!p) let73!p))
(define-fun let29!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let26!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let71!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf10_sum_bit0))
(define-fun let68!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf11_sum_bit1))
(define-fun let66!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf12_sum_bit2))
(define-fun let64!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf13_sum_bit3))
(define-fun let62!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf14_sum_bit4))
(define-fun let60!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf15_sum_bit5))
(define-fun let58!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf16_sum_bit6))
(define-fun let56!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf17_sum_bit7))
(define-fun let54!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf18_sum_bit8))
(define-fun let52!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf19_sum_bit9))
(define-fun let50!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let36!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let33!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p) let47!p) let44!p) let41!p) let38!p) let35!p))
(define-fun let28!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let25!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let32!p () (Poly Int) (PMul let28!p let25!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf14_sum_bit4 0)) ; native 0
(assert (< fresh_pf14_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_sum_bit3 0)) ; native 2
(assert (< fresh_pf13_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf12_sum_bit2 0)) ; native 4
(assert (< fresh_pf12_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf11_sum_bit1 0)) ; native 6
(assert (< fresh_pf11_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf10_sum_bit0 0)) ; native 8
(assert (< fresh_pf10_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_sum_bit4 0)) ; native 10
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_sum_bit3 0)) ; native 12
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_sum_bit2 0)) ; native 14
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_sum_bit1 0)) ; native 16
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_sum_bit0 0)) ; native 18
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_uint 0)) ; native 20
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_uint 0)) ; native 22
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_uint 0)) ; native 24
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_uint 0)) ; native 26
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf19_sum_bit9 0)) ; native 28
(assert (< fresh_pf19_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf18_sum_bit8 0)) ; native 30
(assert (< fresh_pf18_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf17_sum_bit7 0)) ; native 32
(assert (< fresh_pf17_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf16_sum_bit6 0)) ; native 34
(assert (< fresh_pf16_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf15_sum_bit5 0)) ; native 36
(assert (< fresh_pf15_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf9_sum_bit9 0)) ; native 38
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf8_sum_bit8 0)) ; native 40
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf7_sum_bit7 0)) ; native 42
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf6_sum_bit6 0)) ; native 44
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf5_sum_bit5 0)) ; native 46
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let103) ; native 48
(assert let101) ; native 49
(assert let99) ; native 50
(assert let97) ; native 51
(assert let95) ; native 52
(assert let93) ; native 53
(assert let91) ; native 54
(assert let89) ; native 55
(assert let87) ; native 56
(assert let85) ; native 57
(assert let83) ; native 58
(assert let69) ; native 59
(assert let67) ; native 60
(assert let65) ; native 61
(assert let63) ; native 62
(assert let61) ; native 63
(assert let59) ; native 64
(assert let57) ; native 65
(assert let55) ; native 66
(assert let53) ; native 67
(assert let51) ; native 68
(assert let49) ; native 69
(assert let30) ; native 70
(assert let27) ; native 71
(assert (not let24)) ; native 72
; algebraic part
(assert (eqmodP1 let102!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let100!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let98!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let96!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let94!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let92!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let90!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let88!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let86!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let84!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let82!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let68!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let66!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let64!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let62!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let60!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let58!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let56!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let54!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let52!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let50!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let48!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (not (eqmodP1 let23!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 72
(check-sat)
(exit)
