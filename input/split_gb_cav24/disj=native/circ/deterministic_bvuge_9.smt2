; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_9.smt2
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
(declare-fun fresh_pf19_cmp_bit9 () Int)
(declare-fun fresh_pf9_cmp_bit9 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf18_cmp_bit8 () Int)
(declare-fun fresh_pf17_cmp_bit7 () Int)
(declare-fun fresh_pf16_cmp_bit6 () Int)
(declare-fun fresh_pf15_cmp_bit5 () Int)
(declare-fun fresh_pf14_cmp_bit4 () Int)
(declare-fun fresh_pf13_cmp_bit3 () Int)
(declare-fun fresh_pf12_cmp_bit2 () Int)
(declare-fun fresh_pf11_cmp_bit1 () Int)
(declare-fun fresh_pf10_cmp_bit0 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf19_cmp_bit9)
(define-fun let1 () Int fresh_pf9_cmp_bit9)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 512)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 256)
(define-fun let15 () Int fresh_pf18_cmp_bit8)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 128)
(define-fun let18 () Int fresh_pf17_cmp_bit7)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 64)
(define-fun let21 () Int fresh_pf16_cmp_bit6)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 32)
(define-fun let24 () Int fresh_pf15_cmp_bit5)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 16)
(define-fun let27 () Int fresh_pf14_cmp_bit4)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 8)
(define-fun let30 () Int fresh_pf13_cmp_bit3)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 4)
(define-fun let33 () Int fresh_pf12_cmp_bit2)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 2)
(define-fun let36 () Int fresh_pf11_cmp_bit1)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int fresh_pf10_cmp_bit0)
(define-fun let39 () Int (+ let38 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let40 () Bool (= (mod (- let39 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let0 let0))
(define-fun let42 () Bool (= (mod (- let41 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let15 let15))
(define-fun let44 () Bool (= (mod (- let43 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let18 let18))
(define-fun let46 () Bool (= (mod (- let45 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let21 let21))
(define-fun let48 () Bool (= (mod (- let47 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let24 let24))
(define-fun let50 () Bool (= (mod (- let49 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let27 let27))
(define-fun let52 () Bool (= (mod (- let51 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let30 let30))
(define-fun let54 () Bool (= (mod (- let53 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let33 let33))
(define-fun let56 () Bool (= (mod (- let55 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let36 let36))
(define-fun let58 () Bool (= (mod (- let57 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let38 let38))
(define-fun let60 () Bool (= (mod (- let59 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let58 let56 let54 let52 let50 let48 let46 let44 let42 let40))
(define-fun let62 () Int (- let4))
(define-fun let63 () Int (+ let7 let62 let10))
(define-fun let64 () Int (* let1 let10))
(define-fun let65 () Int fresh_pf8_cmp_bit8)
(define-fun let66 () Int (* let65 let14))
(define-fun let67 () Int fresh_pf7_cmp_bit7)
(define-fun let68 () Int (* let67 let17))
(define-fun let69 () Int fresh_pf6_cmp_bit6)
(define-fun let70 () Int (* let69 let20))
(define-fun let71 () Int fresh_pf5_cmp_bit5)
(define-fun let72 () Int (* let71 let23))
(define-fun let73 () Int fresh_pf4_cmp_bit4)
(define-fun let74 () Int (* let73 let26))
(define-fun let75 () Int fresh_pf3_cmp_bit3)
(define-fun let76 () Int (* let75 let29))
(define-fun let77 () Int fresh_pf2_cmp_bit2)
(define-fun let78 () Int (* let77 let32))
(define-fun let79 () Int fresh_pf1_cmp_bit1)
(define-fun let80 () Int (* let79 let35))
(define-fun let81 () Int fresh_pf0_cmp_bit0)
(define-fun let82 () Int (+ let81 let80 let78 let76 let74 let72 let70 let68 let66 let64))
(define-fun let83 () Bool (= (mod (- let82 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let1 let1))
(define-fun let85 () Bool (= (mod (- let84 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let65 let65))
(define-fun let87 () Bool (= (mod (- let86 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let67 let67))
(define-fun let89 () Bool (= (mod (- let88 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let69 let69))
(define-fun let91 () Bool (= (mod (- let90 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let71 let71))
(define-fun let93 () Bool (= (mod (- let92 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let73 let73))
(define-fun let95 () Bool (= (mod (- let94 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let75 let75))
(define-fun let97 () Bool (= (mod (- let96 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let77 let77))
(define-fun let99 () Bool (= (mod (- let98 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let79 let79))
(define-fun let101 () Bool (= (mod (- let100 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let81 let81))
(define-fun let103 () Bool (= (mod (- let102 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Bool (and let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83))
(define-fun let105 () Bool (and let104 let61 let9))
(define-fun let106 () Bool (=> let105 let2))
(define-fun let107 () Bool (not let106))
(define-fun let81!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let102!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let100!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let98!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let96!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let94!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let92!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let90!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let88!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let86!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let84!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let35!p () (Poly Int) (PConst 2))
(define-fun let80!p () (Poly Int) (PMul let79!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 4))
(define-fun let78!p () (Poly Int) (PMul let77!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 8))
(define-fun let76!p () (Poly Int) (PMul let75!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 16))
(define-fun let74!p () (Poly Int) (PMul let73!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 32))
(define-fun let72!p () (Poly Int) (PMul let71!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 64))
(define-fun let70!p () (Poly Int) (PMul let69!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 128))
(define-fun let68!p () (Poly Int) (PMul let67!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 256))
(define-fun let66!p () (Poly Int) (PMul let65!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 512))
(define-fun let64!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let81!p let80!p) let78!p) let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let62!p () (Poly Int) (PNeg let4!p))
(define-fun let63!p () (Poly Int) (PAdd (PAdd let7!p let62!p) let10!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf10_cmp_bit0))
(define-fun let59!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf11_cmp_bit1))
(define-fun let57!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf12_cmp_bit2))
(define-fun let55!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf13_cmp_bit3))
(define-fun let53!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf14_cmp_bit4))
(define-fun let51!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf15_cmp_bit5))
(define-fun let49!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf16_cmp_bit6))
(define-fun let47!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf17_cmp_bit7))
(define-fun let45!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf18_cmp_bit8))
(define-fun let43!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf19_cmp_bit9))
(define-fun let41!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let38!p let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf19_cmp_bit9 0)) ; native 0
(assert (< fresh_pf19_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 2
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf18_cmp_bit8 0)) ; native 12
(assert (< fresh_pf18_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf17_cmp_bit7 0)) ; native 14
(assert (< fresh_pf17_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf16_cmp_bit6 0)) ; native 16
(assert (< fresh_pf16_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf15_cmp_bit5 0)) ; native 18
(assert (< fresh_pf15_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf14_cmp_bit4 0)) ; native 20
(assert (< fresh_pf14_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf13_cmp_bit3 0)) ; native 22
(assert (< fresh_pf13_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf12_cmp_bit2 0)) ; native 24
(assert (< fresh_pf12_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf11_cmp_bit1 0)) ; native 26
(assert (< fresh_pf11_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf10_cmp_bit0 0)) ; native 28
(assert (< fresh_pf10_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 30
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 32
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 34
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 36
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 38
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 40
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 42
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 44
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 46
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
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
(assert let60) ; native 59
(assert let58) ; native 60
(assert let56) ; native 61
(assert let54) ; native 62
(assert let52) ; native 63
(assert let50) ; native 64
(assert let48) ; native 65
(assert let46) ; native 66
(assert let44) ; native 67
(assert let42) ; native 68
(assert let40) ; native 69
(assert let8) ; native 70
(assert let5) ; native 71
(assert (not let2)) ; native 72
; algebraic part
(assert (eqmodP1 let102!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let100!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let98!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let96!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let94!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let92!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let90!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let88!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let86!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let84!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let82!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let59!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let57!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let55!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let53!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let51!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let49!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let47!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let45!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let43!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let41!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let39!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 72
(check-sat)
(exit)
