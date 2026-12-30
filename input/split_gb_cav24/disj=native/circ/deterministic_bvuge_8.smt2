; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_8.smt2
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
(declare-fun fresh_pf17_cmp_bit8 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf16_cmp_bit7 () Int)
(declare-fun fresh_pf15_cmp_bit6 () Int)
(declare-fun fresh_pf14_cmp_bit5 () Int)
(declare-fun fresh_pf13_cmp_bit4 () Int)
(declare-fun fresh_pf12_cmp_bit3 () Int)
(declare-fun fresh_pf11_cmp_bit2 () Int)
(declare-fun fresh_pf10_cmp_bit1 () Int)
(declare-fun fresh_pf9_cmp_bit0 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf17_cmp_bit8)
(define-fun let1 () Int fresh_pf8_cmp_bit8)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 256)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 128)
(define-fun let15 () Int fresh_pf16_cmp_bit7)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 64)
(define-fun let18 () Int fresh_pf15_cmp_bit6)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 32)
(define-fun let21 () Int fresh_pf14_cmp_bit5)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 16)
(define-fun let24 () Int fresh_pf13_cmp_bit4)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 8)
(define-fun let27 () Int fresh_pf12_cmp_bit3)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 4)
(define-fun let30 () Int fresh_pf11_cmp_bit2)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 2)
(define-fun let33 () Int fresh_pf10_cmp_bit1)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int fresh_pf9_cmp_bit0)
(define-fun let36 () Int (+ let35 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let37 () Bool (= (mod (- let36 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let0 let0))
(define-fun let39 () Bool (= (mod (- let38 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let15 let15))
(define-fun let41 () Bool (= (mod (- let40 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let18 let18))
(define-fun let43 () Bool (= (mod (- let42 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let21 let21))
(define-fun let45 () Bool (= (mod (- let44 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let24 let24))
(define-fun let47 () Bool (= (mod (- let46 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let27 let27))
(define-fun let49 () Bool (= (mod (- let48 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let30 let30))
(define-fun let51 () Bool (= (mod (- let50 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let33 let33))
(define-fun let53 () Bool (= (mod (- let52 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let35 let35))
(define-fun let55 () Bool (= (mod (- let54 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let53 let51 let49 let47 let45 let43 let41 let39 let37))
(define-fun let57 () Int (- let4))
(define-fun let58 () Int (+ let7 let57 let10))
(define-fun let59 () Int (* let1 let10))
(define-fun let60 () Int fresh_pf7_cmp_bit7)
(define-fun let61 () Int (* let60 let14))
(define-fun let62 () Int fresh_pf6_cmp_bit6)
(define-fun let63 () Int (* let62 let17))
(define-fun let64 () Int fresh_pf5_cmp_bit5)
(define-fun let65 () Int (* let64 let20))
(define-fun let66 () Int fresh_pf4_cmp_bit4)
(define-fun let67 () Int (* let66 let23))
(define-fun let68 () Int fresh_pf3_cmp_bit3)
(define-fun let69 () Int (* let68 let26))
(define-fun let70 () Int fresh_pf2_cmp_bit2)
(define-fun let71 () Int (* let70 let29))
(define-fun let72 () Int fresh_pf1_cmp_bit1)
(define-fun let73 () Int (* let72 let32))
(define-fun let74 () Int fresh_pf0_cmp_bit0)
(define-fun let75 () Int (+ let74 let73 let71 let69 let67 let65 let63 let61 let59))
(define-fun let76 () Bool (= (mod (- let75 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let1 let1))
(define-fun let78 () Bool (= (mod (- let77 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let60 let60))
(define-fun let80 () Bool (= (mod (- let79 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let62 let62))
(define-fun let82 () Bool (= (mod (- let81 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let64 let64))
(define-fun let84 () Bool (= (mod (- let83 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let66 let66))
(define-fun let86 () Bool (= (mod (- let85 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let68 let68))
(define-fun let88 () Bool (= (mod (- let87 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let70 let70))
(define-fun let90 () Bool (= (mod (- let89 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let72 let72))
(define-fun let92 () Bool (= (mod (- let91 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let74 let74))
(define-fun let94 () Bool (= (mod (- let93 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Bool (and let94 let92 let90 let88 let86 let84 let82 let80 let78 let76))
(define-fun let96 () Bool (and let95 let56 let9))
(define-fun let97 () Bool (=> let96 let2))
(define-fun let98 () Bool (not let97))
(define-fun let74!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let93!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let91!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let89!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let87!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let85!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let83!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let81!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let79!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let77!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let32!p () (Poly Int) (PConst 2))
(define-fun let73!p () (Poly Int) (PMul let72!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 4))
(define-fun let71!p () (Poly Int) (PMul let70!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 8))
(define-fun let69!p () (Poly Int) (PMul let68!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 16))
(define-fun let67!p () (Poly Int) (PMul let66!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 32))
(define-fun let65!p () (Poly Int) (PMul let64!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 64))
(define-fun let63!p () (Poly Int) (PMul let62!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 128))
(define-fun let61!p () (Poly Int) (PMul let60!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 256))
(define-fun let59!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let74!p let73!p) let71!p) let69!p) let67!p) let65!p) let63!p) let61!p) let59!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let57!p () (Poly Int) (PNeg let4!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let7!p let57!p) let10!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf9_cmp_bit0))
(define-fun let54!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf10_cmp_bit1))
(define-fun let52!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf11_cmp_bit2))
(define-fun let50!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf12_cmp_bit3))
(define-fun let48!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf13_cmp_bit4))
(define-fun let46!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf14_cmp_bit5))
(define-fun let44!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf15_cmp_bit6))
(define-fun let42!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf16_cmp_bit7))
(define-fun let40!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf17_cmp_bit8))
(define-fun let38!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let35!p let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf17_cmp_bit8 0)) ; native 0
(assert (< fresh_pf17_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 2
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf16_cmp_bit7 0)) ; native 12
(assert (< fresh_pf16_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_cmp_bit6 0)) ; native 14
(assert (< fresh_pf15_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf14_cmp_bit5 0)) ; native 16
(assert (< fresh_pf14_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf13_cmp_bit4 0)) ; native 18
(assert (< fresh_pf13_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_cmp_bit3 0)) ; native 20
(assert (< fresh_pf12_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf11_cmp_bit2 0)) ; native 22
(assert (< fresh_pf11_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf10_cmp_bit1 0)) ; native 24
(assert (< fresh_pf10_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf9_cmp_bit0 0)) ; native 26
(assert (< fresh_pf9_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 28
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 30
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 32
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 34
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 36
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 38
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 40
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 42
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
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
(assert let55) ; native 54
(assert let53) ; native 55
(assert let51) ; native 56
(assert let49) ; native 57
(assert let47) ; native 58
(assert let45) ; native 59
(assert let43) ; native 60
(assert let41) ; native 61
(assert let39) ; native 62
(assert let37) ; native 63
(assert let8) ; native 64
(assert let5) ; native 65
(assert (not let2)) ; native 66
; algebraic part
(assert (eqmodP1 let93!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let91!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let89!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let87!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let85!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let83!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let81!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let79!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let77!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let75!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let54!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let52!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let50!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let48!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let46!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let44!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let42!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let40!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let38!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let36!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 66
(check-sat)
(exit)
