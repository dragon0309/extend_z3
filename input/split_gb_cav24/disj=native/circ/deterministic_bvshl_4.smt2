; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvshl_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 21/21/21/21 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun fresh_pf10_shift_bit3 () Int)
(declare-fun fresh_pf9_shift_bit2 () Int)
(declare-fun fresh_pf8_shift_bit1 () Int)
(declare-fun fresh_pf7_shift_bit0 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf13_shift_bit6 () Int)
(declare-fun fresh_pf12_shift_bit5 () Int)
(declare-fun fresh_pf11_shift_bit4 () Int)
(declare-fun fresh_pf6_shift_bit6 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int fresh_pf10_shift_bit3)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 4)
(define-fun let4 () Int fresh_pf9_shift_bit2)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 2)
(define-fun let7 () Int fresh_pf8_shift_bit1)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int fresh_pf7_shift_bit0)
(define-fun let10 () Int (+ let9 let8 let5 let2))
(define-fun let11 () Int fresh_pf3_shift_bit3)
(define-fun let12 () Int (* let11 let0))
(define-fun let13 () Int fresh_pf2_shift_bit2)
(define-fun let14 () Int (* let13 let3))
(define-fun let15 () Int fresh_pf1_shift_bit1)
(define-fun let16 () Int (* let15 let6))
(define-fun let17 () Int fresh_pf0_shift_bit0)
(define-fun let18 () Int (+ let17 let16 let14 let12))
(define-fun let19 () Bool (= (mod (- let18 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int b_def_2_bit3)
(define-fun let21 () Int b_def_1_bit3)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int b_def_2_bit2)
(define-fun let24 () Int b_def_1_bit2)
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int b_def_2_bit1)
(define-fun let27 () Int b_def_1_bit1)
(define-fun let28 () Bool (= (mod (- let27 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int b_def_2_bit0)
(define-fun let30 () Int b_def_1_bit0)
(define-fun let31 () Bool (= (mod (- let30 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Bool (and let31 let28 let25 let22))
(define-fun let33 () Int a_def_2_uint)
(define-fun let34 () Int a_def_1_uint)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let32))
(define-fun let37 () Int (- let33))
(define-fun let38 () Int (* let33 let6))
(define-fun let39 () Int (+ let38 let37))
(define-fun let40 () Int (* let29 let39))
(define-fun let41 () Int (+ let40 let33))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (* let41 let3))
(define-fun let44 () Int (+ let43 let42))
(define-fun let45 () Int (* let26 let44))
(define-fun let46 () Int (+ let45 let41))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int 1)
(define-fun let49 () Int (- let20))
(define-fun let50 () Int (+ let49 let48))
(define-fun let51 () Int (- let23))
(define-fun let52 () Int (+ let51 let48))
(define-fun let53 () Int (* let52 let50))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let54 let48))
(define-fun let56 () Int (* let55 let47))
(define-fun let57 () Int (+ let56 let46))
(define-fun let58 () Int 64)
(define-fun let59 () Int fresh_pf13_shift_bit6)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Int 32)
(define-fun let62 () Int fresh_pf12_shift_bit5)
(define-fun let63 () Int (* let62 let61))
(define-fun let64 () Int 16)
(define-fun let65 () Int fresh_pf11_shift_bit4)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Int (+ let9 let8 let5 let2 let66 let63 let60))
(define-fun let68 () Bool (= (mod (- let67 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let59 let59))
(define-fun let70 () Bool (= (mod (- let69 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let62 let62))
(define-fun let72 () Bool (= (mod (- let71 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let65 let65))
(define-fun let74 () Bool (= (mod (- let73 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let1 let1))
(define-fun let76 () Bool (= (mod (- let75 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let4 let4))
(define-fun let78 () Bool (= (mod (- let77 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let7 let7))
(define-fun let80 () Bool (= (mod (- let79 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let9 let9))
(define-fun let82 () Bool (= (mod (- let81 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Bool (and let82 let80 let78 let76 let74 let72 let70 let68))
(define-fun let84 () Int (- let34))
(define-fun let85 () Int (* let34 let6))
(define-fun let86 () Int (+ let85 let84))
(define-fun let87 () Int (* let30 let86))
(define-fun let88 () Int (+ let87 let34))
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (* let88 let3))
(define-fun let91 () Int (+ let90 let89))
(define-fun let92 () Int (* let27 let91))
(define-fun let93 () Int (+ let92 let88))
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (- let21))
(define-fun let96 () Int (+ let95 let48))
(define-fun let97 () Int (- let24))
(define-fun let98 () Int (+ let97 let48))
(define-fun let99 () Int (* let98 let96))
(define-fun let100 () Int (- let99))
(define-fun let101 () Int (+ let100 let48))
(define-fun let102 () Int (* let101 let94))
(define-fun let103 () Int (+ let102 let93))
(define-fun let104 () Int fresh_pf6_shift_bit6)
(define-fun let105 () Int (* let104 let58))
(define-fun let106 () Int fresh_pf5_shift_bit5)
(define-fun let107 () Int (* let106 let61))
(define-fun let108 () Int fresh_pf4_shift_bit4)
(define-fun let109 () Int (* let108 let64))
(define-fun let110 () Int (+ let17 let16 let14 let12 let109 let107 let105))
(define-fun let111 () Bool (= (mod (- let110 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let104 let104))
(define-fun let113 () Bool (= (mod (- let112 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let106 let106))
(define-fun let115 () Bool (= (mod (- let114 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let108 let108))
(define-fun let117 () Bool (= (mod (- let116 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let11 let11))
(define-fun let119 () Bool (= (mod (- let118 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let13 let13))
(define-fun let121 () Bool (= (mod (- let120 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let15 let15))
(define-fun let123 () Bool (= (mod (- let122 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let17 let17))
(define-fun let125 () Bool (= (mod (- let124 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Bool (and let125 let123 let121 let119 let117 let115 let113 let111))
(define-fun let127 () Bool (and let126 let83 let36))
(define-fun let128 () Bool (=> let127 let19))
(define-fun let129 () Bool (not let128))
(define-fun let17!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let124!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let122!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let120!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let118!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let116!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let114!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let112!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let6!p () (Poly Int) (PConst 2))
(define-fun let16!p () (Poly Int) (PMul let15!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4))
(define-fun let14!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let12!p () (Poly Int) (PMul let11!p let0!p))
(define-fun let64!p () (Poly Int) (PConst 16))
(define-fun let109!p () (Poly Int) (PMul let108!p let64!p))
(define-fun let61!p () (Poly Int) (PConst 32))
(define-fun let107!p () (Poly Int) (PMul let106!p let61!p))
(define-fun let58!p () (Poly Int) (PConst 64))
(define-fun let105!p () (Poly Int) (PMul let104!p let58!p))
(define-fun let110!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p) let109!p) let107!p) let105!p))
(define-fun let24!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let97!p () (Poly Int) (PNeg let24!p))
(define-fun let48!p () (Poly Int) (PConst 1))
(define-fun let98!p () (Poly Int) (PAdd let97!p let48!p))
(define-fun let21!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let95!p () (Poly Int) (PNeg let21!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let48!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let96!p))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let48!p))
(define-fun let27!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let30!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let34!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let85!p () (Poly Int) (PMul let34!p let6!p))
(define-fun let84!p () (Poly Int) (PNeg let34!p))
(define-fun let86!p () (Poly Int) (PAdd let85!p let84!p))
(define-fun let87!p () (Poly Int) (PMul let30!p let86!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let34!p))
(define-fun let90!p () (Poly Int) (PMul let88!p let3!p))
(define-fun let89!p () (Poly Int) (PNeg let88!p))
(define-fun let91!p () (Poly Int) (PAdd let90!p let89!p))
(define-fun let92!p () (Poly Int) (PMul let27!p let91!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let88!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let94!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let93!p))
(define-fun let9!p () (Poly Int) (PConst fresh_pf7_shift_bit0))
(define-fun let81!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf8_shift_bit1))
(define-fun let79!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf9_shift_bit2))
(define-fun let77!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf10_shift_bit3))
(define-fun let75!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf11_shift_bit4))
(define-fun let73!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf12_shift_bit5))
(define-fun let71!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf13_shift_bit6))
(define-fun let69!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let61!p))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p) let66!p) let63!p) let60!p))
(define-fun let23!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let51!p () (Poly Int) (PNeg let23!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let48!p))
(define-fun let20!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let49!p () (Poly Int) (PNeg let20!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let48!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let50!p))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let48!p))
(define-fun let26!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let29!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let33!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let38!p () (Poly Int) (PMul let33!p let6!p))
(define-fun let37!p () (Poly Int) (PNeg let33!p))
(define-fun let39!p () (Poly Int) (PAdd let38!p let37!p))
(define-fun let40!p () (Poly Int) (PMul let29!p let39!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let33!p))
(define-fun let43!p () (Poly Int) (PMul let41!p let3!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let44!p () (Poly Int) (PAdd let43!p let42!p))
(define-fun let45!p () (Poly Int) (PMul let26!p let44!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let41!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let47!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let46!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf10_shift_bit3 0)) ; native 0
(assert (< fresh_pf10_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf9_shift_bit2 0)) ; native 2
(assert (< fresh_pf9_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf8_shift_bit1 0)) ; native 4
(assert (< fresh_pf8_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf7_shift_bit0 0)) ; native 6
(assert (< fresh_pf7_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf3_shift_bit3 0)) ; native 8
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_shift_bit2 0)) ; native 10
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_shift_bit1 0)) ; native 12
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_shift_bit0 0)) ; native 14
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit3 0)) ; native 16
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit3 0)) ; native 18
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit2 0)) ; native 20
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit2 0)) ; native 22
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit1 0)) ; native 24
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit1 0)) ; native 26
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit0 0)) ; native 28
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit0 0)) ; native 30
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_uint 0)) ; native 32
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_uint 0)) ; native 34
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf13_shift_bit6 0)) ; native 36
(assert (< fresh_pf13_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf12_shift_bit5 0)) ; native 38
(assert (< fresh_pf12_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf11_shift_bit4 0)) ; native 40
(assert (< fresh_pf11_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf6_shift_bit6 0)) ; native 42
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf5_shift_bit5 0)) ; native 44
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf4_shift_bit4 0)) ; native 46
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let125) ; native 48
(assert let123) ; native 49
(assert let121) ; native 50
(assert let119) ; native 51
(assert let117) ; native 52
(assert let115) ; native 53
(assert let113) ; native 54
(assert let111) ; native 55
(assert let82) ; native 56
(assert let80) ; native 57
(assert let78) ; native 58
(assert let76) ; native 59
(assert let74) ; native 60
(assert let72) ; native 61
(assert let70) ; native 62
(assert let68) ; native 63
(assert let35) ; native 64
(assert let31) ; native 65
(assert let28) ; native 66
(assert let25) ; native 67
(assert let22) ; native 68
(assert (not let19)) ; native 69
; algebraic part
(assert (eqmodP1 let124!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let122!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let120!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let118!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let116!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let114!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let112!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let110!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let81!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let79!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let77!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let75!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let73!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let71!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let69!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let67!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let30!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let27!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let24!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (not (eqmodP1 let18!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 69
(check-sat)
(exit)
