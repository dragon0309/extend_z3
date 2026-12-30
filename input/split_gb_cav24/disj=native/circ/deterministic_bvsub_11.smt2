; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/1/1/1 other 56/0/56/0; selectors 0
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
(declare-fun fresh_pf22_sub_bit10 () Int)
(declare-fun fresh_pf21_sub_bit9 () Int)
(declare-fun fresh_pf20_sub_bit8 () Int)
(declare-fun fresh_pf19_sub_bit7 () Int)
(declare-fun fresh_pf18_sub_bit6 () Int)
(declare-fun fresh_pf17_sub_bit5 () Int)
(declare-fun fresh_pf16_sub_bit4 () Int)
(declare-fun fresh_pf15_sub_bit3 () Int)
(declare-fun fresh_pf14_sub_bit2 () Int)
(declare-fun fresh_pf13_sub_bit1 () Int)
(declare-fun fresh_pf12_sub_bit0 () Int)
(declare-fun fresh_pf10_sub_bit10 () Int)
(declare-fun fresh_pf9_sub_bit9 () Int)
(declare-fun fresh_pf8_sub_bit8 () Int)
(declare-fun fresh_pf7_sub_bit7 () Int)
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf23_sub_bit11 () Int)
(declare-fun fresh_pf11_sub_bit11 () Int)
(define-fun let0 () Int 1024)
(define-fun let1 () Int fresh_pf22_sub_bit10)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 512)
(define-fun let4 () Int fresh_pf21_sub_bit9)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 256)
(define-fun let7 () Int fresh_pf20_sub_bit8)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 128)
(define-fun let10 () Int fresh_pf19_sub_bit7)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 64)
(define-fun let13 () Int fresh_pf18_sub_bit6)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 32)
(define-fun let16 () Int fresh_pf17_sub_bit5)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 16)
(define-fun let19 () Int fresh_pf16_sub_bit4)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 8)
(define-fun let22 () Int fresh_pf15_sub_bit3)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 4)
(define-fun let25 () Int fresh_pf14_sub_bit2)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 2)
(define-fun let28 () Int fresh_pf13_sub_bit1)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int fresh_pf12_sub_bit0)
(define-fun let31 () Int (+ let30 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let32 () Int fresh_pf10_sub_bit10)
(define-fun let33 () Int (* let32 let0))
(define-fun let34 () Int fresh_pf9_sub_bit9)
(define-fun let35 () Int (* let34 let3))
(define-fun let36 () Int fresh_pf8_sub_bit8)
(define-fun let37 () Int (* let36 let6))
(define-fun let38 () Int fresh_pf7_sub_bit7)
(define-fun let39 () Int (* let38 let9))
(define-fun let40 () Int fresh_pf6_sub_bit6)
(define-fun let41 () Int (* let40 let12))
(define-fun let42 () Int fresh_pf5_sub_bit5)
(define-fun let43 () Int (* let42 let15))
(define-fun let44 () Int fresh_pf4_sub_bit4)
(define-fun let45 () Int (* let44 let18))
(define-fun let46 () Int fresh_pf3_sub_bit3)
(define-fun let47 () Int (* let46 let21))
(define-fun let48 () Int fresh_pf2_sub_bit2)
(define-fun let49 () Int (* let48 let24))
(define-fun let50 () Int fresh_pf1_sub_bit1)
(define-fun let51 () Int (* let50 let27))
(define-fun let52 () Int fresh_pf0_sub_bit0)
(define-fun let53 () Int (+ let52 let51 let49 let47 let45 let43 let41 let39 let37 let35 let33))
(define-fun let54 () Bool (= (mod (- let53 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int b_def_2_uint)
(define-fun let56 () Int b_def_1_uint)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_uint)
(define-fun let59 () Int a_def_1_uint)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let57))
(define-fun let62 () Int 2048)
(define-fun let63 () Int (- let55))
(define-fun let64 () Int (+ let58 let63 let62))
(define-fun let65 () Int fresh_pf23_sub_bit11)
(define-fun let66 () Int (* let65 let62))
(define-fun let67 () Int (+ let30 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let66))
(define-fun let68 () Bool (= (mod (- let67 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let65 let65))
(define-fun let70 () Bool (= (mod (- let69 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let1 let1))
(define-fun let72 () Bool (= (mod (- let71 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let4 let4))
(define-fun let74 () Bool (= (mod (- let73 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let7 let7))
(define-fun let76 () Bool (= (mod (- let75 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let10 let10))
(define-fun let78 () Bool (= (mod (- let77 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let13 let13))
(define-fun let80 () Bool (= (mod (- let79 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let16 let16))
(define-fun let82 () Bool (= (mod (- let81 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let19 let19))
(define-fun let84 () Bool (= (mod (- let83 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let22 let22))
(define-fun let86 () Bool (= (mod (- let85 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let25 let25))
(define-fun let88 () Bool (= (mod (- let87 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let28 let28))
(define-fun let90 () Bool (= (mod (- let89 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let30 let30))
(define-fun let92 () Bool (= (mod (- let91 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (and let92 let90 let88 let86 let84 let82 let80 let78 let76 let74 let72 let70 let68))
(define-fun let94 () Int (- let56))
(define-fun let95 () Int (+ let59 let94 let62))
(define-fun let96 () Int fresh_pf11_sub_bit11)
(define-fun let97 () Int (* let96 let62))
(define-fun let98 () Int (+ let52 let51 let49 let47 let45 let43 let41 let39 let37 let35 let33 let97))
(define-fun let99 () Bool (= (mod (- let98 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let96 let96))
(define-fun let101 () Bool (= (mod (- let100 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let32 let32))
(define-fun let103 () Bool (= (mod (- let102 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let34 let34))
(define-fun let105 () Bool (= (mod (- let104 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let36 let36))
(define-fun let107 () Bool (= (mod (- let106 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let38 let38))
(define-fun let109 () Bool (= (mod (- let108 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let40 let40))
(define-fun let111 () Bool (= (mod (- let110 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let42 let42))
(define-fun let113 () Bool (= (mod (- let112 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let44 let44))
(define-fun let115 () Bool (= (mod (- let114 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let46 let46))
(define-fun let117 () Bool (= (mod (- let116 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let48 let48))
(define-fun let119 () Bool (= (mod (- let118 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let50 let50))
(define-fun let121 () Bool (= (mod (- let120 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let52 let52))
(define-fun let123 () Bool (= (mod (- let122 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Bool (and let123 let121 let119 let117 let115 let113 let111 let109 let107 let105 let103 let101 let99))
(define-fun let125 () Bool (and let124 let93 let61))
(define-fun let126 () Bool (=> let125 let54))
(define-fun let127 () Bool (not let126))
(define-fun let52!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let122!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let120!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let118!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let116!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let44!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let114!p () (Poly Int) (PMul let44!p let44!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let112!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let110!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let108!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let106!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let104!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let102!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let100!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let27!p () (Poly Int) (PConst 2))
(define-fun let51!p () (Poly Int) (PMul let50!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 4))
(define-fun let49!p () (Poly Int) (PMul let48!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 8))
(define-fun let47!p () (Poly Int) (PMul let46!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 16))
(define-fun let45!p () (Poly Int) (PMul let44!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 32))
(define-fun let43!p () (Poly Int) (PMul let42!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 64))
(define-fun let41!p () (Poly Int) (PMul let40!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 128))
(define-fun let39!p () (Poly Int) (PMul let38!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 256))
(define-fun let37!p () (Poly Int) (PMul let36!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 512))
(define-fun let35!p () (Poly Int) (PMul let34!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 1024))
(define-fun let33!p () (Poly Int) (PMul let32!p let0!p))
(define-fun let62!p () (Poly Int) (PConst 2048))
(define-fun let97!p () (Poly Int) (PMul let96!p let62!p))
(define-fun let98!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let51!p) let49!p) let47!p) let45!p) let43!p) let41!p) let39!p) let37!p) let35!p) let33!p) let97!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let56!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let94!p () (Poly Int) (PNeg let56!p))
(define-fun let95!p () (Poly Int) (PAdd (PAdd let59!p let94!p) let62!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf12_sub_bit0))
(define-fun let91!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf13_sub_bit1))
(define-fun let89!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf14_sub_bit2))
(define-fun let87!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf15_sub_bit3))
(define-fun let85!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf16_sub_bit4))
(define-fun let83!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf17_sub_bit5))
(define-fun let81!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf18_sub_bit6))
(define-fun let79!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf19_sub_bit7))
(define-fun let77!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf20_sub_bit8))
(define-fun let75!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf21_sub_bit9))
(define-fun let73!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf22_sub_bit10))
(define-fun let71!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf23_sub_bit11))
(define-fun let69!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let24!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let62!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let66!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let55!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let63!p () (Poly Int) (PNeg let55!p))
(define-fun let64!p () (Poly Int) (PAdd (PAdd let58!p let63!p) let62!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let51!p) let49!p) let47!p) let45!p) let43!p) let41!p) let39!p) let37!p) let35!p) let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf22_sub_bit10 0)) ; native 0
(assert (< fresh_pf22_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf21_sub_bit9 0)) ; native 2
(assert (< fresh_pf21_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf20_sub_bit8 0)) ; native 4
(assert (< fresh_pf20_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf19_sub_bit7 0)) ; native 6
(assert (< fresh_pf19_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf18_sub_bit6 0)) ; native 8
(assert (< fresh_pf18_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf17_sub_bit5 0)) ; native 10
(assert (< fresh_pf17_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf16_sub_bit4 0)) ; native 12
(assert (< fresh_pf16_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_sub_bit3 0)) ; native 14
(assert (< fresh_pf15_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf14_sub_bit2 0)) ; native 16
(assert (< fresh_pf14_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf13_sub_bit1 0)) ; native 18
(assert (< fresh_pf13_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_sub_bit0 0)) ; native 20
(assert (< fresh_pf12_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf10_sub_bit10 0)) ; native 22
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_sub_bit9 0)) ; native 24
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf8_sub_bit8 0)) ; native 26
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf7_sub_bit7 0)) ; native 28
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_sub_bit6 0)) ; native 30
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_sub_bit5 0)) ; native 32
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_sub_bit4 0)) ; native 34
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_sub_bit3 0)) ; native 36
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_sub_bit2 0)) ; native 38
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf1_sub_bit1 0)) ; native 40
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_sub_bit0 0)) ; native 42
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_uint 0)) ; native 44
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_uint 0)) ; native 46
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_uint 0)) ; native 48
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_uint 0)) ; native 50
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf23_sub_bit11 0)) ; native 52
(assert (< fresh_pf23_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf11_sub_bit11 0)) ; native 54
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let123) ; native 56
(assert let121) ; native 57
(assert let119) ; native 58
(assert let117) ; native 59
(assert let115) ; native 60
(assert let113) ; native 61
(assert let111) ; native 62
(assert let109) ; native 63
(assert let107) ; native 64
(assert let105) ; native 65
(assert let103) ; native 66
(assert let101) ; native 67
(assert let99) ; native 68
(assert let92) ; native 69
(assert let90) ; native 70
(assert let88) ; native 71
(assert let86) ; native 72
(assert let84) ; native 73
(assert let82) ; native 74
(assert let80) ; native 75
(assert let78) ; native 76
(assert let76) ; native 77
(assert let74) ; native 78
(assert let72) ; native 79
(assert let70) ; native 80
(assert let68) ; native 81
(assert let60) ; native 82
(assert let57) ; native 83
(assert (not let54)) ; native 84
; algebraic part
(assert (eqmodP1 let122!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let120!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let118!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let116!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let114!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let112!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let110!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let108!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let106!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let104!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let102!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let100!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let98!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let91!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let89!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let87!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let85!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let83!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let81!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let79!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let77!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let75!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let73!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let71!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let69!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let67!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (not (eqmodP1 let53!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 84
(check-sat)
(exit)
