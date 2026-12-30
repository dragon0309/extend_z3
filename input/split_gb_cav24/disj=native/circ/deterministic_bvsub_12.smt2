; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/1/1/1 other 60/0/60/0; selectors 0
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
(declare-fun fresh_pf24_sub_bit11 () Int)
(declare-fun fresh_pf23_sub_bit10 () Int)
(declare-fun fresh_pf22_sub_bit9 () Int)
(declare-fun fresh_pf21_sub_bit8 () Int)
(declare-fun fresh_pf20_sub_bit7 () Int)
(declare-fun fresh_pf19_sub_bit6 () Int)
(declare-fun fresh_pf18_sub_bit5 () Int)
(declare-fun fresh_pf17_sub_bit4 () Int)
(declare-fun fresh_pf16_sub_bit3 () Int)
(declare-fun fresh_pf15_sub_bit2 () Int)
(declare-fun fresh_pf14_sub_bit1 () Int)
(declare-fun fresh_pf13_sub_bit0 () Int)
(declare-fun fresh_pf11_sub_bit11 () Int)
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
(declare-fun fresh_pf25_sub_bit12 () Int)
(declare-fun fresh_pf12_sub_bit12 () Int)
(define-fun let0 () Int 2048)
(define-fun let1 () Int fresh_pf24_sub_bit11)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 1024)
(define-fun let4 () Int fresh_pf23_sub_bit10)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 512)
(define-fun let7 () Int fresh_pf22_sub_bit9)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 256)
(define-fun let10 () Int fresh_pf21_sub_bit8)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 128)
(define-fun let13 () Int fresh_pf20_sub_bit7)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 64)
(define-fun let16 () Int fresh_pf19_sub_bit6)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 32)
(define-fun let19 () Int fresh_pf18_sub_bit5)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 16)
(define-fun let22 () Int fresh_pf17_sub_bit4)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 8)
(define-fun let25 () Int fresh_pf16_sub_bit3)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 4)
(define-fun let28 () Int fresh_pf15_sub_bit2)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 2)
(define-fun let31 () Int fresh_pf14_sub_bit1)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int fresh_pf13_sub_bit0)
(define-fun let34 () Int (+ let33 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let35 () Int fresh_pf11_sub_bit11)
(define-fun let36 () Int (* let35 let0))
(define-fun let37 () Int fresh_pf10_sub_bit10)
(define-fun let38 () Int (* let37 let3))
(define-fun let39 () Int fresh_pf9_sub_bit9)
(define-fun let40 () Int (* let39 let6))
(define-fun let41 () Int fresh_pf8_sub_bit8)
(define-fun let42 () Int (* let41 let9))
(define-fun let43 () Int fresh_pf7_sub_bit7)
(define-fun let44 () Int (* let43 let12))
(define-fun let45 () Int fresh_pf6_sub_bit6)
(define-fun let46 () Int (* let45 let15))
(define-fun let47 () Int fresh_pf5_sub_bit5)
(define-fun let48 () Int (* let47 let18))
(define-fun let49 () Int fresh_pf4_sub_bit4)
(define-fun let50 () Int (* let49 let21))
(define-fun let51 () Int fresh_pf3_sub_bit3)
(define-fun let52 () Int (* let51 let24))
(define-fun let53 () Int fresh_pf2_sub_bit2)
(define-fun let54 () Int (* let53 let27))
(define-fun let55 () Int fresh_pf1_sub_bit1)
(define-fun let56 () Int (* let55 let30))
(define-fun let57 () Int fresh_pf0_sub_bit0)
(define-fun let58 () Int (+ let57 let56 let54 let52 let50 let48 let46 let44 let42 let40 let38 let36))
(define-fun let59 () Bool (= (mod (- let58 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int b_def_2_uint)
(define-fun let61 () Int b_def_1_uint)
(define-fun let62 () Bool (= (mod (- let61 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int a_def_2_uint)
(define-fun let64 () Int a_def_1_uint)
(define-fun let65 () Bool (= (mod (- let64 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (and let65 let62))
(define-fun let67 () Int 4096)
(define-fun let68 () Int (- let60))
(define-fun let69 () Int (+ let63 let68 let67))
(define-fun let70 () Int fresh_pf25_sub_bit12)
(define-fun let71 () Int (* let70 let67))
(define-fun let72 () Int (+ let33 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let71))
(define-fun let73 () Bool (= (mod (- let72 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let70 let70))
(define-fun let75 () Bool (= (mod (- let74 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let1 let1))
(define-fun let77 () Bool (= (mod (- let76 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let4 let4))
(define-fun let79 () Bool (= (mod (- let78 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let7 let7))
(define-fun let81 () Bool (= (mod (- let80 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let10 let10))
(define-fun let83 () Bool (= (mod (- let82 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let13 let13))
(define-fun let85 () Bool (= (mod (- let84 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let16 let16))
(define-fun let87 () Bool (= (mod (- let86 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let19 let19))
(define-fun let89 () Bool (= (mod (- let88 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let22 let22))
(define-fun let91 () Bool (= (mod (- let90 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let25 let25))
(define-fun let93 () Bool (= (mod (- let92 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let28 let28))
(define-fun let95 () Bool (= (mod (- let94 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let31 let31))
(define-fun let97 () Bool (= (mod (- let96 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let33 let33))
(define-fun let99 () Bool (= (mod (- let98 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Bool (and let99 let97 let95 let93 let91 let89 let87 let85 let83 let81 let79 let77 let75 let73))
(define-fun let101 () Int (- let61))
(define-fun let102 () Int (+ let64 let101 let67))
(define-fun let103 () Int fresh_pf12_sub_bit12)
(define-fun let104 () Int (* let103 let67))
(define-fun let105 () Int (+ let57 let56 let54 let52 let50 let48 let46 let44 let42 let40 let38 let36 let104))
(define-fun let106 () Bool (= (mod (- let105 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let103 let103))
(define-fun let108 () Bool (= (mod (- let107 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let35 let35))
(define-fun let110 () Bool (= (mod (- let109 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let37 let37))
(define-fun let112 () Bool (= (mod (- let111 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let39 let39))
(define-fun let114 () Bool (= (mod (- let113 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let41 let41))
(define-fun let116 () Bool (= (mod (- let115 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let43 let43))
(define-fun let118 () Bool (= (mod (- let117 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let45 let45))
(define-fun let120 () Bool (= (mod (- let119 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let47 let47))
(define-fun let122 () Bool (= (mod (- let121 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let49 let49))
(define-fun let124 () Bool (= (mod (- let123 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let51 let51))
(define-fun let126 () Bool (= (mod (- let125 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let53 let53))
(define-fun let128 () Bool (= (mod (- let127 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let55 let55))
(define-fun let130 () Bool (= (mod (- let129 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let57 let57))
(define-fun let132 () Bool (= (mod (- let131 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Bool (and let132 let130 let128 let126 let124 let122 let120 let118 let116 let114 let112 let110 let108 let106))
(define-fun let134 () Bool (and let133 let100 let66))
(define-fun let135 () Bool (=> let134 let59))
(define-fun let136 () Bool (not let135))
(define-fun let57!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let131!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let129!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let127!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let125!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let123!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let121!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let119!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let117!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let115!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let113!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let111!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let109!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let103!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let107!p () (Poly Int) (PMul let103!p let103!p))
(define-fun let30!p () (Poly Int) (PConst 2))
(define-fun let56!p () (Poly Int) (PMul let55!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 4))
(define-fun let54!p () (Poly Int) (PMul let53!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 8))
(define-fun let52!p () (Poly Int) (PMul let51!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 16))
(define-fun let50!p () (Poly Int) (PMul let49!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 32))
(define-fun let48!p () (Poly Int) (PMul let47!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 64))
(define-fun let46!p () (Poly Int) (PMul let45!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 128))
(define-fun let44!p () (Poly Int) (PMul let43!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 256))
(define-fun let42!p () (Poly Int) (PMul let41!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 512))
(define-fun let40!p () (Poly Int) (PMul let39!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 1024))
(define-fun let38!p () (Poly Int) (PMul let37!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 2048))
(define-fun let36!p () (Poly Int) (PMul let35!p let0!p))
(define-fun let67!p () (Poly Int) (PConst 4096))
(define-fun let104!p () (Poly Int) (PMul let103!p let67!p))
(define-fun let105!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let57!p let56!p) let54!p) let52!p) let50!p) let48!p) let46!p) let44!p) let42!p) let40!p) let38!p) let36!p) let104!p))
(define-fun let64!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let61!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let101!p () (Poly Int) (PNeg let61!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd let64!p let101!p) let67!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf13_sub_bit0))
(define-fun let98!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf14_sub_bit1))
(define-fun let96!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf15_sub_bit2))
(define-fun let94!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf16_sub_bit3))
(define-fun let92!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf17_sub_bit4))
(define-fun let90!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf18_sub_bit5))
(define-fun let88!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf19_sub_bit6))
(define-fun let86!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf20_sub_bit7))
(define-fun let84!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf21_sub_bit8))
(define-fun let82!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf22_sub_bit9))
(define-fun let80!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf23_sub_bit10))
(define-fun let78!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf24_sub_bit11))
(define-fun let76!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf25_sub_bit12))
(define-fun let74!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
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
(define-fun let71!p () (Poly Int) (PMul let70!p let67!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let33!p let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let71!p))
(define-fun let63!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let60!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let68!p () (Poly Int) (PNeg let60!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd let63!p let68!p) let67!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let57!p let56!p) let54!p) let52!p) let50!p) let48!p) let46!p) let44!p) let42!p) let40!p) let38!p) let36!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let33!p let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf24_sub_bit11 0)) ; native 0
(assert (< fresh_pf24_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf23_sub_bit10 0)) ; native 2
(assert (< fresh_pf23_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf22_sub_bit9 0)) ; native 4
(assert (< fresh_pf22_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf21_sub_bit8 0)) ; native 6
(assert (< fresh_pf21_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf20_sub_bit7 0)) ; native 8
(assert (< fresh_pf20_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf19_sub_bit6 0)) ; native 10
(assert (< fresh_pf19_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf18_sub_bit5 0)) ; native 12
(assert (< fresh_pf18_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf17_sub_bit4 0)) ; native 14
(assert (< fresh_pf17_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf16_sub_bit3 0)) ; native 16
(assert (< fresh_pf16_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf15_sub_bit2 0)) ; native 18
(assert (< fresh_pf15_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf14_sub_bit1 0)) ; native 20
(assert (< fresh_pf14_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf13_sub_bit0 0)) ; native 22
(assert (< fresh_pf13_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf11_sub_bit11 0)) ; native 24
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf10_sub_bit10 0)) ; native 26
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf9_sub_bit9 0)) ; native 28
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf8_sub_bit8 0)) ; native 30
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf7_sub_bit7 0)) ; native 32
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf6_sub_bit6 0)) ; native 34
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf5_sub_bit5 0)) ; native 36
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf4_sub_bit4 0)) ; native 38
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf3_sub_bit3 0)) ; native 40
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf2_sub_bit2 0)) ; native 42
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf1_sub_bit1 0)) ; native 44
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf0_sub_bit0 0)) ; native 46
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_uint 0)) ; native 48
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_uint 0)) ; native 50
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_uint 0)) ; native 52
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_uint 0)) ; native 54
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf25_sub_bit12 0)) ; native 56
(assert (< fresh_pf25_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf12_sub_bit12 0)) ; native 58
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert let132) ; native 60
(assert let130) ; native 61
(assert let128) ; native 62
(assert let126) ; native 63
(assert let124) ; native 64
(assert let122) ; native 65
(assert let120) ; native 66
(assert let118) ; native 67
(assert let116) ; native 68
(assert let114) ; native 69
(assert let112) ; native 70
(assert let110) ; native 71
(assert let108) ; native 72
(assert let106) ; native 73
(assert let99) ; native 74
(assert let97) ; native 75
(assert let95) ; native 76
(assert let93) ; native 77
(assert let91) ; native 78
(assert let89) ; native 79
(assert let87) ; native 80
(assert let85) ; native 81
(assert let83) ; native 82
(assert let81) ; native 83
(assert let79) ; native 84
(assert let77) ; native 85
(assert let75) ; native 86
(assert let73) ; native 87
(assert let65) ; native 88
(assert let62) ; native 89
(assert (not let59)) ; native 90
; algebraic part
(assert (eqmodP1 let131!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let129!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let127!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let125!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let123!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let121!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let119!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let117!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let115!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let113!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let111!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let109!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let107!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let105!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let98!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let96!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let94!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let92!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let90!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let88!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let86!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let84!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let82!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let80!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let78!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let76!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let74!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let72!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let64!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let61!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (not (eqmodP1 let58!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 90
(check-sat)
(exit)
