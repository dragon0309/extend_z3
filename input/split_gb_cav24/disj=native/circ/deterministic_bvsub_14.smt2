; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 34/34/34/34 disj 0/0/0/0 neg 1/1/1/1 other 68/0/68/0; selectors 0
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
(declare-fun fresh_pf28_sub_bit13 () Int)
(declare-fun fresh_pf27_sub_bit12 () Int)
(declare-fun fresh_pf26_sub_bit11 () Int)
(declare-fun fresh_pf25_sub_bit10 () Int)
(declare-fun fresh_pf24_sub_bit9 () Int)
(declare-fun fresh_pf23_sub_bit8 () Int)
(declare-fun fresh_pf22_sub_bit7 () Int)
(declare-fun fresh_pf21_sub_bit6 () Int)
(declare-fun fresh_pf20_sub_bit5 () Int)
(declare-fun fresh_pf19_sub_bit4 () Int)
(declare-fun fresh_pf18_sub_bit3 () Int)
(declare-fun fresh_pf17_sub_bit2 () Int)
(declare-fun fresh_pf16_sub_bit1 () Int)
(declare-fun fresh_pf15_sub_bit0 () Int)
(declare-fun fresh_pf13_sub_bit13 () Int)
(declare-fun fresh_pf12_sub_bit12 () Int)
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
(declare-fun fresh_pf29_sub_bit14 () Int)
(declare-fun fresh_pf14_sub_bit14 () Int)
(define-fun let0 () Int 8192)
(define-fun let1 () Int fresh_pf28_sub_bit13)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 4096)
(define-fun let4 () Int fresh_pf27_sub_bit12)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 2048)
(define-fun let7 () Int fresh_pf26_sub_bit11)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 1024)
(define-fun let10 () Int fresh_pf25_sub_bit10)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 512)
(define-fun let13 () Int fresh_pf24_sub_bit9)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 256)
(define-fun let16 () Int fresh_pf23_sub_bit8)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 128)
(define-fun let19 () Int fresh_pf22_sub_bit7)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 64)
(define-fun let22 () Int fresh_pf21_sub_bit6)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 32)
(define-fun let25 () Int fresh_pf20_sub_bit5)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 16)
(define-fun let28 () Int fresh_pf19_sub_bit4)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 8)
(define-fun let31 () Int fresh_pf18_sub_bit3)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int 4)
(define-fun let34 () Int fresh_pf17_sub_bit2)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Int 2)
(define-fun let37 () Int fresh_pf16_sub_bit1)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int fresh_pf15_sub_bit0)
(define-fun let40 () Int (+ let39 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let41 () Int fresh_pf13_sub_bit13)
(define-fun let42 () Int (* let41 let0))
(define-fun let43 () Int fresh_pf12_sub_bit12)
(define-fun let44 () Int (* let43 let3))
(define-fun let45 () Int fresh_pf11_sub_bit11)
(define-fun let46 () Int (* let45 let6))
(define-fun let47 () Int fresh_pf10_sub_bit10)
(define-fun let48 () Int (* let47 let9))
(define-fun let49 () Int fresh_pf9_sub_bit9)
(define-fun let50 () Int (* let49 let12))
(define-fun let51 () Int fresh_pf8_sub_bit8)
(define-fun let52 () Int (* let51 let15))
(define-fun let53 () Int fresh_pf7_sub_bit7)
(define-fun let54 () Int (* let53 let18))
(define-fun let55 () Int fresh_pf6_sub_bit6)
(define-fun let56 () Int (* let55 let21))
(define-fun let57 () Int fresh_pf5_sub_bit5)
(define-fun let58 () Int (* let57 let24))
(define-fun let59 () Int fresh_pf4_sub_bit4)
(define-fun let60 () Int (* let59 let27))
(define-fun let61 () Int fresh_pf3_sub_bit3)
(define-fun let62 () Int (* let61 let30))
(define-fun let63 () Int fresh_pf2_sub_bit2)
(define-fun let64 () Int (* let63 let33))
(define-fun let65 () Int fresh_pf1_sub_bit1)
(define-fun let66 () Int (* let65 let36))
(define-fun let67 () Int fresh_pf0_sub_bit0)
(define-fun let68 () Int (+ let67 let66 let64 let62 let60 let58 let56 let54 let52 let50 let48 let46 let44 let42))
(define-fun let69 () Bool (= (mod (- let68 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int b_def_2_uint)
(define-fun let71 () Int b_def_1_uint)
(define-fun let72 () Bool (= (mod (- let71 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int a_def_2_uint)
(define-fun let74 () Int a_def_1_uint)
(define-fun let75 () Bool (= (mod (- let74 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let72))
(define-fun let77 () Int 16384)
(define-fun let78 () Int (- let70))
(define-fun let79 () Int (+ let73 let78 let77))
(define-fun let80 () Int fresh_pf29_sub_bit14)
(define-fun let81 () Int (* let80 let77))
(define-fun let82 () Int (+ let39 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let81))
(define-fun let83 () Bool (= (mod (- let82 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let80 let80))
(define-fun let85 () Bool (= (mod (- let84 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let1 let1))
(define-fun let87 () Bool (= (mod (- let86 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let4 let4))
(define-fun let89 () Bool (= (mod (- let88 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let7 let7))
(define-fun let91 () Bool (= (mod (- let90 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let10 let10))
(define-fun let93 () Bool (= (mod (- let92 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let13 let13))
(define-fun let95 () Bool (= (mod (- let94 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let16 let16))
(define-fun let97 () Bool (= (mod (- let96 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let19 let19))
(define-fun let99 () Bool (= (mod (- let98 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let22 let22))
(define-fun let101 () Bool (= (mod (- let100 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let25 let25))
(define-fun let103 () Bool (= (mod (- let102 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let28 let28))
(define-fun let105 () Bool (= (mod (- let104 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let31 let31))
(define-fun let107 () Bool (= (mod (- let106 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let34 let34))
(define-fun let109 () Bool (= (mod (- let108 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let37 let37))
(define-fun let111 () Bool (= (mod (- let110 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let39 let39))
(define-fun let113 () Bool (= (mod (- let112 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let111 let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83))
(define-fun let115 () Int (- let71))
(define-fun let116 () Int (+ let74 let115 let77))
(define-fun let117 () Int fresh_pf14_sub_bit14)
(define-fun let118 () Int (* let117 let77))
(define-fun let119 () Int (+ let67 let66 let64 let62 let60 let58 let56 let54 let52 let50 let48 let46 let44 let42 let118))
(define-fun let120 () Bool (= (mod (- let119 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let117 let117))
(define-fun let122 () Bool (= (mod (- let121 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let41 let41))
(define-fun let124 () Bool (= (mod (- let123 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let43 let43))
(define-fun let126 () Bool (= (mod (- let125 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let45 let45))
(define-fun let128 () Bool (= (mod (- let127 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let47 let47))
(define-fun let130 () Bool (= (mod (- let129 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let49 let49))
(define-fun let132 () Bool (= (mod (- let131 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let51 let51))
(define-fun let134 () Bool (= (mod (- let133 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let53 let53))
(define-fun let136 () Bool (= (mod (- let135 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let55 let55))
(define-fun let138 () Bool (= (mod (- let137 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let57 let57))
(define-fun let140 () Bool (= (mod (- let139 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let59 let59))
(define-fun let142 () Bool (= (mod (- let141 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let61 let61))
(define-fun let144 () Bool (= (mod (- let143 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let63 let63))
(define-fun let146 () Bool (= (mod (- let145 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let65 let65))
(define-fun let148 () Bool (= (mod (- let147 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let67 let67))
(define-fun let150 () Bool (= (mod (- let149 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (and let150 let148 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let124 let122 let120))
(define-fun let152 () Bool (and let151 let114 let76))
(define-fun let153 () Bool (=> let152 let69))
(define-fun let154 () Bool (not let153))
(define-fun let67!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let149!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let147!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let145!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let143!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let141!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let139!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let137!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let135!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let133!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let131!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let129!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let127!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let125!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let123!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let121!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let36!p () (Poly Int) (PConst 2))
(define-fun let66!p () (Poly Int) (PMul let65!p let36!p))
(define-fun let33!p () (Poly Int) (PConst 4))
(define-fun let64!p () (Poly Int) (PMul let63!p let33!p))
(define-fun let30!p () (Poly Int) (PConst 8))
(define-fun let62!p () (Poly Int) (PMul let61!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 16))
(define-fun let60!p () (Poly Int) (PMul let59!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 32))
(define-fun let58!p () (Poly Int) (PMul let57!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 64))
(define-fun let56!p () (Poly Int) (PMul let55!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 128))
(define-fun let54!p () (Poly Int) (PMul let53!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 256))
(define-fun let52!p () (Poly Int) (PMul let51!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 512))
(define-fun let50!p () (Poly Int) (PMul let49!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 1024))
(define-fun let48!p () (Poly Int) (PMul let47!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 2048))
(define-fun let46!p () (Poly Int) (PMul let45!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4096))
(define-fun let44!p () (Poly Int) (PMul let43!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8192))
(define-fun let42!p () (Poly Int) (PMul let41!p let0!p))
(define-fun let77!p () (Poly Int) (PConst 16384))
(define-fun let118!p () (Poly Int) (PMul let117!p let77!p))
(define-fun let119!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let67!p let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p) let52!p) let50!p) let48!p) let46!p) let44!p) let42!p) let118!p))
(define-fun let74!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let71!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let115!p () (Poly Int) (PNeg let71!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd let74!p let115!p) let77!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf15_sub_bit0))
(define-fun let112!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf16_sub_bit1))
(define-fun let110!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf17_sub_bit2))
(define-fun let108!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf18_sub_bit3))
(define-fun let106!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf19_sub_bit4))
(define-fun let104!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf20_sub_bit5))
(define-fun let102!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf21_sub_bit6))
(define-fun let100!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf22_sub_bit7))
(define-fun let98!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf23_sub_bit8))
(define-fun let96!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf24_sub_bit9))
(define-fun let94!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf25_sub_bit10))
(define-fun let92!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf26_sub_bit11))
(define-fun let90!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf27_sub_bit12))
(define-fun let88!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf28_sub_bit13))
(define-fun let86!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let80!p () (Poly Int) (PConst fresh_pf29_sub_bit14))
(define-fun let84!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let36!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let33!p))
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
(define-fun let81!p () (Poly Int) (PMul let80!p let77!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let39!p let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let81!p))
(define-fun let73!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let70!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let78!p () (Poly Int) (PNeg let70!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let73!p let78!p) let77!p))
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let67!p let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p) let52!p) let50!p) let48!p) let46!p) let44!p) let42!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let39!p let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf28_sub_bit13 0)) ; native 0
(assert (< fresh_pf28_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf27_sub_bit12 0)) ; native 2
(assert (< fresh_pf27_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf26_sub_bit11 0)) ; native 4
(assert (< fresh_pf26_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf25_sub_bit10 0)) ; native 6
(assert (< fresh_pf25_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf24_sub_bit9 0)) ; native 8
(assert (< fresh_pf24_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf23_sub_bit8 0)) ; native 10
(assert (< fresh_pf23_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf22_sub_bit7 0)) ; native 12
(assert (< fresh_pf22_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf21_sub_bit6 0)) ; native 14
(assert (< fresh_pf21_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf20_sub_bit5 0)) ; native 16
(assert (< fresh_pf20_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf19_sub_bit4 0)) ; native 18
(assert (< fresh_pf19_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf18_sub_bit3 0)) ; native 20
(assert (< fresh_pf18_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf17_sub_bit2 0)) ; native 22
(assert (< fresh_pf17_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf16_sub_bit1 0)) ; native 24
(assert (< fresh_pf16_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf15_sub_bit0 0)) ; native 26
(assert (< fresh_pf15_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf13_sub_bit13 0)) ; native 28
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf12_sub_bit12 0)) ; native 30
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf11_sub_bit11 0)) ; native 32
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf10_sub_bit10 0)) ; native 34
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf9_sub_bit9 0)) ; native 36
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf8_sub_bit8 0)) ; native 38
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf7_sub_bit7 0)) ; native 40
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf6_sub_bit6 0)) ; native 42
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf5_sub_bit5 0)) ; native 44
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf4_sub_bit4 0)) ; native 46
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf3_sub_bit3 0)) ; native 48
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf2_sub_bit2 0)) ; native 50
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf1_sub_bit1 0)) ; native 52
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf0_sub_bit0 0)) ; native 54
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_uint 0)) ; native 56
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_uint 0)) ; native 58
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_uint 0)) ; native 60
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_uint 0)) ; native 62
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf29_sub_bit14 0)) ; native 64
(assert (< fresh_pf29_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf14_sub_bit14 0)) ; native 66
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert let150) ; native 68
(assert let148) ; native 69
(assert let146) ; native 70
(assert let144) ; native 71
(assert let142) ; native 72
(assert let140) ; native 73
(assert let138) ; native 74
(assert let136) ; native 75
(assert let134) ; native 76
(assert let132) ; native 77
(assert let130) ; native 78
(assert let128) ; native 79
(assert let126) ; native 80
(assert let124) ; native 81
(assert let122) ; native 82
(assert let120) ; native 83
(assert let113) ; native 84
(assert let111) ; native 85
(assert let109) ; native 86
(assert let107) ; native 87
(assert let105) ; native 88
(assert let103) ; native 89
(assert let101) ; native 90
(assert let99) ; native 91
(assert let97) ; native 92
(assert let95) ; native 93
(assert let93) ; native 94
(assert let91) ; native 95
(assert let89) ; native 96
(assert let87) ; native 97
(assert let85) ; native 98
(assert let83) ; native 99
(assert let75) ; native 100
(assert let72) ; native 101
(assert (not let69)) ; native 102
; algebraic part
(assert (eqmodP1 let149!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let147!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let145!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let143!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let141!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let139!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let137!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let135!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let133!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let131!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let129!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let127!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let125!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let123!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let121!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let119!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let112!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let110!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let108!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let106!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let104!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let102!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let100!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let98!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let96!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let94!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let92!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let90!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let88!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let86!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let84!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let82!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let74!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let71!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (not (eqmodP1 let68!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 102
(check-sat)
(exit)
