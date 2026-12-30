; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 36/36/36/36 disj 0/0/0/0 neg 1/1/1/1 other 72/0/72/0; selectors 0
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
(declare-fun fresh_pf23_sum_bit7 () Int)
(declare-fun fresh_pf22_sum_bit6 () Int)
(declare-fun fresh_pf21_sum_bit5 () Int)
(declare-fun fresh_pf20_sum_bit4 () Int)
(declare-fun fresh_pf19_sum_bit3 () Int)
(declare-fun fresh_pf18_sum_bit2 () Int)
(declare-fun fresh_pf17_sum_bit1 () Int)
(declare-fun fresh_pf16_sum_bit0 () Int)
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
(declare-fun fresh_pf31_sum_bit15 () Int)
(declare-fun fresh_pf30_sum_bit14 () Int)
(declare-fun fresh_pf29_sum_bit13 () Int)
(declare-fun fresh_pf28_sum_bit12 () Int)
(declare-fun fresh_pf27_sum_bit11 () Int)
(declare-fun fresh_pf26_sum_bit10 () Int)
(declare-fun fresh_pf25_sum_bit9 () Int)
(declare-fun fresh_pf24_sum_bit8 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int fresh_pf23_sum_bit7)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 64)
(define-fun let4 () Int fresh_pf22_sum_bit6)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 32)
(define-fun let7 () Int fresh_pf21_sum_bit5)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 16)
(define-fun let10 () Int fresh_pf20_sum_bit4)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 8)
(define-fun let13 () Int fresh_pf19_sum_bit3)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 4)
(define-fun let16 () Int fresh_pf18_sum_bit2)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2)
(define-fun let19 () Int fresh_pf17_sum_bit1)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int fresh_pf16_sum_bit0)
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
(define-fun let47 () Int (* let43 let40))
(define-fun let48 () Int 32768)
(define-fun let49 () Int fresh_pf31_sum_bit15)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int 16384)
(define-fun let52 () Int fresh_pf30_sum_bit14)
(define-fun let53 () Int (* let52 let51))
(define-fun let54 () Int 8192)
(define-fun let55 () Int fresh_pf29_sum_bit13)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Int 4096)
(define-fun let58 () Int fresh_pf28_sum_bit12)
(define-fun let59 () Int (* let58 let57))
(define-fun let60 () Int 2048)
(define-fun let61 () Int fresh_pf27_sum_bit11)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Int 1024)
(define-fun let64 () Int fresh_pf26_sum_bit10)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Int 512)
(define-fun let67 () Int fresh_pf25_sum_bit9)
(define-fun let68 () Int (* let67 let66))
(define-fun let69 () Int 256)
(define-fun let70 () Int fresh_pf24_sum_bit8)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2 let71 let68 let65 let62 let59 let56 let53 let50))
(define-fun let73 () Bool (= (mod (- let72 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let49 let49))
(define-fun let75 () Bool (= (mod (- let74 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let52 let52))
(define-fun let77 () Bool (= (mod (- let76 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let55 let55))
(define-fun let79 () Bool (= (mod (- let78 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let58 let58))
(define-fun let81 () Bool (= (mod (- let80 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let61 let61))
(define-fun let83 () Bool (= (mod (- let82 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let64 let64))
(define-fun let85 () Bool (= (mod (- let84 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let67 let67))
(define-fun let87 () Bool (= (mod (- let86 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let70 let70))
(define-fun let89 () Bool (= (mod (- let88 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let1 let1))
(define-fun let91 () Bool (= (mod (- let90 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let4 let4))
(define-fun let93 () Bool (= (mod (- let92 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let7 let7))
(define-fun let95 () Bool (= (mod (- let94 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let10 let10))
(define-fun let97 () Bool (= (mod (- let96 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let13 let13))
(define-fun let99 () Bool (= (mod (- let98 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let16 let16))
(define-fun let101 () Bool (= (mod (- let100 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let19 let19))
(define-fun let103 () Bool (= (mod (- let102 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let21 let21))
(define-fun let105 () Bool (= (mod (- let104 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (and let105 let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83 let81 let79 let77 let75 let73))
(define-fun let107 () Int (* let44 let41))
(define-fun let108 () Int fresh_pf15_sum_bit15)
(define-fun let109 () Int (* let108 let48))
(define-fun let110 () Int fresh_pf14_sum_bit14)
(define-fun let111 () Int (* let110 let51))
(define-fun let112 () Int fresh_pf13_sum_bit13)
(define-fun let113 () Int (* let112 let54))
(define-fun let114 () Int fresh_pf12_sum_bit12)
(define-fun let115 () Int (* let114 let57))
(define-fun let116 () Int fresh_pf11_sum_bit11)
(define-fun let117 () Int (* let116 let60))
(define-fun let118 () Int fresh_pf10_sum_bit10)
(define-fun let119 () Int (* let118 let63))
(define-fun let120 () Int fresh_pf9_sum_bit9)
(define-fun let121 () Int (* let120 let66))
(define-fun let122 () Int fresh_pf8_sum_bit8)
(define-fun let123 () Int (* let122 let69))
(define-fun let124 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24 let123 let121 let119 let117 let115 let113 let111 let109))
(define-fun let125 () Bool (= (mod (- let124 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let108 let108))
(define-fun let127 () Bool (= (mod (- let126 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let110 let110))
(define-fun let129 () Bool (= (mod (- let128 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let112 let112))
(define-fun let131 () Bool (= (mod (- let130 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let114 let114))
(define-fun let133 () Bool (= (mod (- let132 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let116 let116))
(define-fun let135 () Bool (= (mod (- let134 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let118 let118))
(define-fun let137 () Bool (= (mod (- let136 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let120 let120))
(define-fun let139 () Bool (= (mod (- let138 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let122 let122))
(define-fun let141 () Bool (= (mod (- let140 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let23 let23))
(define-fun let143 () Bool (= (mod (- let142 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let25 let25))
(define-fun let145 () Bool (= (mod (- let144 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let27 let27))
(define-fun let147 () Bool (= (mod (- let146 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let29 let29))
(define-fun let149 () Bool (= (mod (- let148 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let31 let31))
(define-fun let151 () Bool (= (mod (- let150 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let33 let33))
(define-fun let153 () Bool (= (mod (- let152 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let35 let35))
(define-fun let155 () Bool (= (mod (- let154 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let37 let37))
(define-fun let157 () Bool (= (mod (- let156 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Bool (and let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137 let135 let133 let131 let129 let127 let125))
(define-fun let159 () Bool (and let158 let106 let46))
(define-fun let160 () Bool (=> let159 let39))
(define-fun let161 () Bool (not let160))
(define-fun let37!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let156!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let154!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let152!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let150!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let148!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let146!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let144!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let142!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let140!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let138!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let136!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let134!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let132!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let130!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let128!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let126!p () (Poly Int) (PMul let108!p let108!p))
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
(define-fun let69!p () (Poly Int) (PConst 256))
(define-fun let123!p () (Poly Int) (PMul let122!p let69!p))
(define-fun let66!p () (Poly Int) (PConst 512))
(define-fun let121!p () (Poly Int) (PMul let120!p let66!p))
(define-fun let63!p () (Poly Int) (PConst 1024))
(define-fun let119!p () (Poly Int) (PMul let118!p let63!p))
(define-fun let60!p () (Poly Int) (PConst 2048))
(define-fun let117!p () (Poly Int) (PMul let116!p let60!p))
(define-fun let57!p () (Poly Int) (PConst 4096))
(define-fun let115!p () (Poly Int) (PMul let114!p let57!p))
(define-fun let54!p () (Poly Int) (PConst 8192))
(define-fun let113!p () (Poly Int) (PMul let112!p let54!p))
(define-fun let51!p () (Poly Int) (PConst 16384))
(define-fun let111!p () (Poly Int) (PMul let110!p let51!p))
(define-fun let48!p () (Poly Int) (PConst 32768))
(define-fun let109!p () (Poly Int) (PMul let108!p let48!p))
(define-fun let124!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p) let123!p) let121!p) let119!p) let117!p) let115!p) let113!p) let111!p) let109!p))
(define-fun let44!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let41!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let107!p () (Poly Int) (PMul let44!p let41!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf16_sum_bit0))
(define-fun let104!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf17_sum_bit1))
(define-fun let102!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf18_sum_bit2))
(define-fun let100!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf19_sum_bit3))
(define-fun let98!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf20_sum_bit4))
(define-fun let96!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf21_sum_bit5))
(define-fun let94!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf22_sum_bit6))
(define-fun let92!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf23_sum_bit7))
(define-fun let90!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf24_sum_bit8))
(define-fun let88!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf25_sum_bit9))
(define-fun let86!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf26_sum_bit10))
(define-fun let84!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf27_sum_bit11))
(define-fun let82!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf28_sum_bit12))
(define-fun let80!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf29_sum_bit13))
(define-fun let78!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf30_sum_bit14))
(define-fun let76!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf31_sum_bit15))
(define-fun let74!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let66!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let63!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let60!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let57!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let51!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let71!p) let68!p) let65!p) let62!p) let59!p) let56!p) let53!p) let50!p))
(define-fun let43!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let40!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let47!p () (Poly Int) (PMul let43!p let40!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf23_sum_bit7 0)) ; native 0
(assert (< fresh_pf23_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf22_sum_bit6 0)) ; native 2
(assert (< fresh_pf22_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf21_sum_bit5 0)) ; native 4
(assert (< fresh_pf21_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf20_sum_bit4 0)) ; native 6
(assert (< fresh_pf20_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf19_sum_bit3 0)) ; native 8
(assert (< fresh_pf19_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf18_sum_bit2 0)) ; native 10
(assert (< fresh_pf18_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf17_sum_bit1 0)) ; native 12
(assert (< fresh_pf17_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf16_sum_bit0 0)) ; native 14
(assert (< fresh_pf16_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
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
(assert (>= fresh_pf31_sum_bit15 0)) ; native 40
(assert (< fresh_pf31_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf30_sum_bit14 0)) ; native 42
(assert (< fresh_pf30_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf29_sum_bit13 0)) ; native 44
(assert (< fresh_pf29_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf28_sum_bit12 0)) ; native 46
(assert (< fresh_pf28_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf27_sum_bit11 0)) ; native 48
(assert (< fresh_pf27_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf26_sum_bit10 0)) ; native 50
(assert (< fresh_pf26_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf25_sum_bit9 0)) ; native 52
(assert (< fresh_pf25_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf24_sum_bit8 0)) ; native 54
(assert (< fresh_pf24_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf15_sum_bit15 0)) ; native 56
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf14_sum_bit14 0)) ; native 58
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf13_sum_bit13 0)) ; native 60
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf12_sum_bit12 0)) ; native 62
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf11_sum_bit11 0)) ; native 64
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf10_sum_bit10 0)) ; native 66
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf9_sum_bit9 0)) ; native 68
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf8_sum_bit8 0)) ; native 70
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert let157) ; native 72
(assert let155) ; native 73
(assert let153) ; native 74
(assert let151) ; native 75
(assert let149) ; native 76
(assert let147) ; native 77
(assert let145) ; native 78
(assert let143) ; native 79
(assert let141) ; native 80
(assert let139) ; native 81
(assert let137) ; native 82
(assert let135) ; native 83
(assert let133) ; native 84
(assert let131) ; native 85
(assert let129) ; native 86
(assert let127) ; native 87
(assert let125) ; native 88
(assert let105) ; native 89
(assert let103) ; native 90
(assert let101) ; native 91
(assert let99) ; native 92
(assert let97) ; native 93
(assert let95) ; native 94
(assert let93) ; native 95
(assert let91) ; native 96
(assert let89) ; native 97
(assert let87) ; native 98
(assert let85) ; native 99
(assert let83) ; native 100
(assert let81) ; native 101
(assert let79) ; native 102
(assert let77) ; native 103
(assert let75) ; native 104
(assert let73) ; native 105
(assert let45) ; native 106
(assert let42) ; native 107
(assert (not let39)) ; native 108
; algebraic part
(assert (eqmodP1 let156!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let154!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let152!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let150!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let148!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let146!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let144!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let142!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let140!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let138!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let136!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let134!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let132!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let130!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let128!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let126!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let124!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let104!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let102!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let100!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let98!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let96!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let94!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let92!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let90!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let88!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let86!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let84!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let82!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let80!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let78!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let76!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let74!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let72!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (not (eqmodP1 let38!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 108
(check-sat)
(exit)
