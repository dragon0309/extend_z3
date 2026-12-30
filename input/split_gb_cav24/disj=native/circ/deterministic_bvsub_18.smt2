; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_18.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 42/42/42/42 disj 0/0/0/0 neg 1/1/1/1 other 84/0/84/0; selectors 0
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
(declare-fun fresh_pf36_sub_bit17 () Int)
(declare-fun fresh_pf35_sub_bit16 () Int)
(declare-fun fresh_pf34_sub_bit15 () Int)
(declare-fun fresh_pf33_sub_bit14 () Int)
(declare-fun fresh_pf32_sub_bit13 () Int)
(declare-fun fresh_pf31_sub_bit12 () Int)
(declare-fun fresh_pf30_sub_bit11 () Int)
(declare-fun fresh_pf29_sub_bit10 () Int)
(declare-fun fresh_pf28_sub_bit9 () Int)
(declare-fun fresh_pf27_sub_bit8 () Int)
(declare-fun fresh_pf26_sub_bit7 () Int)
(declare-fun fresh_pf25_sub_bit6 () Int)
(declare-fun fresh_pf24_sub_bit5 () Int)
(declare-fun fresh_pf23_sub_bit4 () Int)
(declare-fun fresh_pf22_sub_bit3 () Int)
(declare-fun fresh_pf21_sub_bit2 () Int)
(declare-fun fresh_pf20_sub_bit1 () Int)
(declare-fun fresh_pf19_sub_bit0 () Int)
(declare-fun fresh_pf17_sub_bit17 () Int)
(declare-fun fresh_pf16_sub_bit16 () Int)
(declare-fun fresh_pf15_sub_bit15 () Int)
(declare-fun fresh_pf14_sub_bit14 () Int)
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
(declare-fun fresh_pf37_sub_bit18 () Int)
(declare-fun fresh_pf18_sub_bit18 () Int)
(define-fun let0 () Int 131072)
(define-fun let1 () Int fresh_pf36_sub_bit17)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 65536)
(define-fun let4 () Int fresh_pf35_sub_bit16)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 32768)
(define-fun let7 () Int fresh_pf34_sub_bit15)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 16384)
(define-fun let10 () Int fresh_pf33_sub_bit14)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 8192)
(define-fun let13 () Int fresh_pf32_sub_bit13)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 4096)
(define-fun let16 () Int fresh_pf31_sub_bit12)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2048)
(define-fun let19 () Int fresh_pf30_sub_bit11)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 1024)
(define-fun let22 () Int fresh_pf29_sub_bit10)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 512)
(define-fun let25 () Int fresh_pf28_sub_bit9)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 256)
(define-fun let28 () Int fresh_pf27_sub_bit8)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 128)
(define-fun let31 () Int fresh_pf26_sub_bit7)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int 64)
(define-fun let34 () Int fresh_pf25_sub_bit6)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Int 32)
(define-fun let37 () Int fresh_pf24_sub_bit5)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int 16)
(define-fun let40 () Int fresh_pf23_sub_bit4)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Int 8)
(define-fun let43 () Int fresh_pf22_sub_bit3)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int 4)
(define-fun let46 () Int fresh_pf21_sub_bit2)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int 2)
(define-fun let49 () Int fresh_pf20_sub_bit1)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int fresh_pf19_sub_bit0)
(define-fun let52 () Int (+ let51 let50 let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let53 () Int fresh_pf17_sub_bit17)
(define-fun let54 () Int (* let53 let0))
(define-fun let55 () Int fresh_pf16_sub_bit16)
(define-fun let56 () Int (* let55 let3))
(define-fun let57 () Int fresh_pf15_sub_bit15)
(define-fun let58 () Int (* let57 let6))
(define-fun let59 () Int fresh_pf14_sub_bit14)
(define-fun let60 () Int (* let59 let9))
(define-fun let61 () Int fresh_pf13_sub_bit13)
(define-fun let62 () Int (* let61 let12))
(define-fun let63 () Int fresh_pf12_sub_bit12)
(define-fun let64 () Int (* let63 let15))
(define-fun let65 () Int fresh_pf11_sub_bit11)
(define-fun let66 () Int (* let65 let18))
(define-fun let67 () Int fresh_pf10_sub_bit10)
(define-fun let68 () Int (* let67 let21))
(define-fun let69 () Int fresh_pf9_sub_bit9)
(define-fun let70 () Int (* let69 let24))
(define-fun let71 () Int fresh_pf8_sub_bit8)
(define-fun let72 () Int (* let71 let27))
(define-fun let73 () Int fresh_pf7_sub_bit7)
(define-fun let74 () Int (* let73 let30))
(define-fun let75 () Int fresh_pf6_sub_bit6)
(define-fun let76 () Int (* let75 let33))
(define-fun let77 () Int fresh_pf5_sub_bit5)
(define-fun let78 () Int (* let77 let36))
(define-fun let79 () Int fresh_pf4_sub_bit4)
(define-fun let80 () Int (* let79 let39))
(define-fun let81 () Int fresh_pf3_sub_bit3)
(define-fun let82 () Int (* let81 let42))
(define-fun let83 () Int fresh_pf2_sub_bit2)
(define-fun let84 () Int (* let83 let45))
(define-fun let85 () Int fresh_pf1_sub_bit1)
(define-fun let86 () Int (* let85 let48))
(define-fun let87 () Int fresh_pf0_sub_bit0)
(define-fun let88 () Int (+ let87 let86 let84 let82 let80 let78 let76 let74 let72 let70 let68 let66 let64 let62 let60 let58 let56 let54))
(define-fun let89 () Bool (= (mod (- let88 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int b_def_2_uint)
(define-fun let91 () Int b_def_1_uint)
(define-fun let92 () Bool (= (mod (- let91 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int a_def_2_uint)
(define-fun let94 () Int a_def_1_uint)
(define-fun let95 () Bool (= (mod (- let94 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (and let95 let92))
(define-fun let97 () Int 262144)
(define-fun let98 () Int (- let90))
(define-fun let99 () Int (+ let93 let98 let97))
(define-fun let100 () Int fresh_pf37_sub_bit18)
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Int (+ let51 let50 let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let101))
(define-fun let103 () Bool (= (mod (- let102 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let100 let100))
(define-fun let105 () Bool (= (mod (- let104 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let1 let1))
(define-fun let107 () Bool (= (mod (- let106 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let4 let4))
(define-fun let109 () Bool (= (mod (- let108 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let7 let7))
(define-fun let111 () Bool (= (mod (- let110 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let10 let10))
(define-fun let113 () Bool (= (mod (- let112 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let13 let13))
(define-fun let115 () Bool (= (mod (- let114 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let16 let16))
(define-fun let117 () Bool (= (mod (- let116 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let19 let19))
(define-fun let119 () Bool (= (mod (- let118 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let22 let22))
(define-fun let121 () Bool (= (mod (- let120 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let25 let25))
(define-fun let123 () Bool (= (mod (- let122 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let28 let28))
(define-fun let125 () Bool (= (mod (- let124 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let31 let31))
(define-fun let127 () Bool (= (mod (- let126 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let34 let34))
(define-fun let129 () Bool (= (mod (- let128 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let37 let37))
(define-fun let131 () Bool (= (mod (- let130 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let40 let40))
(define-fun let133 () Bool (= (mod (- let132 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let43 let43))
(define-fun let135 () Bool (= (mod (- let134 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let46 let46))
(define-fun let137 () Bool (= (mod (- let136 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let49 let49))
(define-fun let139 () Bool (= (mod (- let138 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let51 let51))
(define-fun let141 () Bool (= (mod (- let140 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Bool (and let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105 let103))
(define-fun let143 () Int (- let91))
(define-fun let144 () Int (+ let94 let143 let97))
(define-fun let145 () Int fresh_pf18_sub_bit18)
(define-fun let146 () Int (* let145 let97))
(define-fun let147 () Int (+ let87 let86 let84 let82 let80 let78 let76 let74 let72 let70 let68 let66 let64 let62 let60 let58 let56 let54 let146))
(define-fun let148 () Bool (= (mod (- let147 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let145 let145))
(define-fun let150 () Bool (= (mod (- let149 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let53 let53))
(define-fun let152 () Bool (= (mod (- let151 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let55 let55))
(define-fun let154 () Bool (= (mod (- let153 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let57 let57))
(define-fun let156 () Bool (= (mod (- let155 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let59 let59))
(define-fun let158 () Bool (= (mod (- let157 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let61 let61))
(define-fun let160 () Bool (= (mod (- let159 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let63 let63))
(define-fun let162 () Bool (= (mod (- let161 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let65 let65))
(define-fun let164 () Bool (= (mod (- let163 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let67 let67))
(define-fun let166 () Bool (= (mod (- let165 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let69 let69))
(define-fun let168 () Bool (= (mod (- let167 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let71 let71))
(define-fun let170 () Bool (= (mod (- let169 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let73 let73))
(define-fun let172 () Bool (= (mod (- let171 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let75 let75))
(define-fun let174 () Bool (= (mod (- let173 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let77 let77))
(define-fun let176 () Bool (= (mod (- let175 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let79 let79))
(define-fun let178 () Bool (= (mod (- let177 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let81 let81))
(define-fun let180 () Bool (= (mod (- let179 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let83 let83))
(define-fun let182 () Bool (= (mod (- let181 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let85 let85))
(define-fun let184 () Bool (= (mod (- let183 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let87 let87))
(define-fun let186 () Bool (= (mod (- let185 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Bool (and let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158 let156 let154 let152 let150 let148))
(define-fun let188 () Bool (and let187 let142 let96))
(define-fun let189 () Bool (=> let188 let89))
(define-fun let190 () Bool (not let189))
(define-fun let87!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let185!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let183!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let181!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let179!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let177!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let175!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let173!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let171!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let169!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let167!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let165!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let163!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let161!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let159!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let157!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let155!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf16_sub_bit16))
(define-fun let153!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf17_sub_bit17))
(define-fun let151!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf18_sub_bit18))
(define-fun let149!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let48!p () (Poly Int) (PConst 2))
(define-fun let86!p () (Poly Int) (PMul let85!p let48!p))
(define-fun let45!p () (Poly Int) (PConst 4))
(define-fun let84!p () (Poly Int) (PMul let83!p let45!p))
(define-fun let42!p () (Poly Int) (PConst 8))
(define-fun let82!p () (Poly Int) (PMul let81!p let42!p))
(define-fun let39!p () (Poly Int) (PConst 16))
(define-fun let80!p () (Poly Int) (PMul let79!p let39!p))
(define-fun let36!p () (Poly Int) (PConst 32))
(define-fun let78!p () (Poly Int) (PMul let77!p let36!p))
(define-fun let33!p () (Poly Int) (PConst 64))
(define-fun let76!p () (Poly Int) (PMul let75!p let33!p))
(define-fun let30!p () (Poly Int) (PConst 128))
(define-fun let74!p () (Poly Int) (PMul let73!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 256))
(define-fun let72!p () (Poly Int) (PMul let71!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 512))
(define-fun let70!p () (Poly Int) (PMul let69!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 1024))
(define-fun let68!p () (Poly Int) (PMul let67!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 2048))
(define-fun let66!p () (Poly Int) (PMul let65!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 4096))
(define-fun let64!p () (Poly Int) (PMul let63!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 8192))
(define-fun let62!p () (Poly Int) (PMul let61!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 16384))
(define-fun let60!p () (Poly Int) (PMul let59!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 32768))
(define-fun let58!p () (Poly Int) (PMul let57!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 65536))
(define-fun let56!p () (Poly Int) (PMul let55!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 131072))
(define-fun let54!p () (Poly Int) (PMul let53!p let0!p))
(define-fun let97!p () (Poly Int) (PConst 262144))
(define-fun let146!p () (Poly Int) (PMul let145!p let97!p))
(define-fun let147!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let87!p let86!p) let84!p) let82!p) let80!p) let78!p) let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p) let146!p))
(define-fun let94!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let91!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let143!p () (Poly Int) (PNeg let91!p))
(define-fun let144!p () (Poly Int) (PAdd (PAdd let94!p let143!p) let97!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf19_sub_bit0))
(define-fun let140!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf20_sub_bit1))
(define-fun let138!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf21_sub_bit2))
(define-fun let136!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf22_sub_bit3))
(define-fun let134!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf23_sub_bit4))
(define-fun let132!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf24_sub_bit5))
(define-fun let130!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf25_sub_bit6))
(define-fun let128!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf26_sub_bit7))
(define-fun let126!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf27_sub_bit8))
(define-fun let124!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf28_sub_bit9))
(define-fun let122!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf29_sub_bit10))
(define-fun let120!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf30_sub_bit11))
(define-fun let118!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf31_sub_bit12))
(define-fun let116!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf32_sub_bit13))
(define-fun let114!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf33_sub_bit14))
(define-fun let112!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf34_sub_bit15))
(define-fun let110!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf35_sub_bit16))
(define-fun let108!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf36_sub_bit17))
(define-fun let106!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf37_sub_bit18))
(define-fun let104!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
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
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let50!p) let47!p) let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let101!p))
(define-fun let93!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let90!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let98!p () (Poly Int) (PNeg let90!p))
(define-fun let99!p () (Poly Int) (PAdd (PAdd let93!p let98!p) let97!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let87!p let86!p) let84!p) let82!p) let80!p) let78!p) let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p))
(define-fun let52!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let50!p) let47!p) let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf36_sub_bit17 0)) ; native 0
(assert (< fresh_pf36_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf35_sub_bit16 0)) ; native 2
(assert (< fresh_pf35_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf34_sub_bit15 0)) ; native 4
(assert (< fresh_pf34_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf33_sub_bit14 0)) ; native 6
(assert (< fresh_pf33_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf32_sub_bit13 0)) ; native 8
(assert (< fresh_pf32_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf31_sub_bit12 0)) ; native 10
(assert (< fresh_pf31_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf30_sub_bit11 0)) ; native 12
(assert (< fresh_pf30_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf29_sub_bit10 0)) ; native 14
(assert (< fresh_pf29_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf28_sub_bit9 0)) ; native 16
(assert (< fresh_pf28_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf27_sub_bit8 0)) ; native 18
(assert (< fresh_pf27_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf26_sub_bit7 0)) ; native 20
(assert (< fresh_pf26_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf25_sub_bit6 0)) ; native 22
(assert (< fresh_pf25_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf24_sub_bit5 0)) ; native 24
(assert (< fresh_pf24_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf23_sub_bit4 0)) ; native 26
(assert (< fresh_pf23_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf22_sub_bit3 0)) ; native 28
(assert (< fresh_pf22_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf21_sub_bit2 0)) ; native 30
(assert (< fresh_pf21_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf20_sub_bit1 0)) ; native 32
(assert (< fresh_pf20_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf19_sub_bit0 0)) ; native 34
(assert (< fresh_pf19_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf17_sub_bit17 0)) ; native 36
(assert (< fresh_pf17_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf16_sub_bit16 0)) ; native 38
(assert (< fresh_pf16_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf15_sub_bit15 0)) ; native 40
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf14_sub_bit14 0)) ; native 42
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf13_sub_bit13 0)) ; native 44
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf12_sub_bit12 0)) ; native 46
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf11_sub_bit11 0)) ; native 48
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf10_sub_bit10 0)) ; native 50
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf9_sub_bit9 0)) ; native 52
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf8_sub_bit8 0)) ; native 54
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf7_sub_bit7 0)) ; native 56
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf6_sub_bit6 0)) ; native 58
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf5_sub_bit5 0)) ; native 60
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf4_sub_bit4 0)) ; native 62
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf3_sub_bit3 0)) ; native 64
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf2_sub_bit2 0)) ; native 66
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf1_sub_bit1 0)) ; native 68
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf0_sub_bit0 0)) ; native 70
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= b_def_2_uint 0)) ; native 72
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_1_uint 0)) ; native 74
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_uint 0)) ; native 76
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_uint 0)) ; native 78
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf37_sub_bit18 0)) ; native 80
(assert (< fresh_pf37_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf18_sub_bit18 0)) ; native 82
(assert (< fresh_pf18_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert let186) ; native 84
(assert let184) ; native 85
(assert let182) ; native 86
(assert let180) ; native 87
(assert let178) ; native 88
(assert let176) ; native 89
(assert let174) ; native 90
(assert let172) ; native 91
(assert let170) ; native 92
(assert let168) ; native 93
(assert let166) ; native 94
(assert let164) ; native 95
(assert let162) ; native 96
(assert let160) ; native 97
(assert let158) ; native 98
(assert let156) ; native 99
(assert let154) ; native 100
(assert let152) ; native 101
(assert let150) ; native 102
(assert let148) ; native 103
(assert let141) ; native 104
(assert let139) ; native 105
(assert let137) ; native 106
(assert let135) ; native 107
(assert let133) ; native 108
(assert let131) ; native 109
(assert let129) ; native 110
(assert let127) ; native 111
(assert let125) ; native 112
(assert let123) ; native 113
(assert let121) ; native 114
(assert let119) ; native 115
(assert let117) ; native 116
(assert let115) ; native 117
(assert let113) ; native 118
(assert let111) ; native 119
(assert let109) ; native 120
(assert let107) ; native 121
(assert let105) ; native 122
(assert let103) ; native 123
(assert let95) ; native 124
(assert let92) ; native 125
(assert (not let89)) ; native 126
; algebraic part
(assert (eqmodP1 let185!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let183!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let181!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let179!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let177!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let175!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let173!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let171!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let169!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let167!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let165!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let163!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let161!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let159!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let157!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let155!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let153!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let151!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let149!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let147!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let140!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let138!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let136!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let134!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let132!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let130!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let128!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let126!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let124!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let122!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let120!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let118!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let116!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let114!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let112!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let110!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let108!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let106!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let104!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let102!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let94!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let91!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (not (eqmodP1 let88!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 126
(check-sat)
(exit)
