; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 96/0/96/0; selectors 0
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
(declare-fun fresh_pf32_sum_bit10 () Int)
(declare-fun fresh_pf31_sum_bit9 () Int)
(declare-fun fresh_pf30_sum_bit8 () Int)
(declare-fun fresh_pf29_sum_bit7 () Int)
(declare-fun fresh_pf28_sum_bit6 () Int)
(declare-fun fresh_pf27_sum_bit5 () Int)
(declare-fun fresh_pf26_sum_bit4 () Int)
(declare-fun fresh_pf25_sum_bit3 () Int)
(declare-fun fresh_pf24_sum_bit2 () Int)
(declare-fun fresh_pf23_sum_bit1 () Int)
(declare-fun fresh_pf22_sum_bit0 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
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
(declare-fun fresh_pf43_sum_bit21 () Int)
(declare-fun fresh_pf42_sum_bit20 () Int)
(declare-fun fresh_pf41_sum_bit19 () Int)
(declare-fun fresh_pf40_sum_bit18 () Int)
(declare-fun fresh_pf39_sum_bit17 () Int)
(declare-fun fresh_pf38_sum_bit16 () Int)
(declare-fun fresh_pf37_sum_bit15 () Int)
(declare-fun fresh_pf36_sum_bit14 () Int)
(declare-fun fresh_pf35_sum_bit13 () Int)
(declare-fun fresh_pf34_sum_bit12 () Int)
(declare-fun fresh_pf33_sum_bit11 () Int)
(declare-fun fresh_pf21_sum_bit21 () Int)
(declare-fun fresh_pf20_sum_bit20 () Int)
(declare-fun fresh_pf19_sum_bit19 () Int)
(declare-fun fresh_pf18_sum_bit18 () Int)
(declare-fun fresh_pf17_sum_bit17 () Int)
(declare-fun fresh_pf16_sum_bit16 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(define-fun let0 () Int 1024)
(define-fun let1 () Int fresh_pf32_sum_bit10)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 512)
(define-fun let4 () Int fresh_pf31_sum_bit9)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 256)
(define-fun let7 () Int fresh_pf30_sum_bit8)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 128)
(define-fun let10 () Int fresh_pf29_sum_bit7)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 64)
(define-fun let13 () Int fresh_pf28_sum_bit6)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 32)
(define-fun let16 () Int fresh_pf27_sum_bit5)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 16)
(define-fun let19 () Int fresh_pf26_sum_bit4)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 8)
(define-fun let22 () Int fresh_pf25_sum_bit3)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 4)
(define-fun let25 () Int fresh_pf24_sum_bit2)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 2)
(define-fun let28 () Int fresh_pf23_sum_bit1)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int fresh_pf22_sum_bit0)
(define-fun let31 () Int (+ let30 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let32 () Int fresh_pf10_sum_bit10)
(define-fun let33 () Int (* let32 let0))
(define-fun let34 () Int fresh_pf9_sum_bit9)
(define-fun let35 () Int (* let34 let3))
(define-fun let36 () Int fresh_pf8_sum_bit8)
(define-fun let37 () Int (* let36 let6))
(define-fun let38 () Int fresh_pf7_sum_bit7)
(define-fun let39 () Int (* let38 let9))
(define-fun let40 () Int fresh_pf6_sum_bit6)
(define-fun let41 () Int (* let40 let12))
(define-fun let42 () Int fresh_pf5_sum_bit5)
(define-fun let43 () Int (* let42 let15))
(define-fun let44 () Int fresh_pf4_sum_bit4)
(define-fun let45 () Int (* let44 let18))
(define-fun let46 () Int fresh_pf3_sum_bit3)
(define-fun let47 () Int (* let46 let21))
(define-fun let48 () Int fresh_pf2_sum_bit2)
(define-fun let49 () Int (* let48 let24))
(define-fun let50 () Int fresh_pf1_sum_bit1)
(define-fun let51 () Int (* let50 let27))
(define-fun let52 () Int fresh_pf0_sum_bit0)
(define-fun let53 () Int (+ let52 let51 let49 let47 let45 let43 let41 let39 let37 let35 let33))
(define-fun let54 () Bool (= (mod (- let53 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int b_def_2_uint)
(define-fun let56 () Int b_def_1_uint)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_uint)
(define-fun let59 () Int a_def_1_uint)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let57))
(define-fun let62 () Int (* let58 let55))
(define-fun let63 () Int 2097152)
(define-fun let64 () Int fresh_pf43_sum_bit21)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Int 1048576)
(define-fun let67 () Int fresh_pf42_sum_bit20)
(define-fun let68 () Int (* let67 let66))
(define-fun let69 () Int 524288)
(define-fun let70 () Int fresh_pf41_sum_bit19)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Int 262144)
(define-fun let73 () Int fresh_pf40_sum_bit18)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Int 131072)
(define-fun let76 () Int fresh_pf39_sum_bit17)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int 65536)
(define-fun let79 () Int fresh_pf38_sum_bit16)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Int 32768)
(define-fun let82 () Int fresh_pf37_sum_bit15)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int 16384)
(define-fun let85 () Int fresh_pf36_sum_bit14)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Int 8192)
(define-fun let88 () Int fresh_pf35_sum_bit13)
(define-fun let89 () Int (* let88 let87))
(define-fun let90 () Int 4096)
(define-fun let91 () Int fresh_pf34_sum_bit12)
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Int 2048)
(define-fun let94 () Int fresh_pf33_sum_bit11)
(define-fun let95 () Int (* let94 let93))
(define-fun let96 () Int (+ let30 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let95 let92 let89 let86 let83 let80 let77 let74 let71 let68 let65))
(define-fun let97 () Bool (= (mod (- let96 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let64 let64))
(define-fun let99 () Bool (= (mod (- let98 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let67 let67))
(define-fun let101 () Bool (= (mod (- let100 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let70 let70))
(define-fun let103 () Bool (= (mod (- let102 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let73 let73))
(define-fun let105 () Bool (= (mod (- let104 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let76 let76))
(define-fun let107 () Bool (= (mod (- let106 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let79 let79))
(define-fun let109 () Bool (= (mod (- let108 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let82 let82))
(define-fun let111 () Bool (= (mod (- let110 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let85 let85))
(define-fun let113 () Bool (= (mod (- let112 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let88 let88))
(define-fun let115 () Bool (= (mod (- let114 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let91 let91))
(define-fun let117 () Bool (= (mod (- let116 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let94 let94))
(define-fun let119 () Bool (= (mod (- let118 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let1 let1))
(define-fun let121 () Bool (= (mod (- let120 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let4 let4))
(define-fun let123 () Bool (= (mod (- let122 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let7 let7))
(define-fun let125 () Bool (= (mod (- let124 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let10 let10))
(define-fun let127 () Bool (= (mod (- let126 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let13 let13))
(define-fun let129 () Bool (= (mod (- let128 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let16 let16))
(define-fun let131 () Bool (= (mod (- let130 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let19 let19))
(define-fun let133 () Bool (= (mod (- let132 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let22 let22))
(define-fun let135 () Bool (= (mod (- let134 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let25 let25))
(define-fun let137 () Bool (= (mod (- let136 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let28 let28))
(define-fun let139 () Bool (= (mod (- let138 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let30 let30))
(define-fun let141 () Bool (= (mod (- let140 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Bool (and let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105 let103 let101 let99 let97))
(define-fun let143 () Int (* let59 let56))
(define-fun let144 () Int fresh_pf21_sum_bit21)
(define-fun let145 () Int (* let144 let63))
(define-fun let146 () Int fresh_pf20_sum_bit20)
(define-fun let147 () Int (* let146 let66))
(define-fun let148 () Int fresh_pf19_sum_bit19)
(define-fun let149 () Int (* let148 let69))
(define-fun let150 () Int fresh_pf18_sum_bit18)
(define-fun let151 () Int (* let150 let72))
(define-fun let152 () Int fresh_pf17_sum_bit17)
(define-fun let153 () Int (* let152 let75))
(define-fun let154 () Int fresh_pf16_sum_bit16)
(define-fun let155 () Int (* let154 let78))
(define-fun let156 () Int fresh_pf15_sum_bit15)
(define-fun let157 () Int (* let156 let81))
(define-fun let158 () Int fresh_pf14_sum_bit14)
(define-fun let159 () Int (* let158 let84))
(define-fun let160 () Int fresh_pf13_sum_bit13)
(define-fun let161 () Int (* let160 let87))
(define-fun let162 () Int fresh_pf12_sum_bit12)
(define-fun let163 () Int (* let162 let90))
(define-fun let164 () Int fresh_pf11_sum_bit11)
(define-fun let165 () Int (* let164 let93))
(define-fun let166 () Int (+ let52 let51 let49 let47 let45 let43 let41 let39 let37 let35 let33 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145))
(define-fun let167 () Bool (= (mod (- let166 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let144 let144))
(define-fun let169 () Bool (= (mod (- let168 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let146 let146))
(define-fun let171 () Bool (= (mod (- let170 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let148 let148))
(define-fun let173 () Bool (= (mod (- let172 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let150 let150))
(define-fun let175 () Bool (= (mod (- let174 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let152 let152))
(define-fun let177 () Bool (= (mod (- let176 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let154 let154))
(define-fun let179 () Bool (= (mod (- let178 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let156 let156))
(define-fun let181 () Bool (= (mod (- let180 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let158 let158))
(define-fun let183 () Bool (= (mod (- let182 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let160 let160))
(define-fun let185 () Bool (= (mod (- let184 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let162 let162))
(define-fun let187 () Bool (= (mod (- let186 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let164 let164))
(define-fun let189 () Bool (= (mod (- let188 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let32 let32))
(define-fun let191 () Bool (= (mod (- let190 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let34 let34))
(define-fun let193 () Bool (= (mod (- let192 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let36 let36))
(define-fun let195 () Bool (= (mod (- let194 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let38 let38))
(define-fun let197 () Bool (= (mod (- let196 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let40 let40))
(define-fun let199 () Bool (= (mod (- let198 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let42 let42))
(define-fun let201 () Bool (= (mod (- let200 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let44 let44))
(define-fun let203 () Bool (= (mod (- let202 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let46 let46))
(define-fun let205 () Bool (= (mod (- let204 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let48 let48))
(define-fun let207 () Bool (= (mod (- let206 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let50 let50))
(define-fun let209 () Bool (= (mod (- let208 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let52 let52))
(define-fun let211 () Bool (= (mod (- let210 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Bool (and let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167))
(define-fun let213 () Bool (and let212 let142 let61))
(define-fun let214 () Bool (=> let213 let54))
(define-fun let215 () Bool (not let214))
(define-fun let52!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let210!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let208!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let206!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let204!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let44!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let202!p () (Poly Int) (PMul let44!p let44!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let200!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let198!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let196!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let194!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let192!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let190!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let188!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let186!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let184!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let182!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let180!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf16_sum_bit16))
(define-fun let178!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let152!p () (Poly Int) (PConst fresh_pf17_sum_bit17))
(define-fun let176!p () (Poly Int) (PMul let152!p let152!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf18_sum_bit18))
(define-fun let174!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf19_sum_bit19))
(define-fun let172!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf20_sum_bit20))
(define-fun let170!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf21_sum_bit21))
(define-fun let168!p () (Poly Int) (PMul let144!p let144!p))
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
(define-fun let93!p () (Poly Int) (PConst 2048))
(define-fun let165!p () (Poly Int) (PMul let164!p let93!p))
(define-fun let90!p () (Poly Int) (PConst 4096))
(define-fun let163!p () (Poly Int) (PMul let162!p let90!p))
(define-fun let87!p () (Poly Int) (PConst 8192))
(define-fun let161!p () (Poly Int) (PMul let160!p let87!p))
(define-fun let84!p () (Poly Int) (PConst 16384))
(define-fun let159!p () (Poly Int) (PMul let158!p let84!p))
(define-fun let81!p () (Poly Int) (PConst 32768))
(define-fun let157!p () (Poly Int) (PMul let156!p let81!p))
(define-fun let78!p () (Poly Int) (PConst 65536))
(define-fun let155!p () (Poly Int) (PMul let154!p let78!p))
(define-fun let75!p () (Poly Int) (PConst 131072))
(define-fun let153!p () (Poly Int) (PMul let152!p let75!p))
(define-fun let72!p () (Poly Int) (PConst 262144))
(define-fun let151!p () (Poly Int) (PMul let150!p let72!p))
(define-fun let69!p () (Poly Int) (PConst 524288))
(define-fun let149!p () (Poly Int) (PMul let148!p let69!p))
(define-fun let66!p () (Poly Int) (PConst 1048576))
(define-fun let147!p () (Poly Int) (PMul let146!p let66!p))
(define-fun let63!p () (Poly Int) (PConst 2097152))
(define-fun let145!p () (Poly Int) (PMul let144!p let63!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let51!p) let49!p) let47!p) let45!p) let43!p) let41!p) let39!p) let37!p) let35!p) let33!p) let165!p) let163!p) let161!p) let159!p) let157!p) let155!p) let153!p) let151!p) let149!p) let147!p) let145!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let56!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let143!p () (Poly Int) (PMul let59!p let56!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf22_sum_bit0))
(define-fun let140!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf23_sum_bit1))
(define-fun let138!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf24_sum_bit2))
(define-fun let136!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf25_sum_bit3))
(define-fun let134!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf26_sum_bit4))
(define-fun let132!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf27_sum_bit5))
(define-fun let130!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf28_sum_bit6))
(define-fun let128!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf29_sum_bit7))
(define-fun let126!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf30_sum_bit8))
(define-fun let124!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf31_sum_bit9))
(define-fun let122!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf32_sum_bit10))
(define-fun let120!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf33_sum_bit11))
(define-fun let118!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf34_sum_bit12))
(define-fun let116!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let88!p () (Poly Int) (PConst fresh_pf35_sum_bit13))
(define-fun let114!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf36_sum_bit14))
(define-fun let112!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf37_sum_bit15))
(define-fun let110!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf38_sum_bit16))
(define-fun let108!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf39_sum_bit17))
(define-fun let106!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf40_sum_bit18))
(define-fun let104!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf41_sum_bit19))
(define-fun let102!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf42_sum_bit20))
(define-fun let100!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf43_sum_bit21))
(define-fun let98!p () (Poly Int) (PMul let64!p let64!p))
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
(define-fun let95!p () (Poly Int) (PMul let94!p let93!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let89!p () (Poly Int) (PMul let88!p let87!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let84!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let78!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let72!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let66!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let63!p))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let95!p) let92!p) let89!p) let86!p) let83!p) let80!p) let77!p) let74!p) let71!p) let68!p) let65!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let55!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let62!p () (Poly Int) (PMul let58!p let55!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let51!p) let49!p) let47!p) let45!p) let43!p) let41!p) let39!p) let37!p) let35!p) let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let30!p let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf32_sum_bit10 0)) ; native 0
(assert (< fresh_pf32_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf31_sum_bit9 0)) ; native 2
(assert (< fresh_pf31_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf30_sum_bit8 0)) ; native 4
(assert (< fresh_pf30_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf29_sum_bit7 0)) ; native 6
(assert (< fresh_pf29_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf28_sum_bit6 0)) ; native 8
(assert (< fresh_pf28_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf27_sum_bit5 0)) ; native 10
(assert (< fresh_pf27_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf26_sum_bit4 0)) ; native 12
(assert (< fresh_pf26_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf25_sum_bit3 0)) ; native 14
(assert (< fresh_pf25_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf24_sum_bit2 0)) ; native 16
(assert (< fresh_pf24_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf23_sum_bit1 0)) ; native 18
(assert (< fresh_pf23_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf22_sum_bit0 0)) ; native 20
(assert (< fresh_pf22_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf10_sum_bit10 0)) ; native 22
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_sum_bit9 0)) ; native 24
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf8_sum_bit8 0)) ; native 26
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf7_sum_bit7 0)) ; native 28
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_sum_bit6 0)) ; native 30
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_sum_bit5 0)) ; native 32
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_sum_bit4 0)) ; native 34
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_sum_bit3 0)) ; native 36
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_sum_bit2 0)) ; native 38
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf1_sum_bit1 0)) ; native 40
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_sum_bit0 0)) ; native 42
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_uint 0)) ; native 44
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_uint 0)) ; native 46
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_uint 0)) ; native 48
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_uint 0)) ; native 50
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf43_sum_bit21 0)) ; native 52
(assert (< fresh_pf43_sum_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf42_sum_bit20 0)) ; native 54
(assert (< fresh_pf42_sum_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf41_sum_bit19 0)) ; native 56
(assert (< fresh_pf41_sum_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf40_sum_bit18 0)) ; native 58
(assert (< fresh_pf40_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf39_sum_bit17 0)) ; native 60
(assert (< fresh_pf39_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf38_sum_bit16 0)) ; native 62
(assert (< fresh_pf38_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf37_sum_bit15 0)) ; native 64
(assert (< fresh_pf37_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf36_sum_bit14 0)) ; native 66
(assert (< fresh_pf36_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf35_sum_bit13 0)) ; native 68
(assert (< fresh_pf35_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf34_sum_bit12 0)) ; native 70
(assert (< fresh_pf34_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf33_sum_bit11 0)) ; native 72
(assert (< fresh_pf33_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf21_sum_bit21 0)) ; native 74
(assert (< fresh_pf21_sum_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf20_sum_bit20 0)) ; native 76
(assert (< fresh_pf20_sum_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf19_sum_bit19 0)) ; native 78
(assert (< fresh_pf19_sum_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf18_sum_bit18 0)) ; native 80
(assert (< fresh_pf18_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf17_sum_bit17 0)) ; native 82
(assert (< fresh_pf17_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf16_sum_bit16 0)) ; native 84
(assert (< fresh_pf16_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf15_sum_bit15 0)) ; native 86
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf14_sum_bit14 0)) ; native 88
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf13_sum_bit13 0)) ; native 90
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf12_sum_bit12 0)) ; native 92
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf11_sum_bit11 0)) ; native 94
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert let211) ; native 96
(assert let209) ; native 97
(assert let207) ; native 98
(assert let205) ; native 99
(assert let203) ; native 100
(assert let201) ; native 101
(assert let199) ; native 102
(assert let197) ; native 103
(assert let195) ; native 104
(assert let193) ; native 105
(assert let191) ; native 106
(assert let189) ; native 107
(assert let187) ; native 108
(assert let185) ; native 109
(assert let183) ; native 110
(assert let181) ; native 111
(assert let179) ; native 112
(assert let177) ; native 113
(assert let175) ; native 114
(assert let173) ; native 115
(assert let171) ; native 116
(assert let169) ; native 117
(assert let167) ; native 118
(assert let141) ; native 119
(assert let139) ; native 120
(assert let137) ; native 121
(assert let135) ; native 122
(assert let133) ; native 123
(assert let131) ; native 124
(assert let129) ; native 125
(assert let127) ; native 126
(assert let125) ; native 127
(assert let123) ; native 128
(assert let121) ; native 129
(assert let119) ; native 130
(assert let117) ; native 131
(assert let115) ; native 132
(assert let113) ; native 133
(assert let111) ; native 134
(assert let109) ; native 135
(assert let107) ; native 136
(assert let105) ; native 137
(assert let103) ; native 138
(assert let101) ; native 139
(assert let99) ; native 140
(assert let97) ; native 141
(assert let60) ; native 142
(assert let57) ; native 143
(assert (not let54)) ; native 144
; algebraic part
(assert (eqmodP1 let210!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let208!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let206!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let204!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let202!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let200!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let198!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let196!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let194!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let192!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let190!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let188!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let186!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let184!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let182!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let180!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let178!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let176!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let174!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let172!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let170!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let168!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let166!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let140!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let138!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let136!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let134!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let132!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let130!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let128!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let126!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let124!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let122!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let120!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let118!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let116!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let114!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let112!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let110!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let108!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let106!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let104!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let102!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let100!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let98!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let96!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (not (eqmodP1 let53!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 144
(check-sat)
(exit)
