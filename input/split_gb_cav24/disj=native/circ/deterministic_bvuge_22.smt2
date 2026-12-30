; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_22.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 50/50/50/50 disj 0/0/0/0 neg 1/1/1/1 other 100/0/100/0; selectors 0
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
(declare-fun fresh_pf45_cmp_bit22 () Int)
(declare-fun fresh_pf22_cmp_bit22 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf44_cmp_bit21 () Int)
(declare-fun fresh_pf43_cmp_bit20 () Int)
(declare-fun fresh_pf42_cmp_bit19 () Int)
(declare-fun fresh_pf41_cmp_bit18 () Int)
(declare-fun fresh_pf40_cmp_bit17 () Int)
(declare-fun fresh_pf39_cmp_bit16 () Int)
(declare-fun fresh_pf38_cmp_bit15 () Int)
(declare-fun fresh_pf37_cmp_bit14 () Int)
(declare-fun fresh_pf36_cmp_bit13 () Int)
(declare-fun fresh_pf35_cmp_bit12 () Int)
(declare-fun fresh_pf34_cmp_bit11 () Int)
(declare-fun fresh_pf33_cmp_bit10 () Int)
(declare-fun fresh_pf32_cmp_bit9 () Int)
(declare-fun fresh_pf31_cmp_bit8 () Int)
(declare-fun fresh_pf30_cmp_bit7 () Int)
(declare-fun fresh_pf29_cmp_bit6 () Int)
(declare-fun fresh_pf28_cmp_bit5 () Int)
(declare-fun fresh_pf27_cmp_bit4 () Int)
(declare-fun fresh_pf26_cmp_bit3 () Int)
(declare-fun fresh_pf25_cmp_bit2 () Int)
(declare-fun fresh_pf24_cmp_bit1 () Int)
(declare-fun fresh_pf23_cmp_bit0 () Int)
(declare-fun fresh_pf21_cmp_bit21 () Int)
(declare-fun fresh_pf20_cmp_bit20 () Int)
(declare-fun fresh_pf19_cmp_bit19 () Int)
(declare-fun fresh_pf18_cmp_bit18 () Int)
(declare-fun fresh_pf17_cmp_bit17 () Int)
(declare-fun fresh_pf16_cmp_bit16 () Int)
(declare-fun fresh_pf15_cmp_bit15 () Int)
(declare-fun fresh_pf14_cmp_bit14 () Int)
(declare-fun fresh_pf13_cmp_bit13 () Int)
(declare-fun fresh_pf12_cmp_bit12 () Int)
(declare-fun fresh_pf11_cmp_bit11 () Int)
(declare-fun fresh_pf10_cmp_bit10 () Int)
(declare-fun fresh_pf9_cmp_bit9 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf45_cmp_bit22)
(define-fun let1 () Int fresh_pf22_cmp_bit22)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 4194304)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 2097152)
(define-fun let15 () Int fresh_pf44_cmp_bit21)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 1048576)
(define-fun let18 () Int fresh_pf43_cmp_bit20)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 524288)
(define-fun let21 () Int fresh_pf42_cmp_bit19)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 262144)
(define-fun let24 () Int fresh_pf41_cmp_bit18)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 131072)
(define-fun let27 () Int fresh_pf40_cmp_bit17)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 65536)
(define-fun let30 () Int fresh_pf39_cmp_bit16)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 32768)
(define-fun let33 () Int fresh_pf38_cmp_bit15)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 16384)
(define-fun let36 () Int fresh_pf37_cmp_bit14)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int 8192)
(define-fun let39 () Int fresh_pf36_cmp_bit13)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int 4096)
(define-fun let42 () Int fresh_pf35_cmp_bit12)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Int 2048)
(define-fun let45 () Int fresh_pf34_cmp_bit11)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int 1024)
(define-fun let48 () Int fresh_pf33_cmp_bit10)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Int 512)
(define-fun let51 () Int fresh_pf32_cmp_bit9)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Int 256)
(define-fun let54 () Int fresh_pf31_cmp_bit8)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Int 128)
(define-fun let57 () Int fresh_pf30_cmp_bit7)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Int 64)
(define-fun let60 () Int fresh_pf29_cmp_bit6)
(define-fun let61 () Int (* let60 let59))
(define-fun let62 () Int 32)
(define-fun let63 () Int fresh_pf28_cmp_bit5)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Int 16)
(define-fun let66 () Int fresh_pf27_cmp_bit4)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Int 8)
(define-fun let69 () Int fresh_pf26_cmp_bit3)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Int 4)
(define-fun let72 () Int fresh_pf25_cmp_bit2)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int 2)
(define-fun let75 () Int fresh_pf24_cmp_bit1)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Int fresh_pf23_cmp_bit0)
(define-fun let78 () Int (+ let77 let76 let73 let70 let67 let64 let61 let58 let55 let52 let49 let46 let43 let40 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let79 () Bool (= (mod (- let78 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let0 let0))
(define-fun let81 () Bool (= (mod (- let80 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let15 let15))
(define-fun let83 () Bool (= (mod (- let82 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let18 let18))
(define-fun let85 () Bool (= (mod (- let84 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let21 let21))
(define-fun let87 () Bool (= (mod (- let86 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let24 let24))
(define-fun let89 () Bool (= (mod (- let88 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let27 let27))
(define-fun let91 () Bool (= (mod (- let90 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let30 let30))
(define-fun let93 () Bool (= (mod (- let92 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let33 let33))
(define-fun let95 () Bool (= (mod (- let94 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let36 let36))
(define-fun let97 () Bool (= (mod (- let96 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let39 let39))
(define-fun let99 () Bool (= (mod (- let98 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let42 let42))
(define-fun let101 () Bool (= (mod (- let100 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let45 let45))
(define-fun let103 () Bool (= (mod (- let102 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let48 let48))
(define-fun let105 () Bool (= (mod (- let104 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let51 let51))
(define-fun let107 () Bool (= (mod (- let106 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let54 let54))
(define-fun let109 () Bool (= (mod (- let108 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let57 let57))
(define-fun let111 () Bool (= (mod (- let110 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let60 let60))
(define-fun let113 () Bool (= (mod (- let112 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let63 let63))
(define-fun let115 () Bool (= (mod (- let114 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let66 let66))
(define-fun let117 () Bool (= (mod (- let116 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let69 let69))
(define-fun let119 () Bool (= (mod (- let118 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let72 let72))
(define-fun let121 () Bool (= (mod (- let120 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let75 let75))
(define-fun let123 () Bool (= (mod (- let122 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let77 let77))
(define-fun let125 () Bool (= (mod (- let124 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Bool (and let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83 let81 let79))
(define-fun let127 () Int (- let4))
(define-fun let128 () Int (+ let7 let127 let10))
(define-fun let129 () Int (* let1 let10))
(define-fun let130 () Int fresh_pf21_cmp_bit21)
(define-fun let131 () Int (* let130 let14))
(define-fun let132 () Int fresh_pf20_cmp_bit20)
(define-fun let133 () Int (* let132 let17))
(define-fun let134 () Int fresh_pf19_cmp_bit19)
(define-fun let135 () Int (* let134 let20))
(define-fun let136 () Int fresh_pf18_cmp_bit18)
(define-fun let137 () Int (* let136 let23))
(define-fun let138 () Int fresh_pf17_cmp_bit17)
(define-fun let139 () Int (* let138 let26))
(define-fun let140 () Int fresh_pf16_cmp_bit16)
(define-fun let141 () Int (* let140 let29))
(define-fun let142 () Int fresh_pf15_cmp_bit15)
(define-fun let143 () Int (* let142 let32))
(define-fun let144 () Int fresh_pf14_cmp_bit14)
(define-fun let145 () Int (* let144 let35))
(define-fun let146 () Int fresh_pf13_cmp_bit13)
(define-fun let147 () Int (* let146 let38))
(define-fun let148 () Int fresh_pf12_cmp_bit12)
(define-fun let149 () Int (* let148 let41))
(define-fun let150 () Int fresh_pf11_cmp_bit11)
(define-fun let151 () Int (* let150 let44))
(define-fun let152 () Int fresh_pf10_cmp_bit10)
(define-fun let153 () Int (* let152 let47))
(define-fun let154 () Int fresh_pf9_cmp_bit9)
(define-fun let155 () Int (* let154 let50))
(define-fun let156 () Int fresh_pf8_cmp_bit8)
(define-fun let157 () Int (* let156 let53))
(define-fun let158 () Int fresh_pf7_cmp_bit7)
(define-fun let159 () Int (* let158 let56))
(define-fun let160 () Int fresh_pf6_cmp_bit6)
(define-fun let161 () Int (* let160 let59))
(define-fun let162 () Int fresh_pf5_cmp_bit5)
(define-fun let163 () Int (* let162 let62))
(define-fun let164 () Int fresh_pf4_cmp_bit4)
(define-fun let165 () Int (* let164 let65))
(define-fun let166 () Int fresh_pf3_cmp_bit3)
(define-fun let167 () Int (* let166 let68))
(define-fun let168 () Int fresh_pf2_cmp_bit2)
(define-fun let169 () Int (* let168 let71))
(define-fun let170 () Int fresh_pf1_cmp_bit1)
(define-fun let171 () Int (* let170 let74))
(define-fun let172 () Int fresh_pf0_cmp_bit0)
(define-fun let173 () Int (+ let172 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137 let135 let133 let131 let129))
(define-fun let174 () Bool (= (mod (- let173 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let1 let1))
(define-fun let176 () Bool (= (mod (- let175 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let130 let130))
(define-fun let178 () Bool (= (mod (- let177 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let132 let132))
(define-fun let180 () Bool (= (mod (- let179 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let134 let134))
(define-fun let182 () Bool (= (mod (- let181 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let136 let136))
(define-fun let184 () Bool (= (mod (- let183 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let138 let138))
(define-fun let186 () Bool (= (mod (- let185 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let140 let140))
(define-fun let188 () Bool (= (mod (- let187 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let142 let142))
(define-fun let190 () Bool (= (mod (- let189 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let144 let144))
(define-fun let192 () Bool (= (mod (- let191 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let146 let146))
(define-fun let194 () Bool (= (mod (- let193 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let148 let148))
(define-fun let196 () Bool (= (mod (- let195 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let150 let150))
(define-fun let198 () Bool (= (mod (- let197 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let152 let152))
(define-fun let200 () Bool (= (mod (- let199 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let154 let154))
(define-fun let202 () Bool (= (mod (- let201 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let156 let156))
(define-fun let204 () Bool (= (mod (- let203 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let158 let158))
(define-fun let206 () Bool (= (mod (- let205 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let160 let160))
(define-fun let208 () Bool (= (mod (- let207 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let162 let162))
(define-fun let210 () Bool (= (mod (- let209 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let164 let164))
(define-fun let212 () Bool (= (mod (- let211 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let166 let166))
(define-fun let214 () Bool (= (mod (- let213 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let168 let168))
(define-fun let216 () Bool (= (mod (- let215 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let170 let170))
(define-fun let218 () Bool (= (mod (- let217 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let172 let172))
(define-fun let220 () Bool (= (mod (- let219 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Bool (and let220 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174))
(define-fun let222 () Bool (and let221 let126 let9))
(define-fun let223 () Bool (=> let222 let2))
(define-fun let224 () Bool (not let223))
(define-fun let172!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let219!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let217!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let215!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let213!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let211!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let209!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let207!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let205!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let203!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let201!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let152!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let199!p () (Poly Int) (PMul let152!p let152!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let197!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let195!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let193!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let191!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let189!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let187!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let185!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let183!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let181!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let179!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let177!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let175!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let74!p () (Poly Int) (PConst 2))
(define-fun let171!p () (Poly Int) (PMul let170!p let74!p))
(define-fun let71!p () (Poly Int) (PConst 4))
(define-fun let169!p () (Poly Int) (PMul let168!p let71!p))
(define-fun let68!p () (Poly Int) (PConst 8))
(define-fun let167!p () (Poly Int) (PMul let166!p let68!p))
(define-fun let65!p () (Poly Int) (PConst 16))
(define-fun let165!p () (Poly Int) (PMul let164!p let65!p))
(define-fun let62!p () (Poly Int) (PConst 32))
(define-fun let163!p () (Poly Int) (PMul let162!p let62!p))
(define-fun let59!p () (Poly Int) (PConst 64))
(define-fun let161!p () (Poly Int) (PMul let160!p let59!p))
(define-fun let56!p () (Poly Int) (PConst 128))
(define-fun let159!p () (Poly Int) (PMul let158!p let56!p))
(define-fun let53!p () (Poly Int) (PConst 256))
(define-fun let157!p () (Poly Int) (PMul let156!p let53!p))
(define-fun let50!p () (Poly Int) (PConst 512))
(define-fun let155!p () (Poly Int) (PMul let154!p let50!p))
(define-fun let47!p () (Poly Int) (PConst 1024))
(define-fun let153!p () (Poly Int) (PMul let152!p let47!p))
(define-fun let44!p () (Poly Int) (PConst 2048))
(define-fun let151!p () (Poly Int) (PMul let150!p let44!p))
(define-fun let41!p () (Poly Int) (PConst 4096))
(define-fun let149!p () (Poly Int) (PMul let148!p let41!p))
(define-fun let38!p () (Poly Int) (PConst 8192))
(define-fun let147!p () (Poly Int) (PMul let146!p let38!p))
(define-fun let35!p () (Poly Int) (PConst 16384))
(define-fun let145!p () (Poly Int) (PMul let144!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 32768))
(define-fun let143!p () (Poly Int) (PMul let142!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 65536))
(define-fun let141!p () (Poly Int) (PMul let140!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 131072))
(define-fun let139!p () (Poly Int) (PMul let138!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 262144))
(define-fun let137!p () (Poly Int) (PMul let136!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 524288))
(define-fun let135!p () (Poly Int) (PMul let134!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 1048576))
(define-fun let133!p () (Poly Int) (PMul let132!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 2097152))
(define-fun let131!p () (Poly Int) (PMul let130!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 4194304))
(define-fun let129!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let173!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let172!p let171!p) let169!p) let167!p) let165!p) let163!p) let161!p) let159!p) let157!p) let155!p) let153!p) let151!p) let149!p) let147!p) let145!p) let143!p) let141!p) let139!p) let137!p) let135!p) let133!p) let131!p) let129!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let127!p () (Poly Int) (PNeg let4!p))
(define-fun let128!p () (Poly Int) (PAdd (PAdd let7!p let127!p) let10!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf23_cmp_bit0))
(define-fun let124!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf24_cmp_bit1))
(define-fun let122!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf25_cmp_bit2))
(define-fun let120!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf26_cmp_bit3))
(define-fun let118!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf27_cmp_bit4))
(define-fun let116!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf28_cmp_bit5))
(define-fun let114!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf29_cmp_bit6))
(define-fun let112!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf30_cmp_bit7))
(define-fun let110!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf31_cmp_bit8))
(define-fun let108!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf32_cmp_bit9))
(define-fun let106!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf33_cmp_bit10))
(define-fun let104!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf34_cmp_bit11))
(define-fun let102!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf35_cmp_bit12))
(define-fun let100!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf36_cmp_bit13))
(define-fun let98!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf37_cmp_bit14))
(define-fun let96!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf38_cmp_bit15))
(define-fun let94!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf39_cmp_bit16))
(define-fun let92!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf40_cmp_bit17))
(define-fun let90!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf41_cmp_bit18))
(define-fun let88!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf42_cmp_bit19))
(define-fun let86!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf43_cmp_bit20))
(define-fun let84!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf44_cmp_bit21))
(define-fun let82!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf45_cmp_bit22))
(define-fun let80!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let74!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let71!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let65!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let59!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let56!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let53!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let50!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let47!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let44!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let77!p let76!p) let73!p) let70!p) let67!p) let64!p) let61!p) let58!p) let55!p) let52!p) let49!p) let46!p) let43!p) let40!p) let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf45_cmp_bit22 0)) ; native 0
(assert (< fresh_pf45_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 2
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf44_cmp_bit21 0)) ; native 12
(assert (< fresh_pf44_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf43_cmp_bit20 0)) ; native 14
(assert (< fresh_pf43_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf42_cmp_bit19 0)) ; native 16
(assert (< fresh_pf42_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf41_cmp_bit18 0)) ; native 18
(assert (< fresh_pf41_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf40_cmp_bit17 0)) ; native 20
(assert (< fresh_pf40_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf39_cmp_bit16 0)) ; native 22
(assert (< fresh_pf39_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf38_cmp_bit15 0)) ; native 24
(assert (< fresh_pf38_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf37_cmp_bit14 0)) ; native 26
(assert (< fresh_pf37_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf36_cmp_bit13 0)) ; native 28
(assert (< fresh_pf36_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf35_cmp_bit12 0)) ; native 30
(assert (< fresh_pf35_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf34_cmp_bit11 0)) ; native 32
(assert (< fresh_pf34_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf33_cmp_bit10 0)) ; native 34
(assert (< fresh_pf33_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf32_cmp_bit9 0)) ; native 36
(assert (< fresh_pf32_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf31_cmp_bit8 0)) ; native 38
(assert (< fresh_pf31_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf30_cmp_bit7 0)) ; native 40
(assert (< fresh_pf30_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf29_cmp_bit6 0)) ; native 42
(assert (< fresh_pf29_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf28_cmp_bit5 0)) ; native 44
(assert (< fresh_pf28_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf27_cmp_bit4 0)) ; native 46
(assert (< fresh_pf27_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf26_cmp_bit3 0)) ; native 48
(assert (< fresh_pf26_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf25_cmp_bit2 0)) ; native 50
(assert (< fresh_pf25_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf24_cmp_bit1 0)) ; native 52
(assert (< fresh_pf24_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf23_cmp_bit0 0)) ; native 54
(assert (< fresh_pf23_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 56
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 58
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 60
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 62
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 64
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 66
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 68
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 70
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 72
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 74
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 76
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 78
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 80
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 82
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 84
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 86
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 88
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 90
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 92
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 94
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 96
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 98
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert let220) ; native 100
(assert let218) ; native 101
(assert let216) ; native 102
(assert let214) ; native 103
(assert let212) ; native 104
(assert let210) ; native 105
(assert let208) ; native 106
(assert let206) ; native 107
(assert let204) ; native 108
(assert let202) ; native 109
(assert let200) ; native 110
(assert let198) ; native 111
(assert let196) ; native 112
(assert let194) ; native 113
(assert let192) ; native 114
(assert let190) ; native 115
(assert let188) ; native 116
(assert let186) ; native 117
(assert let184) ; native 118
(assert let182) ; native 119
(assert let180) ; native 120
(assert let178) ; native 121
(assert let176) ; native 122
(assert let174) ; native 123
(assert let125) ; native 124
(assert let123) ; native 125
(assert let121) ; native 126
(assert let119) ; native 127
(assert let117) ; native 128
(assert let115) ; native 129
(assert let113) ; native 130
(assert let111) ; native 131
(assert let109) ; native 132
(assert let107) ; native 133
(assert let105) ; native 134
(assert let103) ; native 135
(assert let101) ; native 136
(assert let99) ; native 137
(assert let97) ; native 138
(assert let95) ; native 139
(assert let93) ; native 140
(assert let91) ; native 141
(assert let89) ; native 142
(assert let87) ; native 143
(assert let85) ; native 144
(assert let83) ; native 145
(assert let81) ; native 146
(assert let79) ; native 147
(assert let8) ; native 148
(assert let5) ; native 149
(assert (not let2)) ; native 150
; algebraic part
(assert (eqmodP1 let219!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let217!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let215!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let213!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let211!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let209!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let207!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let205!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let203!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let201!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let199!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let197!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let195!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let193!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let191!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let189!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let187!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let185!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let183!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let181!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let179!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let177!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let175!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let173!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let124!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let122!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let120!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let118!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let116!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let114!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let112!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let110!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let108!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let106!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let104!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let102!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let100!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let98!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let96!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let94!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let92!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let90!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let88!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let86!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let84!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let82!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let80!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let78!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 150
(check-sat)
(exit)
