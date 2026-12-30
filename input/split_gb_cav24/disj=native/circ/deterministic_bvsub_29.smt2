; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_29.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 64/64/64/64 disj 0/0/0/0 neg 1/1/1/1 other 128/0/128/0; selectors 0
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
(declare-fun fresh_pf58_sub_bit28 () Int)
(declare-fun fresh_pf57_sub_bit27 () Int)
(declare-fun fresh_pf56_sub_bit26 () Int)
(declare-fun fresh_pf55_sub_bit25 () Int)
(declare-fun fresh_pf54_sub_bit24 () Int)
(declare-fun fresh_pf53_sub_bit23 () Int)
(declare-fun fresh_pf52_sub_bit22 () Int)
(declare-fun fresh_pf51_sub_bit21 () Int)
(declare-fun fresh_pf50_sub_bit20 () Int)
(declare-fun fresh_pf49_sub_bit19 () Int)
(declare-fun fresh_pf48_sub_bit18 () Int)
(declare-fun fresh_pf47_sub_bit17 () Int)
(declare-fun fresh_pf46_sub_bit16 () Int)
(declare-fun fresh_pf45_sub_bit15 () Int)
(declare-fun fresh_pf44_sub_bit14 () Int)
(declare-fun fresh_pf43_sub_bit13 () Int)
(declare-fun fresh_pf42_sub_bit12 () Int)
(declare-fun fresh_pf41_sub_bit11 () Int)
(declare-fun fresh_pf40_sub_bit10 () Int)
(declare-fun fresh_pf39_sub_bit9 () Int)
(declare-fun fresh_pf38_sub_bit8 () Int)
(declare-fun fresh_pf37_sub_bit7 () Int)
(declare-fun fresh_pf36_sub_bit6 () Int)
(declare-fun fresh_pf35_sub_bit5 () Int)
(declare-fun fresh_pf34_sub_bit4 () Int)
(declare-fun fresh_pf33_sub_bit3 () Int)
(declare-fun fresh_pf32_sub_bit2 () Int)
(declare-fun fresh_pf31_sub_bit1 () Int)
(declare-fun fresh_pf30_sub_bit0 () Int)
(declare-fun fresh_pf28_sub_bit28 () Int)
(declare-fun fresh_pf27_sub_bit27 () Int)
(declare-fun fresh_pf26_sub_bit26 () Int)
(declare-fun fresh_pf25_sub_bit25 () Int)
(declare-fun fresh_pf24_sub_bit24 () Int)
(declare-fun fresh_pf23_sub_bit23 () Int)
(declare-fun fresh_pf22_sub_bit22 () Int)
(declare-fun fresh_pf21_sub_bit21 () Int)
(declare-fun fresh_pf20_sub_bit20 () Int)
(declare-fun fresh_pf19_sub_bit19 () Int)
(declare-fun fresh_pf18_sub_bit18 () Int)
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
(declare-fun fresh_pf59_sub_bit29 () Int)
(declare-fun fresh_pf29_sub_bit29 () Int)
(define-fun let0 () Int 268435456)
(define-fun let1 () Int fresh_pf58_sub_bit28)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 134217728)
(define-fun let4 () Int fresh_pf57_sub_bit27)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 67108864)
(define-fun let7 () Int fresh_pf56_sub_bit26)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 33554432)
(define-fun let10 () Int fresh_pf55_sub_bit25)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 16777216)
(define-fun let13 () Int fresh_pf54_sub_bit24)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 8388608)
(define-fun let16 () Int fresh_pf53_sub_bit23)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 4194304)
(define-fun let19 () Int fresh_pf52_sub_bit22)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 2097152)
(define-fun let22 () Int fresh_pf51_sub_bit21)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 1048576)
(define-fun let25 () Int fresh_pf50_sub_bit20)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 524288)
(define-fun let28 () Int fresh_pf49_sub_bit19)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 262144)
(define-fun let31 () Int fresh_pf48_sub_bit18)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int 131072)
(define-fun let34 () Int fresh_pf47_sub_bit17)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Int 65536)
(define-fun let37 () Int fresh_pf46_sub_bit16)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int 32768)
(define-fun let40 () Int fresh_pf45_sub_bit15)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Int 16384)
(define-fun let43 () Int fresh_pf44_sub_bit14)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int 8192)
(define-fun let46 () Int fresh_pf43_sub_bit13)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int 4096)
(define-fun let49 () Int fresh_pf42_sub_bit12)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int 2048)
(define-fun let52 () Int fresh_pf41_sub_bit11)
(define-fun let53 () Int (* let52 let51))
(define-fun let54 () Int 1024)
(define-fun let55 () Int fresh_pf40_sub_bit10)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Int 512)
(define-fun let58 () Int fresh_pf39_sub_bit9)
(define-fun let59 () Int (* let58 let57))
(define-fun let60 () Int 256)
(define-fun let61 () Int fresh_pf38_sub_bit8)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Int 128)
(define-fun let64 () Int fresh_pf37_sub_bit7)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Int 64)
(define-fun let67 () Int fresh_pf36_sub_bit6)
(define-fun let68 () Int (* let67 let66))
(define-fun let69 () Int 32)
(define-fun let70 () Int fresh_pf35_sub_bit5)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Int 16)
(define-fun let73 () Int fresh_pf34_sub_bit4)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Int 8)
(define-fun let76 () Int fresh_pf33_sub_bit3)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int 4)
(define-fun let79 () Int fresh_pf32_sub_bit2)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Int 2)
(define-fun let82 () Int fresh_pf31_sub_bit1)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int fresh_pf30_sub_bit0)
(define-fun let85 () Int (+ let84 let83 let80 let77 let74 let71 let68 let65 let62 let59 let56 let53 let50 let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let86 () Int fresh_pf28_sub_bit28)
(define-fun let87 () Int (* let86 let0))
(define-fun let88 () Int fresh_pf27_sub_bit27)
(define-fun let89 () Int (* let88 let3))
(define-fun let90 () Int fresh_pf26_sub_bit26)
(define-fun let91 () Int (* let90 let6))
(define-fun let92 () Int fresh_pf25_sub_bit25)
(define-fun let93 () Int (* let92 let9))
(define-fun let94 () Int fresh_pf24_sub_bit24)
(define-fun let95 () Int (* let94 let12))
(define-fun let96 () Int fresh_pf23_sub_bit23)
(define-fun let97 () Int (* let96 let15))
(define-fun let98 () Int fresh_pf22_sub_bit22)
(define-fun let99 () Int (* let98 let18))
(define-fun let100 () Int fresh_pf21_sub_bit21)
(define-fun let101 () Int (* let100 let21))
(define-fun let102 () Int fresh_pf20_sub_bit20)
(define-fun let103 () Int (* let102 let24))
(define-fun let104 () Int fresh_pf19_sub_bit19)
(define-fun let105 () Int (* let104 let27))
(define-fun let106 () Int fresh_pf18_sub_bit18)
(define-fun let107 () Int (* let106 let30))
(define-fun let108 () Int fresh_pf17_sub_bit17)
(define-fun let109 () Int (* let108 let33))
(define-fun let110 () Int fresh_pf16_sub_bit16)
(define-fun let111 () Int (* let110 let36))
(define-fun let112 () Int fresh_pf15_sub_bit15)
(define-fun let113 () Int (* let112 let39))
(define-fun let114 () Int fresh_pf14_sub_bit14)
(define-fun let115 () Int (* let114 let42))
(define-fun let116 () Int fresh_pf13_sub_bit13)
(define-fun let117 () Int (* let116 let45))
(define-fun let118 () Int fresh_pf12_sub_bit12)
(define-fun let119 () Int (* let118 let48))
(define-fun let120 () Int fresh_pf11_sub_bit11)
(define-fun let121 () Int (* let120 let51))
(define-fun let122 () Int fresh_pf10_sub_bit10)
(define-fun let123 () Int (* let122 let54))
(define-fun let124 () Int fresh_pf9_sub_bit9)
(define-fun let125 () Int (* let124 let57))
(define-fun let126 () Int fresh_pf8_sub_bit8)
(define-fun let127 () Int (* let126 let60))
(define-fun let128 () Int fresh_pf7_sub_bit7)
(define-fun let129 () Int (* let128 let63))
(define-fun let130 () Int fresh_pf6_sub_bit6)
(define-fun let131 () Int (* let130 let66))
(define-fun let132 () Int fresh_pf5_sub_bit5)
(define-fun let133 () Int (* let132 let69))
(define-fun let134 () Int fresh_pf4_sub_bit4)
(define-fun let135 () Int (* let134 let72))
(define-fun let136 () Int fresh_pf3_sub_bit3)
(define-fun let137 () Int (* let136 let75))
(define-fun let138 () Int fresh_pf2_sub_bit2)
(define-fun let139 () Int (* let138 let78))
(define-fun let140 () Int fresh_pf1_sub_bit1)
(define-fun let141 () Int (* let140 let81))
(define-fun let142 () Int fresh_pf0_sub_bit0)
(define-fun let143 () Int (+ let142 let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89 let87))
(define-fun let144 () Bool (= (mod (- let143 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int b_def_2_uint)
(define-fun let146 () Int b_def_1_uint)
(define-fun let147 () Bool (= (mod (- let146 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int a_def_2_uint)
(define-fun let149 () Int a_def_1_uint)
(define-fun let150 () Bool (= (mod (- let149 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (and let150 let147))
(define-fun let152 () Int 536870912)
(define-fun let153 () Int (- let145))
(define-fun let154 () Int (+ let148 let153 let152))
(define-fun let155 () Int fresh_pf59_sub_bit29)
(define-fun let156 () Int (* let155 let152))
(define-fun let157 () Int (+ let84 let83 let80 let77 let74 let71 let68 let65 let62 let59 let56 let53 let50 let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let156))
(define-fun let158 () Bool (= (mod (- let157 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let155 let155))
(define-fun let160 () Bool (= (mod (- let159 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let1 let1))
(define-fun let162 () Bool (= (mod (- let161 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let4 let4))
(define-fun let164 () Bool (= (mod (- let163 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let7 let7))
(define-fun let166 () Bool (= (mod (- let165 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let10 let10))
(define-fun let168 () Bool (= (mod (- let167 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let13 let13))
(define-fun let170 () Bool (= (mod (- let169 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let16 let16))
(define-fun let172 () Bool (= (mod (- let171 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let19 let19))
(define-fun let174 () Bool (= (mod (- let173 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let22 let22))
(define-fun let176 () Bool (= (mod (- let175 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let25 let25))
(define-fun let178 () Bool (= (mod (- let177 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let28 let28))
(define-fun let180 () Bool (= (mod (- let179 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let31 let31))
(define-fun let182 () Bool (= (mod (- let181 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let34 let34))
(define-fun let184 () Bool (= (mod (- let183 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let37 let37))
(define-fun let186 () Bool (= (mod (- let185 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let40 let40))
(define-fun let188 () Bool (= (mod (- let187 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let43 let43))
(define-fun let190 () Bool (= (mod (- let189 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let46 let46))
(define-fun let192 () Bool (= (mod (- let191 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let49 let49))
(define-fun let194 () Bool (= (mod (- let193 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let52 let52))
(define-fun let196 () Bool (= (mod (- let195 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let55 let55))
(define-fun let198 () Bool (= (mod (- let197 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let58 let58))
(define-fun let200 () Bool (= (mod (- let199 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let61 let61))
(define-fun let202 () Bool (= (mod (- let201 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let64 let64))
(define-fun let204 () Bool (= (mod (- let203 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let67 let67))
(define-fun let206 () Bool (= (mod (- let205 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let70 let70))
(define-fun let208 () Bool (= (mod (- let207 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let73 let73))
(define-fun let210 () Bool (= (mod (- let209 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let76 let76))
(define-fun let212 () Bool (= (mod (- let211 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let79 let79))
(define-fun let214 () Bool (= (mod (- let213 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let82 let82))
(define-fun let216 () Bool (= (mod (- let215 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let84 let84))
(define-fun let218 () Bool (= (mod (- let217 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Bool (and let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158))
(define-fun let220 () Int (- let146))
(define-fun let221 () Int (+ let149 let220 let152))
(define-fun let222 () Int fresh_pf29_sub_bit29)
(define-fun let223 () Int (* let222 let152))
(define-fun let224 () Int (+ let142 let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89 let87 let223))
(define-fun let225 () Bool (= (mod (- let224 let221) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let222 let222))
(define-fun let227 () Bool (= (mod (- let226 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let86 let86))
(define-fun let229 () Bool (= (mod (- let228 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Int (* let88 let88))
(define-fun let231 () Bool (= (mod (- let230 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (* let90 let90))
(define-fun let233 () Bool (= (mod (- let232 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Int (* let92 let92))
(define-fun let235 () Bool (= (mod (- let234 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int (* let94 let94))
(define-fun let237 () Bool (= (mod (- let236 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let96 let96))
(define-fun let239 () Bool (= (mod (- let238 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let98 let98))
(define-fun let241 () Bool (= (mod (- let240 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let100 let100))
(define-fun let243 () Bool (= (mod (- let242 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int (* let102 let102))
(define-fun let245 () Bool (= (mod (- let244 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let104 let104))
(define-fun let247 () Bool (= (mod (- let246 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let106 let106))
(define-fun let249 () Bool (= (mod (- let248 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let108 let108))
(define-fun let251 () Bool (= (mod (- let250 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let110 let110))
(define-fun let253 () Bool (= (mod (- let252 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let112 let112))
(define-fun let255 () Bool (= (mod (- let254 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let114 let114))
(define-fun let257 () Bool (= (mod (- let256 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let116 let116))
(define-fun let259 () Bool (= (mod (- let258 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let118 let118))
(define-fun let261 () Bool (= (mod (- let260 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let120 let120))
(define-fun let263 () Bool (= (mod (- let262 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let122 let122))
(define-fun let265 () Bool (= (mod (- let264 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let124 let124))
(define-fun let267 () Bool (= (mod (- let266 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let126 let126))
(define-fun let269 () Bool (= (mod (- let268 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let128 let128))
(define-fun let271 () Bool (= (mod (- let270 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let130 let130))
(define-fun let273 () Bool (= (mod (- let272 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let132 let132))
(define-fun let275 () Bool (= (mod (- let274 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let134 let134))
(define-fun let277 () Bool (= (mod (- let276 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let136 let136))
(define-fun let279 () Bool (= (mod (- let278 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let138 let138))
(define-fun let281 () Bool (= (mod (- let280 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let140 let140))
(define-fun let283 () Bool (= (mod (- let282 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let142 let142))
(define-fun let285 () Bool (= (mod (- let284 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Bool (and let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227 let225))
(define-fun let287 () Bool (and let286 let219 let151))
(define-fun let288 () Bool (=> let287 let144))
(define-fun let289 () Bool (not let288))
(define-fun let142!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let284!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let282!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let280!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let278!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let276!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let274!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let272!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let270!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let268!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let266!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let264!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let262!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let260!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let258!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let256!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let254!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf16_sub_bit16))
(define-fun let252!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf17_sub_bit17))
(define-fun let250!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf18_sub_bit18))
(define-fun let248!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf19_sub_bit19))
(define-fun let246!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf20_sub_bit20))
(define-fun let244!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf21_sub_bit21))
(define-fun let242!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf22_sub_bit22))
(define-fun let240!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf23_sub_bit23))
(define-fun let238!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf24_sub_bit24))
(define-fun let236!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf25_sub_bit25))
(define-fun let234!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf26_sub_bit26))
(define-fun let232!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let88!p () (Poly Int) (PConst fresh_pf27_sub_bit27))
(define-fun let230!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf28_sub_bit28))
(define-fun let228!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf29_sub_bit29))
(define-fun let226!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let81!p () (Poly Int) (PConst 2))
(define-fun let141!p () (Poly Int) (PMul let140!p let81!p))
(define-fun let78!p () (Poly Int) (PConst 4))
(define-fun let139!p () (Poly Int) (PMul let138!p let78!p))
(define-fun let75!p () (Poly Int) (PConst 8))
(define-fun let137!p () (Poly Int) (PMul let136!p let75!p))
(define-fun let72!p () (Poly Int) (PConst 16))
(define-fun let135!p () (Poly Int) (PMul let134!p let72!p))
(define-fun let69!p () (Poly Int) (PConst 32))
(define-fun let133!p () (Poly Int) (PMul let132!p let69!p))
(define-fun let66!p () (Poly Int) (PConst 64))
(define-fun let131!p () (Poly Int) (PMul let130!p let66!p))
(define-fun let63!p () (Poly Int) (PConst 128))
(define-fun let129!p () (Poly Int) (PMul let128!p let63!p))
(define-fun let60!p () (Poly Int) (PConst 256))
(define-fun let127!p () (Poly Int) (PMul let126!p let60!p))
(define-fun let57!p () (Poly Int) (PConst 512))
(define-fun let125!p () (Poly Int) (PMul let124!p let57!p))
(define-fun let54!p () (Poly Int) (PConst 1024))
(define-fun let123!p () (Poly Int) (PMul let122!p let54!p))
(define-fun let51!p () (Poly Int) (PConst 2048))
(define-fun let121!p () (Poly Int) (PMul let120!p let51!p))
(define-fun let48!p () (Poly Int) (PConst 4096))
(define-fun let119!p () (Poly Int) (PMul let118!p let48!p))
(define-fun let45!p () (Poly Int) (PConst 8192))
(define-fun let117!p () (Poly Int) (PMul let116!p let45!p))
(define-fun let42!p () (Poly Int) (PConst 16384))
(define-fun let115!p () (Poly Int) (PMul let114!p let42!p))
(define-fun let39!p () (Poly Int) (PConst 32768))
(define-fun let113!p () (Poly Int) (PMul let112!p let39!p))
(define-fun let36!p () (Poly Int) (PConst 65536))
(define-fun let111!p () (Poly Int) (PMul let110!p let36!p))
(define-fun let33!p () (Poly Int) (PConst 131072))
(define-fun let109!p () (Poly Int) (PMul let108!p let33!p))
(define-fun let30!p () (Poly Int) (PConst 262144))
(define-fun let107!p () (Poly Int) (PMul let106!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 524288))
(define-fun let105!p () (Poly Int) (PMul let104!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 1048576))
(define-fun let103!p () (Poly Int) (PMul let102!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 2097152))
(define-fun let101!p () (Poly Int) (PMul let100!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 4194304))
(define-fun let99!p () (Poly Int) (PMul let98!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 8388608))
(define-fun let97!p () (Poly Int) (PMul let96!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 16777216))
(define-fun let95!p () (Poly Int) (PMul let94!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 33554432))
(define-fun let93!p () (Poly Int) (PMul let92!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 67108864))
(define-fun let91!p () (Poly Int) (PMul let90!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 134217728))
(define-fun let89!p () (Poly Int) (PMul let88!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 268435456))
(define-fun let87!p () (Poly Int) (PMul let86!p let0!p))
(define-fun let152!p () (Poly Int) (PConst 536870912))
(define-fun let223!p () (Poly Int) (PMul let222!p let152!p))
(define-fun let224!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let142!p let141!p) let139!p) let137!p) let135!p) let133!p) let131!p) let129!p) let127!p) let125!p) let123!p) let121!p) let119!p) let117!p) let115!p) let113!p) let111!p) let109!p) let107!p) let105!p) let103!p) let101!p) let99!p) let97!p) let95!p) let93!p) let91!p) let89!p) let87!p) let223!p))
(define-fun let149!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let146!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let220!p () (Poly Int) (PNeg let146!p))
(define-fun let221!p () (Poly Int) (PAdd (PAdd let149!p let220!p) let152!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf30_sub_bit0))
(define-fun let217!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf31_sub_bit1))
(define-fun let215!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf32_sub_bit2))
(define-fun let213!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf33_sub_bit3))
(define-fun let211!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf34_sub_bit4))
(define-fun let209!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf35_sub_bit5))
(define-fun let207!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf36_sub_bit6))
(define-fun let205!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf37_sub_bit7))
(define-fun let203!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf38_sub_bit8))
(define-fun let201!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf39_sub_bit9))
(define-fun let199!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf40_sub_bit10))
(define-fun let197!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf41_sub_bit11))
(define-fun let195!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf42_sub_bit12))
(define-fun let193!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf43_sub_bit13))
(define-fun let191!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf44_sub_bit14))
(define-fun let189!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf45_sub_bit15))
(define-fun let187!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf46_sub_bit16))
(define-fun let185!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf47_sub_bit17))
(define-fun let183!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf48_sub_bit18))
(define-fun let181!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf49_sub_bit19))
(define-fun let179!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf50_sub_bit20))
(define-fun let177!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf51_sub_bit21))
(define-fun let175!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf52_sub_bit22))
(define-fun let173!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf53_sub_bit23))
(define-fun let171!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf54_sub_bit24))
(define-fun let169!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf55_sub_bit25))
(define-fun let167!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf56_sub_bit26))
(define-fun let165!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf57_sub_bit27))
(define-fun let163!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf58_sub_bit28))
(define-fun let161!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf59_sub_bit29))
(define-fun let159!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let78!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let72!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let66!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let63!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let60!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let57!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let51!p))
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
(define-fun let156!p () (Poly Int) (PMul let155!p let152!p))
(define-fun let157!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let84!p let83!p) let80!p) let77!p) let74!p) let71!p) let68!p) let65!p) let62!p) let59!p) let56!p) let53!p) let50!p) let47!p) let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let156!p))
(define-fun let148!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let145!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let153!p () (Poly Int) (PNeg let145!p))
(define-fun let154!p () (Poly Int) (PAdd (PAdd let148!p let153!p) let152!p))
(define-fun let143!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let142!p let141!p) let139!p) let137!p) let135!p) let133!p) let131!p) let129!p) let127!p) let125!p) let123!p) let121!p) let119!p) let117!p) let115!p) let113!p) let111!p) let109!p) let107!p) let105!p) let103!p) let101!p) let99!p) let97!p) let95!p) let93!p) let91!p) let89!p) let87!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let84!p let83!p) let80!p) let77!p) let74!p) let71!p) let68!p) let65!p) let62!p) let59!p) let56!p) let53!p) let50!p) let47!p) let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf58_sub_bit28 0)) ; native 0
(assert (< fresh_pf58_sub_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf57_sub_bit27 0)) ; native 2
(assert (< fresh_pf57_sub_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf56_sub_bit26 0)) ; native 4
(assert (< fresh_pf56_sub_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf55_sub_bit25 0)) ; native 6
(assert (< fresh_pf55_sub_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf54_sub_bit24 0)) ; native 8
(assert (< fresh_pf54_sub_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf53_sub_bit23 0)) ; native 10
(assert (< fresh_pf53_sub_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf52_sub_bit22 0)) ; native 12
(assert (< fresh_pf52_sub_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf51_sub_bit21 0)) ; native 14
(assert (< fresh_pf51_sub_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf50_sub_bit20 0)) ; native 16
(assert (< fresh_pf50_sub_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf49_sub_bit19 0)) ; native 18
(assert (< fresh_pf49_sub_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf48_sub_bit18 0)) ; native 20
(assert (< fresh_pf48_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf47_sub_bit17 0)) ; native 22
(assert (< fresh_pf47_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf46_sub_bit16 0)) ; native 24
(assert (< fresh_pf46_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf45_sub_bit15 0)) ; native 26
(assert (< fresh_pf45_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf44_sub_bit14 0)) ; native 28
(assert (< fresh_pf44_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf43_sub_bit13 0)) ; native 30
(assert (< fresh_pf43_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf42_sub_bit12 0)) ; native 32
(assert (< fresh_pf42_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf41_sub_bit11 0)) ; native 34
(assert (< fresh_pf41_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf40_sub_bit10 0)) ; native 36
(assert (< fresh_pf40_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf39_sub_bit9 0)) ; native 38
(assert (< fresh_pf39_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf38_sub_bit8 0)) ; native 40
(assert (< fresh_pf38_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf37_sub_bit7 0)) ; native 42
(assert (< fresh_pf37_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf36_sub_bit6 0)) ; native 44
(assert (< fresh_pf36_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf35_sub_bit5 0)) ; native 46
(assert (< fresh_pf35_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf34_sub_bit4 0)) ; native 48
(assert (< fresh_pf34_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf33_sub_bit3 0)) ; native 50
(assert (< fresh_pf33_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf32_sub_bit2 0)) ; native 52
(assert (< fresh_pf32_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf31_sub_bit1 0)) ; native 54
(assert (< fresh_pf31_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf30_sub_bit0 0)) ; native 56
(assert (< fresh_pf30_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf28_sub_bit28 0)) ; native 58
(assert (< fresh_pf28_sub_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf27_sub_bit27 0)) ; native 60
(assert (< fresh_pf27_sub_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf26_sub_bit26 0)) ; native 62
(assert (< fresh_pf26_sub_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf25_sub_bit25 0)) ; native 64
(assert (< fresh_pf25_sub_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf24_sub_bit24 0)) ; native 66
(assert (< fresh_pf24_sub_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf23_sub_bit23 0)) ; native 68
(assert (< fresh_pf23_sub_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf22_sub_bit22 0)) ; native 70
(assert (< fresh_pf22_sub_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf21_sub_bit21 0)) ; native 72
(assert (< fresh_pf21_sub_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf20_sub_bit20 0)) ; native 74
(assert (< fresh_pf20_sub_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf19_sub_bit19 0)) ; native 76
(assert (< fresh_pf19_sub_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf18_sub_bit18 0)) ; native 78
(assert (< fresh_pf18_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf17_sub_bit17 0)) ; native 80
(assert (< fresh_pf17_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf16_sub_bit16 0)) ; native 82
(assert (< fresh_pf16_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf15_sub_bit15 0)) ; native 84
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf14_sub_bit14 0)) ; native 86
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf13_sub_bit13 0)) ; native 88
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf12_sub_bit12 0)) ; native 90
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf11_sub_bit11 0)) ; native 92
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf10_sub_bit10 0)) ; native 94
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf9_sub_bit9 0)) ; native 96
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf8_sub_bit8 0)) ; native 98
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf7_sub_bit7 0)) ; native 100
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf6_sub_bit6 0)) ; native 102
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf5_sub_bit5 0)) ; native 104
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf4_sub_bit4 0)) ; native 106
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf3_sub_bit3 0)) ; native 108
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf2_sub_bit2 0)) ; native 110
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf1_sub_bit1 0)) ; native 112
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf0_sub_bit0 0)) ; native 114
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= b_def_2_uint 0)) ; native 116
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= b_def_1_uint 0)) ; native 118
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= a_def_2_uint 0)) ; native 120
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= a_def_1_uint 0)) ; native 122
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf59_sub_bit29 0)) ; native 124
(assert (< fresh_pf59_sub_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf29_sub_bit29 0)) ; native 126
(assert (< fresh_pf29_sub_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert let285) ; native 128
(assert let283) ; native 129
(assert let281) ; native 130
(assert let279) ; native 131
(assert let277) ; native 132
(assert let275) ; native 133
(assert let273) ; native 134
(assert let271) ; native 135
(assert let269) ; native 136
(assert let267) ; native 137
(assert let265) ; native 138
(assert let263) ; native 139
(assert let261) ; native 140
(assert let259) ; native 141
(assert let257) ; native 142
(assert let255) ; native 143
(assert let253) ; native 144
(assert let251) ; native 145
(assert let249) ; native 146
(assert let247) ; native 147
(assert let245) ; native 148
(assert let243) ; native 149
(assert let241) ; native 150
(assert let239) ; native 151
(assert let237) ; native 152
(assert let235) ; native 153
(assert let233) ; native 154
(assert let231) ; native 155
(assert let229) ; native 156
(assert let227) ; native 157
(assert let225) ; native 158
(assert let218) ; native 159
(assert let216) ; native 160
(assert let214) ; native 161
(assert let212) ; native 162
(assert let210) ; native 163
(assert let208) ; native 164
(assert let206) ; native 165
(assert let204) ; native 166
(assert let202) ; native 167
(assert let200) ; native 168
(assert let198) ; native 169
(assert let196) ; native 170
(assert let194) ; native 171
(assert let192) ; native 172
(assert let190) ; native 173
(assert let188) ; native 174
(assert let186) ; native 175
(assert let184) ; native 176
(assert let182) ; native 177
(assert let180) ; native 178
(assert let178) ; native 179
(assert let176) ; native 180
(assert let174) ; native 181
(assert let172) ; native 182
(assert let170) ; native 183
(assert let168) ; native 184
(assert let166) ; native 185
(assert let164) ; native 186
(assert let162) ; native 187
(assert let160) ; native 188
(assert let158) ; native 189
(assert let150) ; native 190
(assert let147) ; native 191
(assert (not let144)) ; native 192
; algebraic part
(assert (eqmodP1 let284!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let282!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let280!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let278!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let276!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let274!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let272!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let270!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let268!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let266!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let264!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let262!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let260!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let258!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let256!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let254!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let252!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let250!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let248!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let246!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let244!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let242!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let240!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let238!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let236!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let234!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let232!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let230!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let228!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let226!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let224!p let221!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let217!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let215!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let213!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let211!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let209!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let207!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let205!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let203!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let201!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let199!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let197!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let195!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let193!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let191!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let189!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let187!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let185!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let183!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let181!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let179!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let177!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let175!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let173!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let171!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let169!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let167!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let165!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let163!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let161!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let159!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let157!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let149!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let146!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (not (eqmodP1 let143!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 192
(check-sat)
(exit)
