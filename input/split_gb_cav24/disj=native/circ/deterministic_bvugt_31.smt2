; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvugt_31.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 68/68/68/68 disj 0/0/0/0 neg 1/1/1/1 other 136/0/136/0; selectors 0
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
(declare-fun fresh_pf63_cmp_bit31 () Int)
(declare-fun fresh_pf31_cmp_bit31 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf62_cmp_bit30 () Int)
(declare-fun fresh_pf61_cmp_bit29 () Int)
(declare-fun fresh_pf60_cmp_bit28 () Int)
(declare-fun fresh_pf59_cmp_bit27 () Int)
(declare-fun fresh_pf58_cmp_bit26 () Int)
(declare-fun fresh_pf57_cmp_bit25 () Int)
(declare-fun fresh_pf56_cmp_bit24 () Int)
(declare-fun fresh_pf55_cmp_bit23 () Int)
(declare-fun fresh_pf54_cmp_bit22 () Int)
(declare-fun fresh_pf53_cmp_bit21 () Int)
(declare-fun fresh_pf52_cmp_bit20 () Int)
(declare-fun fresh_pf51_cmp_bit19 () Int)
(declare-fun fresh_pf50_cmp_bit18 () Int)
(declare-fun fresh_pf49_cmp_bit17 () Int)
(declare-fun fresh_pf48_cmp_bit16 () Int)
(declare-fun fresh_pf47_cmp_bit15 () Int)
(declare-fun fresh_pf46_cmp_bit14 () Int)
(declare-fun fresh_pf45_cmp_bit13 () Int)
(declare-fun fresh_pf44_cmp_bit12 () Int)
(declare-fun fresh_pf43_cmp_bit11 () Int)
(declare-fun fresh_pf42_cmp_bit10 () Int)
(declare-fun fresh_pf41_cmp_bit9 () Int)
(declare-fun fresh_pf40_cmp_bit8 () Int)
(declare-fun fresh_pf39_cmp_bit7 () Int)
(declare-fun fresh_pf38_cmp_bit6 () Int)
(declare-fun fresh_pf37_cmp_bit5 () Int)
(declare-fun fresh_pf36_cmp_bit4 () Int)
(declare-fun fresh_pf35_cmp_bit3 () Int)
(declare-fun fresh_pf34_cmp_bit2 () Int)
(declare-fun fresh_pf33_cmp_bit1 () Int)
(declare-fun fresh_pf32_cmp_bit0 () Int)
(declare-fun fresh_pf30_cmp_bit30 () Int)
(declare-fun fresh_pf29_cmp_bit29 () Int)
(declare-fun fresh_pf28_cmp_bit28 () Int)
(declare-fun fresh_pf27_cmp_bit27 () Int)
(declare-fun fresh_pf26_cmp_bit26 () Int)
(declare-fun fresh_pf25_cmp_bit25 () Int)
(declare-fun fresh_pf24_cmp_bit24 () Int)
(declare-fun fresh_pf23_cmp_bit23 () Int)
(declare-fun fresh_pf22_cmp_bit22 () Int)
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
(define-fun let0 () Int fresh_pf63_cmp_bit31)
(define-fun let1 () Int fresh_pf31_cmp_bit31)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 2147483647)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int 2147483648)
(define-fun let14 () Int (* let0 let13))
(define-fun let15 () Int 1073741824)
(define-fun let16 () Int fresh_pf62_cmp_bit30)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 536870912)
(define-fun let19 () Int fresh_pf61_cmp_bit29)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 268435456)
(define-fun let22 () Int fresh_pf60_cmp_bit28)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 134217728)
(define-fun let25 () Int fresh_pf59_cmp_bit27)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 67108864)
(define-fun let28 () Int fresh_pf58_cmp_bit26)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 33554432)
(define-fun let31 () Int fresh_pf57_cmp_bit25)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int 16777216)
(define-fun let34 () Int fresh_pf56_cmp_bit24)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Int 8388608)
(define-fun let37 () Int fresh_pf55_cmp_bit23)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int 4194304)
(define-fun let40 () Int fresh_pf54_cmp_bit22)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Int 2097152)
(define-fun let43 () Int fresh_pf53_cmp_bit21)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int 1048576)
(define-fun let46 () Int fresh_pf52_cmp_bit20)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int 524288)
(define-fun let49 () Int fresh_pf51_cmp_bit19)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int 262144)
(define-fun let52 () Int fresh_pf50_cmp_bit18)
(define-fun let53 () Int (* let52 let51))
(define-fun let54 () Int 131072)
(define-fun let55 () Int fresh_pf49_cmp_bit17)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Int 65536)
(define-fun let58 () Int fresh_pf48_cmp_bit16)
(define-fun let59 () Int (* let58 let57))
(define-fun let60 () Int 32768)
(define-fun let61 () Int fresh_pf47_cmp_bit15)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Int 16384)
(define-fun let64 () Int fresh_pf46_cmp_bit14)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Int 8192)
(define-fun let67 () Int fresh_pf45_cmp_bit13)
(define-fun let68 () Int (* let67 let66))
(define-fun let69 () Int 4096)
(define-fun let70 () Int fresh_pf44_cmp_bit12)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Int 2048)
(define-fun let73 () Int fresh_pf43_cmp_bit11)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Int 1024)
(define-fun let76 () Int fresh_pf42_cmp_bit10)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int 512)
(define-fun let79 () Int fresh_pf41_cmp_bit9)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Int 256)
(define-fun let82 () Int fresh_pf40_cmp_bit8)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int 128)
(define-fun let85 () Int fresh_pf39_cmp_bit7)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Int 64)
(define-fun let88 () Int fresh_pf38_cmp_bit6)
(define-fun let89 () Int (* let88 let87))
(define-fun let90 () Int 32)
(define-fun let91 () Int fresh_pf37_cmp_bit5)
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Int 16)
(define-fun let94 () Int fresh_pf36_cmp_bit4)
(define-fun let95 () Int (* let94 let93))
(define-fun let96 () Int 8)
(define-fun let97 () Int fresh_pf35_cmp_bit3)
(define-fun let98 () Int (* let97 let96))
(define-fun let99 () Int 4)
(define-fun let100 () Int fresh_pf34_cmp_bit2)
(define-fun let101 () Int (* let100 let99))
(define-fun let102 () Int 2)
(define-fun let103 () Int fresh_pf33_cmp_bit1)
(define-fun let104 () Int (* let103 let102))
(define-fun let105 () Int fresh_pf32_cmp_bit0)
(define-fun let106 () Int (+ let105 let104 let101 let98 let95 let92 let89 let86 let83 let80 let77 let74 let71 let68 let65 let62 let59 let56 let53 let50 let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14))
(define-fun let107 () Bool (= (mod (- let106 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let0 let0))
(define-fun let109 () Bool (= (mod (- let108 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let16 let16))
(define-fun let111 () Bool (= (mod (- let110 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let19 let19))
(define-fun let113 () Bool (= (mod (- let112 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let22 let22))
(define-fun let115 () Bool (= (mod (- let114 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let25 let25))
(define-fun let117 () Bool (= (mod (- let116 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let28 let28))
(define-fun let119 () Bool (= (mod (- let118 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let31 let31))
(define-fun let121 () Bool (= (mod (- let120 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let34 let34))
(define-fun let123 () Bool (= (mod (- let122 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let37 let37))
(define-fun let125 () Bool (= (mod (- let124 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let40 let40))
(define-fun let127 () Bool (= (mod (- let126 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let43 let43))
(define-fun let129 () Bool (= (mod (- let128 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let46 let46))
(define-fun let131 () Bool (= (mod (- let130 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let49 let49))
(define-fun let133 () Bool (= (mod (- let132 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let52 let52))
(define-fun let135 () Bool (= (mod (- let134 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let55 let55))
(define-fun let137 () Bool (= (mod (- let136 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let58 let58))
(define-fun let139 () Bool (= (mod (- let138 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let61 let61))
(define-fun let141 () Bool (= (mod (- let140 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let64 let64))
(define-fun let143 () Bool (= (mod (- let142 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let67 let67))
(define-fun let145 () Bool (= (mod (- let144 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let70 let70))
(define-fun let147 () Bool (= (mod (- let146 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let73 let73))
(define-fun let149 () Bool (= (mod (- let148 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let76 let76))
(define-fun let151 () Bool (= (mod (- let150 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let79 let79))
(define-fun let153 () Bool (= (mod (- let152 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let82 let82))
(define-fun let155 () Bool (= (mod (- let154 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let85 let85))
(define-fun let157 () Bool (= (mod (- let156 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let88 let88))
(define-fun let159 () Bool (= (mod (- let158 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let91 let91))
(define-fun let161 () Bool (= (mod (- let160 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let94 let94))
(define-fun let163 () Bool (= (mod (- let162 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let97 let97))
(define-fun let165 () Bool (= (mod (- let164 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let100 let100))
(define-fun let167 () Bool (= (mod (- let166 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let103 let103))
(define-fun let169 () Bool (= (mod (- let168 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let105 let105))
(define-fun let171 () Bool (= (mod (- let170 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Bool (and let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107))
(define-fun let173 () Int (- let4))
(define-fun let174 () Int (+ let7 let173 let10))
(define-fun let175 () Int (* let1 let13))
(define-fun let176 () Int fresh_pf30_cmp_bit30)
(define-fun let177 () Int (* let176 let15))
(define-fun let178 () Int fresh_pf29_cmp_bit29)
(define-fun let179 () Int (* let178 let18))
(define-fun let180 () Int fresh_pf28_cmp_bit28)
(define-fun let181 () Int (* let180 let21))
(define-fun let182 () Int fresh_pf27_cmp_bit27)
(define-fun let183 () Int (* let182 let24))
(define-fun let184 () Int fresh_pf26_cmp_bit26)
(define-fun let185 () Int (* let184 let27))
(define-fun let186 () Int fresh_pf25_cmp_bit25)
(define-fun let187 () Int (* let186 let30))
(define-fun let188 () Int fresh_pf24_cmp_bit24)
(define-fun let189 () Int (* let188 let33))
(define-fun let190 () Int fresh_pf23_cmp_bit23)
(define-fun let191 () Int (* let190 let36))
(define-fun let192 () Int fresh_pf22_cmp_bit22)
(define-fun let193 () Int (* let192 let39))
(define-fun let194 () Int fresh_pf21_cmp_bit21)
(define-fun let195 () Int (* let194 let42))
(define-fun let196 () Int fresh_pf20_cmp_bit20)
(define-fun let197 () Int (* let196 let45))
(define-fun let198 () Int fresh_pf19_cmp_bit19)
(define-fun let199 () Int (* let198 let48))
(define-fun let200 () Int fresh_pf18_cmp_bit18)
(define-fun let201 () Int (* let200 let51))
(define-fun let202 () Int fresh_pf17_cmp_bit17)
(define-fun let203 () Int (* let202 let54))
(define-fun let204 () Int fresh_pf16_cmp_bit16)
(define-fun let205 () Int (* let204 let57))
(define-fun let206 () Int fresh_pf15_cmp_bit15)
(define-fun let207 () Int (* let206 let60))
(define-fun let208 () Int fresh_pf14_cmp_bit14)
(define-fun let209 () Int (* let208 let63))
(define-fun let210 () Int fresh_pf13_cmp_bit13)
(define-fun let211 () Int (* let210 let66))
(define-fun let212 () Int fresh_pf12_cmp_bit12)
(define-fun let213 () Int (* let212 let69))
(define-fun let214 () Int fresh_pf11_cmp_bit11)
(define-fun let215 () Int (* let214 let72))
(define-fun let216 () Int fresh_pf10_cmp_bit10)
(define-fun let217 () Int (* let216 let75))
(define-fun let218 () Int fresh_pf9_cmp_bit9)
(define-fun let219 () Int (* let218 let78))
(define-fun let220 () Int fresh_pf8_cmp_bit8)
(define-fun let221 () Int (* let220 let81))
(define-fun let222 () Int fresh_pf7_cmp_bit7)
(define-fun let223 () Int (* let222 let84))
(define-fun let224 () Int fresh_pf6_cmp_bit6)
(define-fun let225 () Int (* let224 let87))
(define-fun let226 () Int fresh_pf5_cmp_bit5)
(define-fun let227 () Int (* let226 let90))
(define-fun let228 () Int fresh_pf4_cmp_bit4)
(define-fun let229 () Int (* let228 let93))
(define-fun let230 () Int fresh_pf3_cmp_bit3)
(define-fun let231 () Int (* let230 let96))
(define-fun let232 () Int fresh_pf2_cmp_bit2)
(define-fun let233 () Int (* let232 let99))
(define-fun let234 () Int fresh_pf1_cmp_bit1)
(define-fun let235 () Int (* let234 let102))
(define-fun let236 () Int fresh_pf0_cmp_bit0)
(define-fun let237 () Int (+ let236 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175))
(define-fun let238 () Bool (= (mod (- let237 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let1 let1))
(define-fun let240 () Bool (= (mod (- let239 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Int (* let176 let176))
(define-fun let242 () Bool (= (mod (- let241 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let178 let178))
(define-fun let244 () Bool (= (mod (- let243 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let180 let180))
(define-fun let246 () Bool (= (mod (- let245 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let182 let182))
(define-fun let248 () Bool (= (mod (- let247 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let184 let184))
(define-fun let250 () Bool (= (mod (- let249 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let186 let186))
(define-fun let252 () Bool (= (mod (- let251 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let188 let188))
(define-fun let254 () Bool (= (mod (- let253 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let190 let190))
(define-fun let256 () Bool (= (mod (- let255 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let192 let192))
(define-fun let258 () Bool (= (mod (- let257 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let194 let194))
(define-fun let260 () Bool (= (mod (- let259 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let196 let196))
(define-fun let262 () Bool (= (mod (- let261 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let198 let198))
(define-fun let264 () Bool (= (mod (- let263 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let200 let200))
(define-fun let266 () Bool (= (mod (- let265 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let202 let202))
(define-fun let268 () Bool (= (mod (- let267 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let204 let204))
(define-fun let270 () Bool (= (mod (- let269 let204) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let206 let206))
(define-fun let272 () Bool (= (mod (- let271 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let208 let208))
(define-fun let274 () Bool (= (mod (- let273 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let210 let210))
(define-fun let276 () Bool (= (mod (- let275 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let212 let212))
(define-fun let278 () Bool (= (mod (- let277 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let214 let214))
(define-fun let280 () Bool (= (mod (- let279 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let216 let216))
(define-fun let282 () Bool (= (mod (- let281 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let218 let218))
(define-fun let284 () Bool (= (mod (- let283 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let220 let220))
(define-fun let286 () Bool (= (mod (- let285 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let222 let222))
(define-fun let288 () Bool (= (mod (- let287 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let224 let224))
(define-fun let290 () Bool (= (mod (- let289 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let226 let226))
(define-fun let292 () Bool (= (mod (- let291 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let228 let228))
(define-fun let294 () Bool (= (mod (- let293 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let230 let230))
(define-fun let296 () Bool (= (mod (- let295 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let232 let232))
(define-fun let298 () Bool (= (mod (- let297 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let234 let234))
(define-fun let300 () Bool (= (mod (- let299 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let236 let236))
(define-fun let302 () Bool (= (mod (- let301 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Bool (and let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244 let242 let240 let238))
(define-fun let304 () Bool (and let303 let172 let9))
(define-fun let305 () Bool (=> let304 let2))
(define-fun let306 () Bool (not let305))
(define-fun let236!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let301!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let299!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let297!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let295!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let293!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let291!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let289!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let287!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let285!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let283!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let281!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let279!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let277!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let275!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let273!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let271!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let204!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let269!p () (Poly Int) (PMul let204!p let204!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let267!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let200!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let265!p () (Poly Int) (PMul let200!p let200!p))
(define-fun let198!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let263!p () (Poly Int) (PMul let198!p let198!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let261!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let259!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let257!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let255!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf24_cmp_bit24))
(define-fun let253!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf25_cmp_bit25))
(define-fun let251!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf26_cmp_bit26))
(define-fun let249!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf27_cmp_bit27))
(define-fun let247!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf28_cmp_bit28))
(define-fun let245!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf29_cmp_bit29))
(define-fun let243!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf30_cmp_bit30))
(define-fun let241!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf31_cmp_bit31))
(define-fun let239!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let102!p () (Poly Int) (PConst 2))
(define-fun let235!p () (Poly Int) (PMul let234!p let102!p))
(define-fun let99!p () (Poly Int) (PConst 4))
(define-fun let233!p () (Poly Int) (PMul let232!p let99!p))
(define-fun let96!p () (Poly Int) (PConst 8))
(define-fun let231!p () (Poly Int) (PMul let230!p let96!p))
(define-fun let93!p () (Poly Int) (PConst 16))
(define-fun let229!p () (Poly Int) (PMul let228!p let93!p))
(define-fun let90!p () (Poly Int) (PConst 32))
(define-fun let227!p () (Poly Int) (PMul let226!p let90!p))
(define-fun let87!p () (Poly Int) (PConst 64))
(define-fun let225!p () (Poly Int) (PMul let224!p let87!p))
(define-fun let84!p () (Poly Int) (PConst 128))
(define-fun let223!p () (Poly Int) (PMul let222!p let84!p))
(define-fun let81!p () (Poly Int) (PConst 256))
(define-fun let221!p () (Poly Int) (PMul let220!p let81!p))
(define-fun let78!p () (Poly Int) (PConst 512))
(define-fun let219!p () (Poly Int) (PMul let218!p let78!p))
(define-fun let75!p () (Poly Int) (PConst 1024))
(define-fun let217!p () (Poly Int) (PMul let216!p let75!p))
(define-fun let72!p () (Poly Int) (PConst 2048))
(define-fun let215!p () (Poly Int) (PMul let214!p let72!p))
(define-fun let69!p () (Poly Int) (PConst 4096))
(define-fun let213!p () (Poly Int) (PMul let212!p let69!p))
(define-fun let66!p () (Poly Int) (PConst 8192))
(define-fun let211!p () (Poly Int) (PMul let210!p let66!p))
(define-fun let63!p () (Poly Int) (PConst 16384))
(define-fun let209!p () (Poly Int) (PMul let208!p let63!p))
(define-fun let60!p () (Poly Int) (PConst 32768))
(define-fun let207!p () (Poly Int) (PMul let206!p let60!p))
(define-fun let57!p () (Poly Int) (PConst 65536))
(define-fun let205!p () (Poly Int) (PMul let204!p let57!p))
(define-fun let54!p () (Poly Int) (PConst 131072))
(define-fun let203!p () (Poly Int) (PMul let202!p let54!p))
(define-fun let51!p () (Poly Int) (PConst 262144))
(define-fun let201!p () (Poly Int) (PMul let200!p let51!p))
(define-fun let48!p () (Poly Int) (PConst 524288))
(define-fun let199!p () (Poly Int) (PMul let198!p let48!p))
(define-fun let45!p () (Poly Int) (PConst 1048576))
(define-fun let197!p () (Poly Int) (PMul let196!p let45!p))
(define-fun let42!p () (Poly Int) (PConst 2097152))
(define-fun let195!p () (Poly Int) (PMul let194!p let42!p))
(define-fun let39!p () (Poly Int) (PConst 4194304))
(define-fun let193!p () (Poly Int) (PMul let192!p let39!p))
(define-fun let36!p () (Poly Int) (PConst 8388608))
(define-fun let191!p () (Poly Int) (PMul let190!p let36!p))
(define-fun let33!p () (Poly Int) (PConst 16777216))
(define-fun let189!p () (Poly Int) (PMul let188!p let33!p))
(define-fun let30!p () (Poly Int) (PConst 33554432))
(define-fun let187!p () (Poly Int) (PMul let186!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 67108864))
(define-fun let185!p () (Poly Int) (PMul let184!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 134217728))
(define-fun let183!p () (Poly Int) (PMul let182!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 268435456))
(define-fun let181!p () (Poly Int) (PMul let180!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 536870912))
(define-fun let179!p () (Poly Int) (PMul let178!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 1073741824))
(define-fun let177!p () (Poly Int) (PMul let176!p let15!p))
(define-fun let13!p () (Poly Int) (PConst 2147483648))
(define-fun let175!p () (Poly Int) (PMul let1!p let13!p))
(define-fun let237!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let236!p let235!p) let233!p) let231!p) let229!p) let227!p) let225!p) let223!p) let221!p) let219!p) let217!p) let215!p) let213!p) let211!p) let209!p) let207!p) let205!p) let203!p) let201!p) let199!p) let197!p) let195!p) let193!p) let191!p) let189!p) let187!p) let185!p) let183!p) let181!p) let179!p) let177!p) let175!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let173!p () (Poly Int) (PNeg let4!p))
(define-fun let10!p () (Poly Int) (PConst 2147483647))
(define-fun let174!p () (Poly Int) (PAdd (PAdd let7!p let173!p) let10!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf32_cmp_bit0))
(define-fun let170!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let103!p () (Poly Int) (PConst fresh_pf33_cmp_bit1))
(define-fun let168!p () (Poly Int) (PMul let103!p let103!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf34_cmp_bit2))
(define-fun let166!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf35_cmp_bit3))
(define-fun let164!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf36_cmp_bit4))
(define-fun let162!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf37_cmp_bit5))
(define-fun let160!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let88!p () (Poly Int) (PConst fresh_pf38_cmp_bit6))
(define-fun let158!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf39_cmp_bit7))
(define-fun let156!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf40_cmp_bit8))
(define-fun let154!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf41_cmp_bit9))
(define-fun let152!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf42_cmp_bit10))
(define-fun let150!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf43_cmp_bit11))
(define-fun let148!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf44_cmp_bit12))
(define-fun let146!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf45_cmp_bit13))
(define-fun let144!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf46_cmp_bit14))
(define-fun let142!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf47_cmp_bit15))
(define-fun let140!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf48_cmp_bit16))
(define-fun let138!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf49_cmp_bit17))
(define-fun let136!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf50_cmp_bit18))
(define-fun let134!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf51_cmp_bit19))
(define-fun let132!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf52_cmp_bit20))
(define-fun let130!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf53_cmp_bit21))
(define-fun let128!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf54_cmp_bit22))
(define-fun let126!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf55_cmp_bit23))
(define-fun let124!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf56_cmp_bit24))
(define-fun let122!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf57_cmp_bit25))
(define-fun let120!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf58_cmp_bit26))
(define-fun let118!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf59_cmp_bit27))
(define-fun let116!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf60_cmp_bit28))
(define-fun let114!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf61_cmp_bit29))
(define-fun let112!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf62_cmp_bit30))
(define-fun let110!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf63_cmp_bit31))
(define-fun let108!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let104!p () (Poly Int) (PMul let103!p let102!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let99!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let96!p))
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
(define-fun let14!p () (Poly Int) (PMul let0!p let13!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let105!p let104!p) let101!p) let98!p) let95!p) let92!p) let89!p) let86!p) let83!p) let80!p) let77!p) let74!p) let71!p) let68!p) let65!p) let62!p) let59!p) let56!p) let53!p) let50!p) let47!p) let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf63_cmp_bit31 0)) ; native 0
(assert (< fresh_pf63_cmp_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf31_cmp_bit31 0)) ; native 2
(assert (< fresh_pf31_cmp_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf62_cmp_bit30 0)) ; native 12
(assert (< fresh_pf62_cmp_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf61_cmp_bit29 0)) ; native 14
(assert (< fresh_pf61_cmp_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf60_cmp_bit28 0)) ; native 16
(assert (< fresh_pf60_cmp_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf59_cmp_bit27 0)) ; native 18
(assert (< fresh_pf59_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf58_cmp_bit26 0)) ; native 20
(assert (< fresh_pf58_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf57_cmp_bit25 0)) ; native 22
(assert (< fresh_pf57_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf56_cmp_bit24 0)) ; native 24
(assert (< fresh_pf56_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf55_cmp_bit23 0)) ; native 26
(assert (< fresh_pf55_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf54_cmp_bit22 0)) ; native 28
(assert (< fresh_pf54_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf53_cmp_bit21 0)) ; native 30
(assert (< fresh_pf53_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf52_cmp_bit20 0)) ; native 32
(assert (< fresh_pf52_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf51_cmp_bit19 0)) ; native 34
(assert (< fresh_pf51_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf50_cmp_bit18 0)) ; native 36
(assert (< fresh_pf50_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf49_cmp_bit17 0)) ; native 38
(assert (< fresh_pf49_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf48_cmp_bit16 0)) ; native 40
(assert (< fresh_pf48_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf47_cmp_bit15 0)) ; native 42
(assert (< fresh_pf47_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf46_cmp_bit14 0)) ; native 44
(assert (< fresh_pf46_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf45_cmp_bit13 0)) ; native 46
(assert (< fresh_pf45_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf44_cmp_bit12 0)) ; native 48
(assert (< fresh_pf44_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf43_cmp_bit11 0)) ; native 50
(assert (< fresh_pf43_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf42_cmp_bit10 0)) ; native 52
(assert (< fresh_pf42_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf41_cmp_bit9 0)) ; native 54
(assert (< fresh_pf41_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf40_cmp_bit8 0)) ; native 56
(assert (< fresh_pf40_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf39_cmp_bit7 0)) ; native 58
(assert (< fresh_pf39_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf38_cmp_bit6 0)) ; native 60
(assert (< fresh_pf38_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf37_cmp_bit5 0)) ; native 62
(assert (< fresh_pf37_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf36_cmp_bit4 0)) ; native 64
(assert (< fresh_pf36_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf35_cmp_bit3 0)) ; native 66
(assert (< fresh_pf35_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf34_cmp_bit2 0)) ; native 68
(assert (< fresh_pf34_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf33_cmp_bit1 0)) ; native 70
(assert (< fresh_pf33_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf32_cmp_bit0 0)) ; native 72
(assert (< fresh_pf32_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf30_cmp_bit30 0)) ; native 74
(assert (< fresh_pf30_cmp_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf29_cmp_bit29 0)) ; native 76
(assert (< fresh_pf29_cmp_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf28_cmp_bit28 0)) ; native 78
(assert (< fresh_pf28_cmp_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf27_cmp_bit27 0)) ; native 80
(assert (< fresh_pf27_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf26_cmp_bit26 0)) ; native 82
(assert (< fresh_pf26_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf25_cmp_bit25 0)) ; native 84
(assert (< fresh_pf25_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf24_cmp_bit24 0)) ; native 86
(assert (< fresh_pf24_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 88
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 90
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 92
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 94
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 96
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 98
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 100
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 102
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 104
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 106
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 108
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 110
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 112
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 114
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 116
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 118
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 120
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 122
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 124
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 126
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 128
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 130
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 132
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 134
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert let302) ; native 136
(assert let300) ; native 137
(assert let298) ; native 138
(assert let296) ; native 139
(assert let294) ; native 140
(assert let292) ; native 141
(assert let290) ; native 142
(assert let288) ; native 143
(assert let286) ; native 144
(assert let284) ; native 145
(assert let282) ; native 146
(assert let280) ; native 147
(assert let278) ; native 148
(assert let276) ; native 149
(assert let274) ; native 150
(assert let272) ; native 151
(assert let270) ; native 152
(assert let268) ; native 153
(assert let266) ; native 154
(assert let264) ; native 155
(assert let262) ; native 156
(assert let260) ; native 157
(assert let258) ; native 158
(assert let256) ; native 159
(assert let254) ; native 160
(assert let252) ; native 161
(assert let250) ; native 162
(assert let248) ; native 163
(assert let246) ; native 164
(assert let244) ; native 165
(assert let242) ; native 166
(assert let240) ; native 167
(assert let238) ; native 168
(assert let171) ; native 169
(assert let169) ; native 170
(assert let167) ; native 171
(assert let165) ; native 172
(assert let163) ; native 173
(assert let161) ; native 174
(assert let159) ; native 175
(assert let157) ; native 176
(assert let155) ; native 177
(assert let153) ; native 178
(assert let151) ; native 179
(assert let149) ; native 180
(assert let147) ; native 181
(assert let145) ; native 182
(assert let143) ; native 183
(assert let141) ; native 184
(assert let139) ; native 185
(assert let137) ; native 186
(assert let135) ; native 187
(assert let133) ; native 188
(assert let131) ; native 189
(assert let129) ; native 190
(assert let127) ; native 191
(assert let125) ; native 192
(assert let123) ; native 193
(assert let121) ; native 194
(assert let119) ; native 195
(assert let117) ; native 196
(assert let115) ; native 197
(assert let113) ; native 198
(assert let111) ; native 199
(assert let109) ; native 200
(assert let107) ; native 201
(assert let8) ; native 202
(assert let5) ; native 203
(assert (not let2)) ; native 204
; algebraic part
(assert (eqmodP1 let301!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let299!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let297!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let295!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let293!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let291!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let289!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let287!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let285!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let283!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let281!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let279!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let277!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let275!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let273!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let271!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let269!p let204!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let267!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let265!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let263!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let261!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let259!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let257!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let255!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let253!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let251!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let249!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let247!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let245!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let243!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let241!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let239!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let237!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let170!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let168!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let166!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let164!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let162!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let160!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let158!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let156!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let154!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let152!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let150!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let148!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let146!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let144!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let142!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let140!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let138!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let136!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let134!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let132!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let130!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let128!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let126!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let124!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let122!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let120!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let118!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let116!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let114!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let112!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let110!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let108!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let106!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 204
(check-sat)
(exit)
