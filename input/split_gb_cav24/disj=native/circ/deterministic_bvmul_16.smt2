; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_16.smt2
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
(declare-fun fresh_pf47_sum_bit15 () Int)
(declare-fun fresh_pf46_sum_bit14 () Int)
(declare-fun fresh_pf45_sum_bit13 () Int)
(declare-fun fresh_pf44_sum_bit12 () Int)
(declare-fun fresh_pf43_sum_bit11 () Int)
(declare-fun fresh_pf42_sum_bit10 () Int)
(declare-fun fresh_pf41_sum_bit9 () Int)
(declare-fun fresh_pf40_sum_bit8 () Int)
(declare-fun fresh_pf39_sum_bit7 () Int)
(declare-fun fresh_pf38_sum_bit6 () Int)
(declare-fun fresh_pf37_sum_bit5 () Int)
(declare-fun fresh_pf36_sum_bit4 () Int)
(declare-fun fresh_pf35_sum_bit3 () Int)
(declare-fun fresh_pf34_sum_bit2 () Int)
(declare-fun fresh_pf33_sum_bit1 () Int)
(declare-fun fresh_pf32_sum_bit0 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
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
(declare-fun fresh_pf63_sum_bit31 () Int)
(declare-fun fresh_pf62_sum_bit30 () Int)
(declare-fun fresh_pf61_sum_bit29 () Int)
(declare-fun fresh_pf60_sum_bit28 () Int)
(declare-fun fresh_pf59_sum_bit27 () Int)
(declare-fun fresh_pf58_sum_bit26 () Int)
(declare-fun fresh_pf57_sum_bit25 () Int)
(declare-fun fresh_pf56_sum_bit24 () Int)
(declare-fun fresh_pf55_sum_bit23 () Int)
(declare-fun fresh_pf54_sum_bit22 () Int)
(declare-fun fresh_pf53_sum_bit21 () Int)
(declare-fun fresh_pf52_sum_bit20 () Int)
(declare-fun fresh_pf51_sum_bit19 () Int)
(declare-fun fresh_pf50_sum_bit18 () Int)
(declare-fun fresh_pf49_sum_bit17 () Int)
(declare-fun fresh_pf48_sum_bit16 () Int)
(declare-fun fresh_pf31_sum_bit31 () Int)
(declare-fun fresh_pf30_sum_bit30 () Int)
(declare-fun fresh_pf29_sum_bit29 () Int)
(declare-fun fresh_pf28_sum_bit28 () Int)
(declare-fun fresh_pf27_sum_bit27 () Int)
(declare-fun fresh_pf26_sum_bit26 () Int)
(declare-fun fresh_pf25_sum_bit25 () Int)
(declare-fun fresh_pf24_sum_bit24 () Int)
(declare-fun fresh_pf23_sum_bit23 () Int)
(declare-fun fresh_pf22_sum_bit22 () Int)
(declare-fun fresh_pf21_sum_bit21 () Int)
(declare-fun fresh_pf20_sum_bit20 () Int)
(declare-fun fresh_pf19_sum_bit19 () Int)
(declare-fun fresh_pf18_sum_bit18 () Int)
(declare-fun fresh_pf17_sum_bit17 () Int)
(declare-fun fresh_pf16_sum_bit16 () Int)
(define-fun let0 () Int 32768)
(define-fun let1 () Int fresh_pf47_sum_bit15)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 16384)
(define-fun let4 () Int fresh_pf46_sum_bit14)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 8192)
(define-fun let7 () Int fresh_pf45_sum_bit13)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 4096)
(define-fun let10 () Int fresh_pf44_sum_bit12)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 2048)
(define-fun let13 () Int fresh_pf43_sum_bit11)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 1024)
(define-fun let16 () Int fresh_pf42_sum_bit10)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 512)
(define-fun let19 () Int fresh_pf41_sum_bit9)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 256)
(define-fun let22 () Int fresh_pf40_sum_bit8)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 128)
(define-fun let25 () Int fresh_pf39_sum_bit7)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 64)
(define-fun let28 () Int fresh_pf38_sum_bit6)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 32)
(define-fun let31 () Int fresh_pf37_sum_bit5)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int 16)
(define-fun let34 () Int fresh_pf36_sum_bit4)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Int 8)
(define-fun let37 () Int fresh_pf35_sum_bit3)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int 4)
(define-fun let40 () Int fresh_pf34_sum_bit2)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Int 2)
(define-fun let43 () Int fresh_pf33_sum_bit1)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int fresh_pf32_sum_bit0)
(define-fun let46 () Int (+ let45 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let47 () Int fresh_pf15_sum_bit15)
(define-fun let48 () Int (* let47 let0))
(define-fun let49 () Int fresh_pf14_sum_bit14)
(define-fun let50 () Int (* let49 let3))
(define-fun let51 () Int fresh_pf13_sum_bit13)
(define-fun let52 () Int (* let51 let6))
(define-fun let53 () Int fresh_pf12_sum_bit12)
(define-fun let54 () Int (* let53 let9))
(define-fun let55 () Int fresh_pf11_sum_bit11)
(define-fun let56 () Int (* let55 let12))
(define-fun let57 () Int fresh_pf10_sum_bit10)
(define-fun let58 () Int (* let57 let15))
(define-fun let59 () Int fresh_pf9_sum_bit9)
(define-fun let60 () Int (* let59 let18))
(define-fun let61 () Int fresh_pf8_sum_bit8)
(define-fun let62 () Int (* let61 let21))
(define-fun let63 () Int fresh_pf7_sum_bit7)
(define-fun let64 () Int (* let63 let24))
(define-fun let65 () Int fresh_pf6_sum_bit6)
(define-fun let66 () Int (* let65 let27))
(define-fun let67 () Int fresh_pf5_sum_bit5)
(define-fun let68 () Int (* let67 let30))
(define-fun let69 () Int fresh_pf4_sum_bit4)
(define-fun let70 () Int (* let69 let33))
(define-fun let71 () Int fresh_pf3_sum_bit3)
(define-fun let72 () Int (* let71 let36))
(define-fun let73 () Int fresh_pf2_sum_bit2)
(define-fun let74 () Int (* let73 let39))
(define-fun let75 () Int fresh_pf1_sum_bit1)
(define-fun let76 () Int (* let75 let42))
(define-fun let77 () Int fresh_pf0_sum_bit0)
(define-fun let78 () Int (+ let77 let76 let74 let72 let70 let68 let66 let64 let62 let60 let58 let56 let54 let52 let50 let48))
(define-fun let79 () Bool (= (mod (- let78 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int b_def_2_uint)
(define-fun let81 () Int b_def_1_uint)
(define-fun let82 () Bool (= (mod (- let81 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int a_def_2_uint)
(define-fun let84 () Int a_def_1_uint)
(define-fun let85 () Bool (= (mod (- let84 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (and let85 let82))
(define-fun let87 () Int (* let83 let80))
(define-fun let88 () Int 2147483648)
(define-fun let89 () Int fresh_pf63_sum_bit31)
(define-fun let90 () Int (* let89 let88))
(define-fun let91 () Int 1073741824)
(define-fun let92 () Int fresh_pf62_sum_bit30)
(define-fun let93 () Int (* let92 let91))
(define-fun let94 () Int 536870912)
(define-fun let95 () Int fresh_pf61_sum_bit29)
(define-fun let96 () Int (* let95 let94))
(define-fun let97 () Int 268435456)
(define-fun let98 () Int fresh_pf60_sum_bit28)
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Int 134217728)
(define-fun let101 () Int fresh_pf59_sum_bit27)
(define-fun let102 () Int (* let101 let100))
(define-fun let103 () Int 67108864)
(define-fun let104 () Int fresh_pf58_sum_bit26)
(define-fun let105 () Int (* let104 let103))
(define-fun let106 () Int 33554432)
(define-fun let107 () Int fresh_pf57_sum_bit25)
(define-fun let108 () Int (* let107 let106))
(define-fun let109 () Int 16777216)
(define-fun let110 () Int fresh_pf56_sum_bit24)
(define-fun let111 () Int (* let110 let109))
(define-fun let112 () Int 8388608)
(define-fun let113 () Int fresh_pf55_sum_bit23)
(define-fun let114 () Int (* let113 let112))
(define-fun let115 () Int 4194304)
(define-fun let116 () Int fresh_pf54_sum_bit22)
(define-fun let117 () Int (* let116 let115))
(define-fun let118 () Int 2097152)
(define-fun let119 () Int fresh_pf53_sum_bit21)
(define-fun let120 () Int (* let119 let118))
(define-fun let121 () Int 1048576)
(define-fun let122 () Int fresh_pf52_sum_bit20)
(define-fun let123 () Int (* let122 let121))
(define-fun let124 () Int 524288)
(define-fun let125 () Int fresh_pf51_sum_bit19)
(define-fun let126 () Int (* let125 let124))
(define-fun let127 () Int 262144)
(define-fun let128 () Int fresh_pf50_sum_bit18)
(define-fun let129 () Int (* let128 let127))
(define-fun let130 () Int 131072)
(define-fun let131 () Int fresh_pf49_sum_bit17)
(define-fun let132 () Int (* let131 let130))
(define-fun let133 () Int 65536)
(define-fun let134 () Int fresh_pf48_sum_bit16)
(define-fun let135 () Int (* let134 let133))
(define-fun let136 () Int (+ let45 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let135 let132 let129 let126 let123 let120 let117 let114 let111 let108 let105 let102 let99 let96 let93 let90))
(define-fun let137 () Bool (= (mod (- let136 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let89 let89))
(define-fun let139 () Bool (= (mod (- let138 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let92 let92))
(define-fun let141 () Bool (= (mod (- let140 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let95 let95))
(define-fun let143 () Bool (= (mod (- let142 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let98 let98))
(define-fun let145 () Bool (= (mod (- let144 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let101 let101))
(define-fun let147 () Bool (= (mod (- let146 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let104 let104))
(define-fun let149 () Bool (= (mod (- let148 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let107 let107))
(define-fun let151 () Bool (= (mod (- let150 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let110 let110))
(define-fun let153 () Bool (= (mod (- let152 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let113 let113))
(define-fun let155 () Bool (= (mod (- let154 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let116 let116))
(define-fun let157 () Bool (= (mod (- let156 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let119 let119))
(define-fun let159 () Bool (= (mod (- let158 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let122 let122))
(define-fun let161 () Bool (= (mod (- let160 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let125 let125))
(define-fun let163 () Bool (= (mod (- let162 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let128 let128))
(define-fun let165 () Bool (= (mod (- let164 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let131 let131))
(define-fun let167 () Bool (= (mod (- let166 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let134 let134))
(define-fun let169 () Bool (= (mod (- let168 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let1 let1))
(define-fun let171 () Bool (= (mod (- let170 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let4 let4))
(define-fun let173 () Bool (= (mod (- let172 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let7 let7))
(define-fun let175 () Bool (= (mod (- let174 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let10 let10))
(define-fun let177 () Bool (= (mod (- let176 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let13 let13))
(define-fun let179 () Bool (= (mod (- let178 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let16 let16))
(define-fun let181 () Bool (= (mod (- let180 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let19 let19))
(define-fun let183 () Bool (= (mod (- let182 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let22 let22))
(define-fun let185 () Bool (= (mod (- let184 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let25 let25))
(define-fun let187 () Bool (= (mod (- let186 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let28 let28))
(define-fun let189 () Bool (= (mod (- let188 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let31 let31))
(define-fun let191 () Bool (= (mod (- let190 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let34 let34))
(define-fun let193 () Bool (= (mod (- let192 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let37 let37))
(define-fun let195 () Bool (= (mod (- let194 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let40 let40))
(define-fun let197 () Bool (= (mod (- let196 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let43 let43))
(define-fun let199 () Bool (= (mod (- let198 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let45 let45))
(define-fun let201 () Bool (= (mod (- let200 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Bool (and let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137))
(define-fun let203 () Int (* let84 let81))
(define-fun let204 () Int fresh_pf31_sum_bit31)
(define-fun let205 () Int (* let204 let88))
(define-fun let206 () Int fresh_pf30_sum_bit30)
(define-fun let207 () Int (* let206 let91))
(define-fun let208 () Int fresh_pf29_sum_bit29)
(define-fun let209 () Int (* let208 let94))
(define-fun let210 () Int fresh_pf28_sum_bit28)
(define-fun let211 () Int (* let210 let97))
(define-fun let212 () Int fresh_pf27_sum_bit27)
(define-fun let213 () Int (* let212 let100))
(define-fun let214 () Int fresh_pf26_sum_bit26)
(define-fun let215 () Int (* let214 let103))
(define-fun let216 () Int fresh_pf25_sum_bit25)
(define-fun let217 () Int (* let216 let106))
(define-fun let218 () Int fresh_pf24_sum_bit24)
(define-fun let219 () Int (* let218 let109))
(define-fun let220 () Int fresh_pf23_sum_bit23)
(define-fun let221 () Int (* let220 let112))
(define-fun let222 () Int fresh_pf22_sum_bit22)
(define-fun let223 () Int (* let222 let115))
(define-fun let224 () Int fresh_pf21_sum_bit21)
(define-fun let225 () Int (* let224 let118))
(define-fun let226 () Int fresh_pf20_sum_bit20)
(define-fun let227 () Int (* let226 let121))
(define-fun let228 () Int fresh_pf19_sum_bit19)
(define-fun let229 () Int (* let228 let124))
(define-fun let230 () Int fresh_pf18_sum_bit18)
(define-fun let231 () Int (* let230 let127))
(define-fun let232 () Int fresh_pf17_sum_bit17)
(define-fun let233 () Int (* let232 let130))
(define-fun let234 () Int fresh_pf16_sum_bit16)
(define-fun let235 () Int (* let234 let133))
(define-fun let236 () Int (+ let77 let76 let74 let72 let70 let68 let66 let64 let62 let60 let58 let56 let54 let52 let50 let48 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205))
(define-fun let237 () Bool (= (mod (- let236 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let204 let204))
(define-fun let239 () Bool (= (mod (- let238 let204) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let206 let206))
(define-fun let241 () Bool (= (mod (- let240 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let208 let208))
(define-fun let243 () Bool (= (mod (- let242 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int (* let210 let210))
(define-fun let245 () Bool (= (mod (- let244 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let212 let212))
(define-fun let247 () Bool (= (mod (- let246 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let214 let214))
(define-fun let249 () Bool (= (mod (- let248 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let216 let216))
(define-fun let251 () Bool (= (mod (- let250 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let218 let218))
(define-fun let253 () Bool (= (mod (- let252 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let220 let220))
(define-fun let255 () Bool (= (mod (- let254 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let222 let222))
(define-fun let257 () Bool (= (mod (- let256 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let224 let224))
(define-fun let259 () Bool (= (mod (- let258 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let226 let226))
(define-fun let261 () Bool (= (mod (- let260 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let228 let228))
(define-fun let263 () Bool (= (mod (- let262 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let230 let230))
(define-fun let265 () Bool (= (mod (- let264 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let232 let232))
(define-fun let267 () Bool (= (mod (- let266 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let234 let234))
(define-fun let269 () Bool (= (mod (- let268 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let47 let47))
(define-fun let271 () Bool (= (mod (- let270 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let49 let49))
(define-fun let273 () Bool (= (mod (- let272 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let51 let51))
(define-fun let275 () Bool (= (mod (- let274 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let53 let53))
(define-fun let277 () Bool (= (mod (- let276 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let55 let55))
(define-fun let279 () Bool (= (mod (- let278 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let57 let57))
(define-fun let281 () Bool (= (mod (- let280 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let59 let59))
(define-fun let283 () Bool (= (mod (- let282 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let61 let61))
(define-fun let285 () Bool (= (mod (- let284 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let63 let63))
(define-fun let287 () Bool (= (mod (- let286 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let65 let65))
(define-fun let289 () Bool (= (mod (- let288 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let67 let67))
(define-fun let291 () Bool (= (mod (- let290 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let69 let69))
(define-fun let293 () Bool (= (mod (- let292 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let71 let71))
(define-fun let295 () Bool (= (mod (- let294 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let73 let73))
(define-fun let297 () Bool (= (mod (- let296 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let75 let75))
(define-fun let299 () Bool (= (mod (- let298 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let77 let77))
(define-fun let301 () Bool (= (mod (- let300 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Bool (and let301 let299 let297 let295 let293 let291 let289 let287 let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241 let239 let237))
(define-fun let303 () Bool (and let302 let202 let86))
(define-fun let304 () Bool (=> let303 let79))
(define-fun let305 () Bool (not let304))
(define-fun let77!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let300!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let298!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let296!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let294!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let292!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let290!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let288!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let286!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let284!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let282!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let280!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let278!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let276!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let274!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let272!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let270!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf16_sum_bit16))
(define-fun let268!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf17_sum_bit17))
(define-fun let266!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf18_sum_bit18))
(define-fun let264!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf19_sum_bit19))
(define-fun let262!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf20_sum_bit20))
(define-fun let260!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf21_sum_bit21))
(define-fun let258!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf22_sum_bit22))
(define-fun let256!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf23_sum_bit23))
(define-fun let254!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf24_sum_bit24))
(define-fun let252!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf25_sum_bit25))
(define-fun let250!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf26_sum_bit26))
(define-fun let248!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf27_sum_bit27))
(define-fun let246!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf28_sum_bit28))
(define-fun let244!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf29_sum_bit29))
(define-fun let242!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf30_sum_bit30))
(define-fun let240!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let204!p () (Poly Int) (PConst fresh_pf31_sum_bit31))
(define-fun let238!p () (Poly Int) (PMul let204!p let204!p))
(define-fun let42!p () (Poly Int) (PConst 2))
(define-fun let76!p () (Poly Int) (PMul let75!p let42!p))
(define-fun let39!p () (Poly Int) (PConst 4))
(define-fun let74!p () (Poly Int) (PMul let73!p let39!p))
(define-fun let36!p () (Poly Int) (PConst 8))
(define-fun let72!p () (Poly Int) (PMul let71!p let36!p))
(define-fun let33!p () (Poly Int) (PConst 16))
(define-fun let70!p () (Poly Int) (PMul let69!p let33!p))
(define-fun let30!p () (Poly Int) (PConst 32))
(define-fun let68!p () (Poly Int) (PMul let67!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 64))
(define-fun let66!p () (Poly Int) (PMul let65!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 128))
(define-fun let64!p () (Poly Int) (PMul let63!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 256))
(define-fun let62!p () (Poly Int) (PMul let61!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 512))
(define-fun let60!p () (Poly Int) (PMul let59!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 1024))
(define-fun let58!p () (Poly Int) (PMul let57!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 2048))
(define-fun let56!p () (Poly Int) (PMul let55!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 4096))
(define-fun let54!p () (Poly Int) (PMul let53!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 8192))
(define-fun let52!p () (Poly Int) (PMul let51!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 16384))
(define-fun let50!p () (Poly Int) (PMul let49!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 32768))
(define-fun let48!p () (Poly Int) (PMul let47!p let0!p))
(define-fun let133!p () (Poly Int) (PConst 65536))
(define-fun let235!p () (Poly Int) (PMul let234!p let133!p))
(define-fun let130!p () (Poly Int) (PConst 131072))
(define-fun let233!p () (Poly Int) (PMul let232!p let130!p))
(define-fun let127!p () (Poly Int) (PConst 262144))
(define-fun let231!p () (Poly Int) (PMul let230!p let127!p))
(define-fun let124!p () (Poly Int) (PConst 524288))
(define-fun let229!p () (Poly Int) (PMul let228!p let124!p))
(define-fun let121!p () (Poly Int) (PConst 1048576))
(define-fun let227!p () (Poly Int) (PMul let226!p let121!p))
(define-fun let118!p () (Poly Int) (PConst 2097152))
(define-fun let225!p () (Poly Int) (PMul let224!p let118!p))
(define-fun let115!p () (Poly Int) (PConst 4194304))
(define-fun let223!p () (Poly Int) (PMul let222!p let115!p))
(define-fun let112!p () (Poly Int) (PConst 8388608))
(define-fun let221!p () (Poly Int) (PMul let220!p let112!p))
(define-fun let109!p () (Poly Int) (PConst 16777216))
(define-fun let219!p () (Poly Int) (PMul let218!p let109!p))
(define-fun let106!p () (Poly Int) (PConst 33554432))
(define-fun let217!p () (Poly Int) (PMul let216!p let106!p))
(define-fun let103!p () (Poly Int) (PConst 67108864))
(define-fun let215!p () (Poly Int) (PMul let214!p let103!p))
(define-fun let100!p () (Poly Int) (PConst 134217728))
(define-fun let213!p () (Poly Int) (PMul let212!p let100!p))
(define-fun let97!p () (Poly Int) (PConst 268435456))
(define-fun let211!p () (Poly Int) (PMul let210!p let97!p))
(define-fun let94!p () (Poly Int) (PConst 536870912))
(define-fun let209!p () (Poly Int) (PMul let208!p let94!p))
(define-fun let91!p () (Poly Int) (PConst 1073741824))
(define-fun let207!p () (Poly Int) (PMul let206!p let91!p))
(define-fun let88!p () (Poly Int) (PConst 2147483648))
(define-fun let205!p () (Poly Int) (PMul let204!p let88!p))
(define-fun let236!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let77!p let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p) let52!p) let50!p) let48!p) let235!p) let233!p) let231!p) let229!p) let227!p) let225!p) let223!p) let221!p) let219!p) let217!p) let215!p) let213!p) let211!p) let209!p) let207!p) let205!p))
(define-fun let84!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let81!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let203!p () (Poly Int) (PMul let84!p let81!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf32_sum_bit0))
(define-fun let200!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf33_sum_bit1))
(define-fun let198!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf34_sum_bit2))
(define-fun let196!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf35_sum_bit3))
(define-fun let194!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf36_sum_bit4))
(define-fun let192!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf37_sum_bit5))
(define-fun let190!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf38_sum_bit6))
(define-fun let188!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf39_sum_bit7))
(define-fun let186!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf40_sum_bit8))
(define-fun let184!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf41_sum_bit9))
(define-fun let182!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf42_sum_bit10))
(define-fun let180!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf43_sum_bit11))
(define-fun let178!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf44_sum_bit12))
(define-fun let176!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf45_sum_bit13))
(define-fun let174!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf46_sum_bit14))
(define-fun let172!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf47_sum_bit15))
(define-fun let170!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf48_sum_bit16))
(define-fun let168!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf49_sum_bit17))
(define-fun let166!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf50_sum_bit18))
(define-fun let164!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf51_sum_bit19))
(define-fun let162!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf52_sum_bit20))
(define-fun let160!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let119!p () (Poly Int) (PConst fresh_pf53_sum_bit21))
(define-fun let158!p () (Poly Int) (PMul let119!p let119!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf54_sum_bit22))
(define-fun let156!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf55_sum_bit23))
(define-fun let154!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf56_sum_bit24))
(define-fun let152!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf57_sum_bit25))
(define-fun let150!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf58_sum_bit26))
(define-fun let148!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf59_sum_bit27))
(define-fun let146!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf60_sum_bit28))
(define-fun let144!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf61_sum_bit29))
(define-fun let142!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf62_sum_bit30))
(define-fun let140!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let89!p () (Poly Int) (PConst fresh_pf63_sum_bit31))
(define-fun let138!p () (Poly Int) (PMul let89!p let89!p))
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
(define-fun let135!p () (Poly Int) (PMul let134!p let133!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let130!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let127!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let124!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let121!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let118!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let115!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let112!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let109!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let106!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let103!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let100!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let94!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let91!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let88!p))
(define-fun let136!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let45!p let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let135!p) let132!p) let129!p) let126!p) let123!p) let120!p) let117!p) let114!p) let111!p) let108!p) let105!p) let102!p) let99!p) let96!p) let93!p) let90!p))
(define-fun let83!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let80!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let87!p () (Poly Int) (PMul let83!p let80!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let77!p let76!p) let74!p) let72!p) let70!p) let68!p) let66!p) let64!p) let62!p) let60!p) let58!p) let56!p) let54!p) let52!p) let50!p) let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let45!p let44!p) let41!p) let38!p) let35!p) let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf47_sum_bit15 0)) ; native 0
(assert (< fresh_pf47_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf46_sum_bit14 0)) ; native 2
(assert (< fresh_pf46_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf45_sum_bit13 0)) ; native 4
(assert (< fresh_pf45_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf44_sum_bit12 0)) ; native 6
(assert (< fresh_pf44_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf43_sum_bit11 0)) ; native 8
(assert (< fresh_pf43_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf42_sum_bit10 0)) ; native 10
(assert (< fresh_pf42_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf41_sum_bit9 0)) ; native 12
(assert (< fresh_pf41_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf40_sum_bit8 0)) ; native 14
(assert (< fresh_pf40_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf39_sum_bit7 0)) ; native 16
(assert (< fresh_pf39_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf38_sum_bit6 0)) ; native 18
(assert (< fresh_pf38_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf37_sum_bit5 0)) ; native 20
(assert (< fresh_pf37_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf36_sum_bit4 0)) ; native 22
(assert (< fresh_pf36_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf35_sum_bit3 0)) ; native 24
(assert (< fresh_pf35_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf34_sum_bit2 0)) ; native 26
(assert (< fresh_pf34_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf33_sum_bit1 0)) ; native 28
(assert (< fresh_pf33_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf32_sum_bit0 0)) ; native 30
(assert (< fresh_pf32_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf15_sum_bit15 0)) ; native 32
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf14_sum_bit14 0)) ; native 34
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf13_sum_bit13 0)) ; native 36
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf12_sum_bit12 0)) ; native 38
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf11_sum_bit11 0)) ; native 40
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf10_sum_bit10 0)) ; native 42
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf9_sum_bit9 0)) ; native 44
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf8_sum_bit8 0)) ; native 46
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf7_sum_bit7 0)) ; native 48
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf6_sum_bit6 0)) ; native 50
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf5_sum_bit5 0)) ; native 52
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf4_sum_bit4 0)) ; native 54
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf3_sum_bit3 0)) ; native 56
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf2_sum_bit2 0)) ; native 58
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf1_sum_bit1 0)) ; native 60
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf0_sum_bit0 0)) ; native 62
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_2_uint 0)) ; native 64
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_uint 0)) ; native 66
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_uint 0)) ; native 68
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_uint 0)) ; native 70
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf63_sum_bit31 0)) ; native 72
(assert (< fresh_pf63_sum_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf62_sum_bit30 0)) ; native 74
(assert (< fresh_pf62_sum_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf61_sum_bit29 0)) ; native 76
(assert (< fresh_pf61_sum_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf60_sum_bit28 0)) ; native 78
(assert (< fresh_pf60_sum_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf59_sum_bit27 0)) ; native 80
(assert (< fresh_pf59_sum_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf58_sum_bit26 0)) ; native 82
(assert (< fresh_pf58_sum_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf57_sum_bit25 0)) ; native 84
(assert (< fresh_pf57_sum_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf56_sum_bit24 0)) ; native 86
(assert (< fresh_pf56_sum_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf55_sum_bit23 0)) ; native 88
(assert (< fresh_pf55_sum_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf54_sum_bit22 0)) ; native 90
(assert (< fresh_pf54_sum_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf53_sum_bit21 0)) ; native 92
(assert (< fresh_pf53_sum_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf52_sum_bit20 0)) ; native 94
(assert (< fresh_pf52_sum_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf51_sum_bit19 0)) ; native 96
(assert (< fresh_pf51_sum_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf50_sum_bit18 0)) ; native 98
(assert (< fresh_pf50_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf49_sum_bit17 0)) ; native 100
(assert (< fresh_pf49_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf48_sum_bit16 0)) ; native 102
(assert (< fresh_pf48_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf31_sum_bit31 0)) ; native 104
(assert (< fresh_pf31_sum_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf30_sum_bit30 0)) ; native 106
(assert (< fresh_pf30_sum_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf29_sum_bit29 0)) ; native 108
(assert (< fresh_pf29_sum_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf28_sum_bit28 0)) ; native 110
(assert (< fresh_pf28_sum_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf27_sum_bit27 0)) ; native 112
(assert (< fresh_pf27_sum_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf26_sum_bit26 0)) ; native 114
(assert (< fresh_pf26_sum_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf25_sum_bit25 0)) ; native 116
(assert (< fresh_pf25_sum_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf24_sum_bit24 0)) ; native 118
(assert (< fresh_pf24_sum_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf23_sum_bit23 0)) ; native 120
(assert (< fresh_pf23_sum_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf22_sum_bit22 0)) ; native 122
(assert (< fresh_pf22_sum_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf21_sum_bit21 0)) ; native 124
(assert (< fresh_pf21_sum_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf20_sum_bit20 0)) ; native 126
(assert (< fresh_pf20_sum_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf19_sum_bit19 0)) ; native 128
(assert (< fresh_pf19_sum_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf18_sum_bit18 0)) ; native 130
(assert (< fresh_pf18_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf17_sum_bit17 0)) ; native 132
(assert (< fresh_pf17_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf16_sum_bit16 0)) ; native 134
(assert (< fresh_pf16_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert let301) ; native 136
(assert let299) ; native 137
(assert let297) ; native 138
(assert let295) ; native 139
(assert let293) ; native 140
(assert let291) ; native 141
(assert let289) ; native 142
(assert let287) ; native 143
(assert let285) ; native 144
(assert let283) ; native 145
(assert let281) ; native 146
(assert let279) ; native 147
(assert let277) ; native 148
(assert let275) ; native 149
(assert let273) ; native 150
(assert let271) ; native 151
(assert let269) ; native 152
(assert let267) ; native 153
(assert let265) ; native 154
(assert let263) ; native 155
(assert let261) ; native 156
(assert let259) ; native 157
(assert let257) ; native 158
(assert let255) ; native 159
(assert let253) ; native 160
(assert let251) ; native 161
(assert let249) ; native 162
(assert let247) ; native 163
(assert let245) ; native 164
(assert let243) ; native 165
(assert let241) ; native 166
(assert let239) ; native 167
(assert let237) ; native 168
(assert let201) ; native 169
(assert let199) ; native 170
(assert let197) ; native 171
(assert let195) ; native 172
(assert let193) ; native 173
(assert let191) ; native 174
(assert let189) ; native 175
(assert let187) ; native 176
(assert let185) ; native 177
(assert let183) ; native 178
(assert let181) ; native 179
(assert let179) ; native 180
(assert let177) ; native 181
(assert let175) ; native 182
(assert let173) ; native 183
(assert let171) ; native 184
(assert let169) ; native 185
(assert let167) ; native 186
(assert let165) ; native 187
(assert let163) ; native 188
(assert let161) ; native 189
(assert let159) ; native 190
(assert let157) ; native 191
(assert let155) ; native 192
(assert let153) ; native 193
(assert let151) ; native 194
(assert let149) ; native 195
(assert let147) ; native 196
(assert let145) ; native 197
(assert let143) ; native 198
(assert let141) ; native 199
(assert let139) ; native 200
(assert let137) ; native 201
(assert let85) ; native 202
(assert let82) ; native 203
(assert (not let79)) ; native 204
; algebraic part
(assert (eqmodP1 let300!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let298!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let296!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let294!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let292!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let290!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let288!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let286!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let284!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let282!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let280!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let278!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let276!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let274!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let272!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let270!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let268!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let266!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let264!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let262!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let260!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let258!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let256!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let254!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let252!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let250!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let248!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let246!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let244!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let242!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let240!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let238!p let204!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let236!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let200!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let198!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let196!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let194!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let192!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let190!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let188!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let186!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let184!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let182!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let180!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let178!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let176!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let174!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let172!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let170!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let168!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let166!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let164!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let162!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let160!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let158!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let156!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let154!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let152!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let150!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let148!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let146!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let144!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let142!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let140!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let138!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let136!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let84!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let81!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (not (eqmodP1 let78!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 204
(check-sat)
(exit)
