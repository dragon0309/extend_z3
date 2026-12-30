; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvule_32.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 70/70/70/70 disj 0/0/0/0 neg 1/1/1/1 other 140/0/140/0; selectors 0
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
(declare-fun fresh_pf65_cmp_bit32 () Int)
(declare-fun fresh_pf32_cmp_bit32 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf64_cmp_bit31 () Int)
(declare-fun fresh_pf63_cmp_bit30 () Int)
(declare-fun fresh_pf62_cmp_bit29 () Int)
(declare-fun fresh_pf61_cmp_bit28 () Int)
(declare-fun fresh_pf60_cmp_bit27 () Int)
(declare-fun fresh_pf59_cmp_bit26 () Int)
(declare-fun fresh_pf58_cmp_bit25 () Int)
(declare-fun fresh_pf57_cmp_bit24 () Int)
(declare-fun fresh_pf56_cmp_bit23 () Int)
(declare-fun fresh_pf55_cmp_bit22 () Int)
(declare-fun fresh_pf54_cmp_bit21 () Int)
(declare-fun fresh_pf53_cmp_bit20 () Int)
(declare-fun fresh_pf52_cmp_bit19 () Int)
(declare-fun fresh_pf51_cmp_bit18 () Int)
(declare-fun fresh_pf50_cmp_bit17 () Int)
(declare-fun fresh_pf49_cmp_bit16 () Int)
(declare-fun fresh_pf48_cmp_bit15 () Int)
(declare-fun fresh_pf47_cmp_bit14 () Int)
(declare-fun fresh_pf46_cmp_bit13 () Int)
(declare-fun fresh_pf45_cmp_bit12 () Int)
(declare-fun fresh_pf44_cmp_bit11 () Int)
(declare-fun fresh_pf43_cmp_bit10 () Int)
(declare-fun fresh_pf42_cmp_bit9 () Int)
(declare-fun fresh_pf41_cmp_bit8 () Int)
(declare-fun fresh_pf40_cmp_bit7 () Int)
(declare-fun fresh_pf39_cmp_bit6 () Int)
(declare-fun fresh_pf38_cmp_bit5 () Int)
(declare-fun fresh_pf37_cmp_bit4 () Int)
(declare-fun fresh_pf36_cmp_bit3 () Int)
(declare-fun fresh_pf35_cmp_bit2 () Int)
(declare-fun fresh_pf34_cmp_bit1 () Int)
(declare-fun fresh_pf33_cmp_bit0 () Int)
(declare-fun fresh_pf31_cmp_bit31 () Int)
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
(define-fun let0 () Int fresh_pf65_cmp_bit32)
(define-fun let1 () Int fresh_pf32_cmp_bit32)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 4294967296)
(define-fun let11 () Int (- let6))
(define-fun let12 () Int (+ let3 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 2147483648)
(define-fun let15 () Int fresh_pf64_cmp_bit31)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 1073741824)
(define-fun let18 () Int fresh_pf63_cmp_bit30)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 536870912)
(define-fun let21 () Int fresh_pf62_cmp_bit29)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 268435456)
(define-fun let24 () Int fresh_pf61_cmp_bit28)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 134217728)
(define-fun let27 () Int fresh_pf60_cmp_bit27)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 67108864)
(define-fun let30 () Int fresh_pf59_cmp_bit26)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 33554432)
(define-fun let33 () Int fresh_pf58_cmp_bit25)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 16777216)
(define-fun let36 () Int fresh_pf57_cmp_bit24)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int 8388608)
(define-fun let39 () Int fresh_pf56_cmp_bit23)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int 4194304)
(define-fun let42 () Int fresh_pf55_cmp_bit22)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Int 2097152)
(define-fun let45 () Int fresh_pf54_cmp_bit21)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int 1048576)
(define-fun let48 () Int fresh_pf53_cmp_bit20)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Int 524288)
(define-fun let51 () Int fresh_pf52_cmp_bit19)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Int 262144)
(define-fun let54 () Int fresh_pf51_cmp_bit18)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Int 131072)
(define-fun let57 () Int fresh_pf50_cmp_bit17)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Int 65536)
(define-fun let60 () Int fresh_pf49_cmp_bit16)
(define-fun let61 () Int (* let60 let59))
(define-fun let62 () Int 32768)
(define-fun let63 () Int fresh_pf48_cmp_bit15)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Int 16384)
(define-fun let66 () Int fresh_pf47_cmp_bit14)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Int 8192)
(define-fun let69 () Int fresh_pf46_cmp_bit13)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Int 4096)
(define-fun let72 () Int fresh_pf45_cmp_bit12)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int 2048)
(define-fun let75 () Int fresh_pf44_cmp_bit11)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Int 1024)
(define-fun let78 () Int fresh_pf43_cmp_bit10)
(define-fun let79 () Int (* let78 let77))
(define-fun let80 () Int 512)
(define-fun let81 () Int fresh_pf42_cmp_bit9)
(define-fun let82 () Int (* let81 let80))
(define-fun let83 () Int 256)
(define-fun let84 () Int fresh_pf41_cmp_bit8)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Int 128)
(define-fun let87 () Int fresh_pf40_cmp_bit7)
(define-fun let88 () Int (* let87 let86))
(define-fun let89 () Int 64)
(define-fun let90 () Int fresh_pf39_cmp_bit6)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int 32)
(define-fun let93 () Int fresh_pf38_cmp_bit5)
(define-fun let94 () Int (* let93 let92))
(define-fun let95 () Int 16)
(define-fun let96 () Int fresh_pf37_cmp_bit4)
(define-fun let97 () Int (* let96 let95))
(define-fun let98 () Int 8)
(define-fun let99 () Int fresh_pf36_cmp_bit3)
(define-fun let100 () Int (* let99 let98))
(define-fun let101 () Int 4)
(define-fun let102 () Int fresh_pf35_cmp_bit2)
(define-fun let103 () Int (* let102 let101))
(define-fun let104 () Int 2)
(define-fun let105 () Int fresh_pf34_cmp_bit1)
(define-fun let106 () Int (* let105 let104))
(define-fun let107 () Int fresh_pf33_cmp_bit0)
(define-fun let108 () Int (+ let107 let106 let103 let100 let97 let94 let91 let88 let85 let82 let79 let76 let73 let70 let67 let64 let61 let58 let55 let52 let49 let46 let43 let40 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let109 () Bool (= (mod (- let108 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let0 let0))
(define-fun let111 () Bool (= (mod (- let110 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let15 let15))
(define-fun let113 () Bool (= (mod (- let112 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let18 let18))
(define-fun let115 () Bool (= (mod (- let114 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let21 let21))
(define-fun let117 () Bool (= (mod (- let116 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let24 let24))
(define-fun let119 () Bool (= (mod (- let118 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let27 let27))
(define-fun let121 () Bool (= (mod (- let120 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let30 let30))
(define-fun let123 () Bool (= (mod (- let122 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let33 let33))
(define-fun let125 () Bool (= (mod (- let124 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let36 let36))
(define-fun let127 () Bool (= (mod (- let126 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let39 let39))
(define-fun let129 () Bool (= (mod (- let128 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let42 let42))
(define-fun let131 () Bool (= (mod (- let130 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let45 let45))
(define-fun let133 () Bool (= (mod (- let132 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let48 let48))
(define-fun let135 () Bool (= (mod (- let134 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let51 let51))
(define-fun let137 () Bool (= (mod (- let136 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let54 let54))
(define-fun let139 () Bool (= (mod (- let138 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let57 let57))
(define-fun let141 () Bool (= (mod (- let140 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let60 let60))
(define-fun let143 () Bool (= (mod (- let142 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let63 let63))
(define-fun let145 () Bool (= (mod (- let144 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let66 let66))
(define-fun let147 () Bool (= (mod (- let146 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let69 let69))
(define-fun let149 () Bool (= (mod (- let148 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let72 let72))
(define-fun let151 () Bool (= (mod (- let150 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let75 let75))
(define-fun let153 () Bool (= (mod (- let152 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let78 let78))
(define-fun let155 () Bool (= (mod (- let154 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let81 let81))
(define-fun let157 () Bool (= (mod (- let156 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let84 let84))
(define-fun let159 () Bool (= (mod (- let158 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let87 let87))
(define-fun let161 () Bool (= (mod (- let160 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let90 let90))
(define-fun let163 () Bool (= (mod (- let162 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let93 let93))
(define-fun let165 () Bool (= (mod (- let164 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let96 let96))
(define-fun let167 () Bool (= (mod (- let166 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let99 let99))
(define-fun let169 () Bool (= (mod (- let168 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let102 let102))
(define-fun let171 () Bool (= (mod (- let170 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let105 let105))
(define-fun let173 () Bool (= (mod (- let172 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let107 let107))
(define-fun let175 () Bool (= (mod (- let174 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (and let175 let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109))
(define-fun let177 () Int (- let7))
(define-fun let178 () Int (+ let4 let177 let10))
(define-fun let179 () Int (* let1 let10))
(define-fun let180 () Int fresh_pf31_cmp_bit31)
(define-fun let181 () Int (* let180 let14))
(define-fun let182 () Int fresh_pf30_cmp_bit30)
(define-fun let183 () Int (* let182 let17))
(define-fun let184 () Int fresh_pf29_cmp_bit29)
(define-fun let185 () Int (* let184 let20))
(define-fun let186 () Int fresh_pf28_cmp_bit28)
(define-fun let187 () Int (* let186 let23))
(define-fun let188 () Int fresh_pf27_cmp_bit27)
(define-fun let189 () Int (* let188 let26))
(define-fun let190 () Int fresh_pf26_cmp_bit26)
(define-fun let191 () Int (* let190 let29))
(define-fun let192 () Int fresh_pf25_cmp_bit25)
(define-fun let193 () Int (* let192 let32))
(define-fun let194 () Int fresh_pf24_cmp_bit24)
(define-fun let195 () Int (* let194 let35))
(define-fun let196 () Int fresh_pf23_cmp_bit23)
(define-fun let197 () Int (* let196 let38))
(define-fun let198 () Int fresh_pf22_cmp_bit22)
(define-fun let199 () Int (* let198 let41))
(define-fun let200 () Int fresh_pf21_cmp_bit21)
(define-fun let201 () Int (* let200 let44))
(define-fun let202 () Int fresh_pf20_cmp_bit20)
(define-fun let203 () Int (* let202 let47))
(define-fun let204 () Int fresh_pf19_cmp_bit19)
(define-fun let205 () Int (* let204 let50))
(define-fun let206 () Int fresh_pf18_cmp_bit18)
(define-fun let207 () Int (* let206 let53))
(define-fun let208 () Int fresh_pf17_cmp_bit17)
(define-fun let209 () Int (* let208 let56))
(define-fun let210 () Int fresh_pf16_cmp_bit16)
(define-fun let211 () Int (* let210 let59))
(define-fun let212 () Int fresh_pf15_cmp_bit15)
(define-fun let213 () Int (* let212 let62))
(define-fun let214 () Int fresh_pf14_cmp_bit14)
(define-fun let215 () Int (* let214 let65))
(define-fun let216 () Int fresh_pf13_cmp_bit13)
(define-fun let217 () Int (* let216 let68))
(define-fun let218 () Int fresh_pf12_cmp_bit12)
(define-fun let219 () Int (* let218 let71))
(define-fun let220 () Int fresh_pf11_cmp_bit11)
(define-fun let221 () Int (* let220 let74))
(define-fun let222 () Int fresh_pf10_cmp_bit10)
(define-fun let223 () Int (* let222 let77))
(define-fun let224 () Int fresh_pf9_cmp_bit9)
(define-fun let225 () Int (* let224 let80))
(define-fun let226 () Int fresh_pf8_cmp_bit8)
(define-fun let227 () Int (* let226 let83))
(define-fun let228 () Int fresh_pf7_cmp_bit7)
(define-fun let229 () Int (* let228 let86))
(define-fun let230 () Int fresh_pf6_cmp_bit6)
(define-fun let231 () Int (* let230 let89))
(define-fun let232 () Int fresh_pf5_cmp_bit5)
(define-fun let233 () Int (* let232 let92))
(define-fun let234 () Int fresh_pf4_cmp_bit4)
(define-fun let235 () Int (* let234 let95))
(define-fun let236 () Int fresh_pf3_cmp_bit3)
(define-fun let237 () Int (* let236 let98))
(define-fun let238 () Int fresh_pf2_cmp_bit2)
(define-fun let239 () Int (* let238 let101))
(define-fun let240 () Int fresh_pf1_cmp_bit1)
(define-fun let241 () Int (* let240 let104))
(define-fun let242 () Int fresh_pf0_cmp_bit0)
(define-fun let243 () Int (+ let242 let241 let239 let237 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179))
(define-fun let244 () Bool (= (mod (- let243 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let1 let1))
(define-fun let246 () Bool (= (mod (- let245 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let180 let180))
(define-fun let248 () Bool (= (mod (- let247 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let182 let182))
(define-fun let250 () Bool (= (mod (- let249 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let184 let184))
(define-fun let252 () Bool (= (mod (- let251 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let186 let186))
(define-fun let254 () Bool (= (mod (- let253 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let188 let188))
(define-fun let256 () Bool (= (mod (- let255 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let190 let190))
(define-fun let258 () Bool (= (mod (- let257 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let192 let192))
(define-fun let260 () Bool (= (mod (- let259 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let194 let194))
(define-fun let262 () Bool (= (mod (- let261 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let196 let196))
(define-fun let264 () Bool (= (mod (- let263 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let198 let198))
(define-fun let266 () Bool (= (mod (- let265 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let200 let200))
(define-fun let268 () Bool (= (mod (- let267 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let202 let202))
(define-fun let270 () Bool (= (mod (- let269 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let204 let204))
(define-fun let272 () Bool (= (mod (- let271 let204) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let206 let206))
(define-fun let274 () Bool (= (mod (- let273 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let208 let208))
(define-fun let276 () Bool (= (mod (- let275 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let210 let210))
(define-fun let278 () Bool (= (mod (- let277 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let212 let212))
(define-fun let280 () Bool (= (mod (- let279 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let214 let214))
(define-fun let282 () Bool (= (mod (- let281 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let216 let216))
(define-fun let284 () Bool (= (mod (- let283 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let218 let218))
(define-fun let286 () Bool (= (mod (- let285 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let220 let220))
(define-fun let288 () Bool (= (mod (- let287 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let222 let222))
(define-fun let290 () Bool (= (mod (- let289 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let224 let224))
(define-fun let292 () Bool (= (mod (- let291 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let226 let226))
(define-fun let294 () Bool (= (mod (- let293 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let228 let228))
(define-fun let296 () Bool (= (mod (- let295 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let230 let230))
(define-fun let298 () Bool (= (mod (- let297 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let232 let232))
(define-fun let300 () Bool (= (mod (- let299 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let234 let234))
(define-fun let302 () Bool (= (mod (- let301 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let236 let236))
(define-fun let304 () Bool (= (mod (- let303 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let238 let238))
(define-fun let306 () Bool (= (mod (- let305 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let240 let240))
(define-fun let308 () Bool (= (mod (- let307 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let242 let242))
(define-fun let310 () Bool (= (mod (- let309 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Bool (and let310 let308 let306 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244))
(define-fun let312 () Bool (and let311 let176 let9))
(define-fun let313 () Bool (=> let312 let2))
(define-fun let314 () Bool (not let313))
(define-fun let242!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let309!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let240!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let307!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let305!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let303!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let301!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let299!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let297!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let295!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let293!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let291!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let289!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let287!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let285!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let283!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let281!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let279!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let277!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let275!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let273!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let204!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let271!p () (Poly Int) (PMul let204!p let204!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let269!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let200!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let267!p () (Poly Int) (PMul let200!p let200!p))
(define-fun let198!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let265!p () (Poly Int) (PMul let198!p let198!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let263!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf24_cmp_bit24))
(define-fun let261!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf25_cmp_bit25))
(define-fun let259!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf26_cmp_bit26))
(define-fun let257!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf27_cmp_bit27))
(define-fun let255!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf28_cmp_bit28))
(define-fun let253!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf29_cmp_bit29))
(define-fun let251!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf30_cmp_bit30))
(define-fun let249!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf31_cmp_bit31))
(define-fun let247!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf32_cmp_bit32))
(define-fun let245!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let104!p () (Poly Int) (PConst 2))
(define-fun let241!p () (Poly Int) (PMul let240!p let104!p))
(define-fun let101!p () (Poly Int) (PConst 4))
(define-fun let239!p () (Poly Int) (PMul let238!p let101!p))
(define-fun let98!p () (Poly Int) (PConst 8))
(define-fun let237!p () (Poly Int) (PMul let236!p let98!p))
(define-fun let95!p () (Poly Int) (PConst 16))
(define-fun let235!p () (Poly Int) (PMul let234!p let95!p))
(define-fun let92!p () (Poly Int) (PConst 32))
(define-fun let233!p () (Poly Int) (PMul let232!p let92!p))
(define-fun let89!p () (Poly Int) (PConst 64))
(define-fun let231!p () (Poly Int) (PMul let230!p let89!p))
(define-fun let86!p () (Poly Int) (PConst 128))
(define-fun let229!p () (Poly Int) (PMul let228!p let86!p))
(define-fun let83!p () (Poly Int) (PConst 256))
(define-fun let227!p () (Poly Int) (PMul let226!p let83!p))
(define-fun let80!p () (Poly Int) (PConst 512))
(define-fun let225!p () (Poly Int) (PMul let224!p let80!p))
(define-fun let77!p () (Poly Int) (PConst 1024))
(define-fun let223!p () (Poly Int) (PMul let222!p let77!p))
(define-fun let74!p () (Poly Int) (PConst 2048))
(define-fun let221!p () (Poly Int) (PMul let220!p let74!p))
(define-fun let71!p () (Poly Int) (PConst 4096))
(define-fun let219!p () (Poly Int) (PMul let218!p let71!p))
(define-fun let68!p () (Poly Int) (PConst 8192))
(define-fun let217!p () (Poly Int) (PMul let216!p let68!p))
(define-fun let65!p () (Poly Int) (PConst 16384))
(define-fun let215!p () (Poly Int) (PMul let214!p let65!p))
(define-fun let62!p () (Poly Int) (PConst 32768))
(define-fun let213!p () (Poly Int) (PMul let212!p let62!p))
(define-fun let59!p () (Poly Int) (PConst 65536))
(define-fun let211!p () (Poly Int) (PMul let210!p let59!p))
(define-fun let56!p () (Poly Int) (PConst 131072))
(define-fun let209!p () (Poly Int) (PMul let208!p let56!p))
(define-fun let53!p () (Poly Int) (PConst 262144))
(define-fun let207!p () (Poly Int) (PMul let206!p let53!p))
(define-fun let50!p () (Poly Int) (PConst 524288))
(define-fun let205!p () (Poly Int) (PMul let204!p let50!p))
(define-fun let47!p () (Poly Int) (PConst 1048576))
(define-fun let203!p () (Poly Int) (PMul let202!p let47!p))
(define-fun let44!p () (Poly Int) (PConst 2097152))
(define-fun let201!p () (Poly Int) (PMul let200!p let44!p))
(define-fun let41!p () (Poly Int) (PConst 4194304))
(define-fun let199!p () (Poly Int) (PMul let198!p let41!p))
(define-fun let38!p () (Poly Int) (PConst 8388608))
(define-fun let197!p () (Poly Int) (PMul let196!p let38!p))
(define-fun let35!p () (Poly Int) (PConst 16777216))
(define-fun let195!p () (Poly Int) (PMul let194!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 33554432))
(define-fun let193!p () (Poly Int) (PMul let192!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 67108864))
(define-fun let191!p () (Poly Int) (PMul let190!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 134217728))
(define-fun let189!p () (Poly Int) (PMul let188!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 268435456))
(define-fun let187!p () (Poly Int) (PMul let186!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 536870912))
(define-fun let185!p () (Poly Int) (PMul let184!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 1073741824))
(define-fun let183!p () (Poly Int) (PMul let182!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 2147483648))
(define-fun let181!p () (Poly Int) (PMul let180!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 4294967296))
(define-fun let179!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let243!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let242!p let241!p) let239!p) let237!p) let235!p) let233!p) let231!p) let229!p) let227!p) let225!p) let223!p) let221!p) let219!p) let217!p) let215!p) let213!p) let211!p) let209!p) let207!p) let205!p) let203!p) let201!p) let199!p) let197!p) let195!p) let193!p) let191!p) let189!p) let187!p) let185!p) let183!p) let181!p) let179!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let177!p () (Poly Int) (PNeg let7!p))
(define-fun let178!p () (Poly Int) (PAdd (PAdd let4!p let177!p) let10!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf33_cmp_bit0))
(define-fun let174!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf34_cmp_bit1))
(define-fun let172!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf35_cmp_bit2))
(define-fun let170!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf36_cmp_bit3))
(define-fun let168!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf37_cmp_bit4))
(define-fun let166!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf38_cmp_bit5))
(define-fun let164!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf39_cmp_bit6))
(define-fun let162!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf40_cmp_bit7))
(define-fun let160!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf41_cmp_bit8))
(define-fun let158!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf42_cmp_bit9))
(define-fun let156!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf43_cmp_bit10))
(define-fun let154!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf44_cmp_bit11))
(define-fun let152!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf45_cmp_bit12))
(define-fun let150!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf46_cmp_bit13))
(define-fun let148!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf47_cmp_bit14))
(define-fun let146!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf48_cmp_bit15))
(define-fun let144!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf49_cmp_bit16))
(define-fun let142!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf50_cmp_bit17))
(define-fun let140!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf51_cmp_bit18))
(define-fun let138!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf52_cmp_bit19))
(define-fun let136!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf53_cmp_bit20))
(define-fun let134!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf54_cmp_bit21))
(define-fun let132!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf55_cmp_bit22))
(define-fun let130!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf56_cmp_bit23))
(define-fun let128!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf57_cmp_bit24))
(define-fun let126!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf58_cmp_bit25))
(define-fun let124!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf59_cmp_bit26))
(define-fun let122!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf60_cmp_bit27))
(define-fun let120!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf61_cmp_bit28))
(define-fun let118!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf62_cmp_bit29))
(define-fun let116!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf63_cmp_bit30))
(define-fun let114!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf64_cmp_bit31))
(define-fun let112!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf65_cmp_bit32))
(define-fun let110!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let104!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let101!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let98!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let95!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let92!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let86!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let80!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let77!p))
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
(define-fun let108!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let107!p let106!p) let103!p) let100!p) let97!p) let94!p) let91!p) let88!p) let85!p) let82!p) let79!p) let76!p) let73!p) let70!p) let67!p) let64!p) let61!p) let58!p) let55!p) let52!p) let49!p) let46!p) let43!p) let40!p) let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let6!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let3!p let11!p) let10!p))
; native part
(assert (>= fresh_pf65_cmp_bit32 0)) ; native 0
(assert (< fresh_pf65_cmp_bit32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf32_cmp_bit32 0)) ; native 2
(assert (< fresh_pf32_cmp_bit32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf64_cmp_bit31 0)) ; native 12
(assert (< fresh_pf64_cmp_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf63_cmp_bit30 0)) ; native 14
(assert (< fresh_pf63_cmp_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf62_cmp_bit29 0)) ; native 16
(assert (< fresh_pf62_cmp_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf61_cmp_bit28 0)) ; native 18
(assert (< fresh_pf61_cmp_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf60_cmp_bit27 0)) ; native 20
(assert (< fresh_pf60_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf59_cmp_bit26 0)) ; native 22
(assert (< fresh_pf59_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf58_cmp_bit25 0)) ; native 24
(assert (< fresh_pf58_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf57_cmp_bit24 0)) ; native 26
(assert (< fresh_pf57_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf56_cmp_bit23 0)) ; native 28
(assert (< fresh_pf56_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf55_cmp_bit22 0)) ; native 30
(assert (< fresh_pf55_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf54_cmp_bit21 0)) ; native 32
(assert (< fresh_pf54_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf53_cmp_bit20 0)) ; native 34
(assert (< fresh_pf53_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf52_cmp_bit19 0)) ; native 36
(assert (< fresh_pf52_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf51_cmp_bit18 0)) ; native 38
(assert (< fresh_pf51_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf50_cmp_bit17 0)) ; native 40
(assert (< fresh_pf50_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf49_cmp_bit16 0)) ; native 42
(assert (< fresh_pf49_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf48_cmp_bit15 0)) ; native 44
(assert (< fresh_pf48_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf47_cmp_bit14 0)) ; native 46
(assert (< fresh_pf47_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf46_cmp_bit13 0)) ; native 48
(assert (< fresh_pf46_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf45_cmp_bit12 0)) ; native 50
(assert (< fresh_pf45_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf44_cmp_bit11 0)) ; native 52
(assert (< fresh_pf44_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf43_cmp_bit10 0)) ; native 54
(assert (< fresh_pf43_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf42_cmp_bit9 0)) ; native 56
(assert (< fresh_pf42_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf41_cmp_bit8 0)) ; native 58
(assert (< fresh_pf41_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf40_cmp_bit7 0)) ; native 60
(assert (< fresh_pf40_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf39_cmp_bit6 0)) ; native 62
(assert (< fresh_pf39_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf38_cmp_bit5 0)) ; native 64
(assert (< fresh_pf38_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf37_cmp_bit4 0)) ; native 66
(assert (< fresh_pf37_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf36_cmp_bit3 0)) ; native 68
(assert (< fresh_pf36_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf35_cmp_bit2 0)) ; native 70
(assert (< fresh_pf35_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf34_cmp_bit1 0)) ; native 72
(assert (< fresh_pf34_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf33_cmp_bit0 0)) ; native 74
(assert (< fresh_pf33_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf31_cmp_bit31 0)) ; native 76
(assert (< fresh_pf31_cmp_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf30_cmp_bit30 0)) ; native 78
(assert (< fresh_pf30_cmp_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf29_cmp_bit29 0)) ; native 80
(assert (< fresh_pf29_cmp_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf28_cmp_bit28 0)) ; native 82
(assert (< fresh_pf28_cmp_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf27_cmp_bit27 0)) ; native 84
(assert (< fresh_pf27_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf26_cmp_bit26 0)) ; native 86
(assert (< fresh_pf26_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf25_cmp_bit25 0)) ; native 88
(assert (< fresh_pf25_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf24_cmp_bit24 0)) ; native 90
(assert (< fresh_pf24_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 92
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 94
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 96
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 98
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 100
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 102
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 104
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 106
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 108
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 110
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 112
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 114
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 116
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 118
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 120
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 122
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 124
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 126
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 128
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 130
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 132
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 134
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 136
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 138
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert let310) ; native 140
(assert let308) ; native 141
(assert let306) ; native 142
(assert let304) ; native 143
(assert let302) ; native 144
(assert let300) ; native 145
(assert let298) ; native 146
(assert let296) ; native 147
(assert let294) ; native 148
(assert let292) ; native 149
(assert let290) ; native 150
(assert let288) ; native 151
(assert let286) ; native 152
(assert let284) ; native 153
(assert let282) ; native 154
(assert let280) ; native 155
(assert let278) ; native 156
(assert let276) ; native 157
(assert let274) ; native 158
(assert let272) ; native 159
(assert let270) ; native 160
(assert let268) ; native 161
(assert let266) ; native 162
(assert let264) ; native 163
(assert let262) ; native 164
(assert let260) ; native 165
(assert let258) ; native 166
(assert let256) ; native 167
(assert let254) ; native 168
(assert let252) ; native 169
(assert let250) ; native 170
(assert let248) ; native 171
(assert let246) ; native 172
(assert let244) ; native 173
(assert let175) ; native 174
(assert let173) ; native 175
(assert let171) ; native 176
(assert let169) ; native 177
(assert let167) ; native 178
(assert let165) ; native 179
(assert let163) ; native 180
(assert let161) ; native 181
(assert let159) ; native 182
(assert let157) ; native 183
(assert let155) ; native 184
(assert let153) ; native 185
(assert let151) ; native 186
(assert let149) ; native 187
(assert let147) ; native 188
(assert let145) ; native 189
(assert let143) ; native 190
(assert let141) ; native 191
(assert let139) ; native 192
(assert let137) ; native 193
(assert let135) ; native 194
(assert let133) ; native 195
(assert let131) ; native 196
(assert let129) ; native 197
(assert let127) ; native 198
(assert let125) ; native 199
(assert let123) ; native 200
(assert let121) ; native 201
(assert let119) ; native 202
(assert let117) ; native 203
(assert let115) ; native 204
(assert let113) ; native 205
(assert let111) ; native 206
(assert let109) ; native 207
(assert let8) ; native 208
(assert let5) ; native 209
(assert (not let2)) ; native 210
; algebraic part
(assert (eqmodP1 let309!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let307!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let305!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let303!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let301!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let299!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let297!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let295!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let293!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let291!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let289!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let287!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let285!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let283!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let281!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let279!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let277!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let275!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let273!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let271!p let204!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let269!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let267!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let265!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let263!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let261!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let259!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let257!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let255!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let253!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let251!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let249!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let247!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let245!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let243!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let174!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let172!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let170!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let168!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let166!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let164!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let162!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let160!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let158!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let156!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let154!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let152!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let150!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let148!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let146!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let144!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let142!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let140!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let138!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let136!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let134!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let132!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let130!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let128!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let126!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let124!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let122!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let120!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let118!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let116!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let114!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let112!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let110!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let108!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 210
(check-sat)
(exit)
