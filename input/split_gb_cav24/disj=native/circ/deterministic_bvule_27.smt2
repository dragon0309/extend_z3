; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvule_27.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 60/60/60/60 disj 0/0/0/0 neg 1/1/1/1 other 120/0/120/0; selectors 0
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
(declare-fun fresh_pf55_cmp_bit27 () Int)
(declare-fun fresh_pf27_cmp_bit27 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf54_cmp_bit26 () Int)
(declare-fun fresh_pf53_cmp_bit25 () Int)
(declare-fun fresh_pf52_cmp_bit24 () Int)
(declare-fun fresh_pf51_cmp_bit23 () Int)
(declare-fun fresh_pf50_cmp_bit22 () Int)
(declare-fun fresh_pf49_cmp_bit21 () Int)
(declare-fun fresh_pf48_cmp_bit20 () Int)
(declare-fun fresh_pf47_cmp_bit19 () Int)
(declare-fun fresh_pf46_cmp_bit18 () Int)
(declare-fun fresh_pf45_cmp_bit17 () Int)
(declare-fun fresh_pf44_cmp_bit16 () Int)
(declare-fun fresh_pf43_cmp_bit15 () Int)
(declare-fun fresh_pf42_cmp_bit14 () Int)
(declare-fun fresh_pf41_cmp_bit13 () Int)
(declare-fun fresh_pf40_cmp_bit12 () Int)
(declare-fun fresh_pf39_cmp_bit11 () Int)
(declare-fun fresh_pf38_cmp_bit10 () Int)
(declare-fun fresh_pf37_cmp_bit9 () Int)
(declare-fun fresh_pf36_cmp_bit8 () Int)
(declare-fun fresh_pf35_cmp_bit7 () Int)
(declare-fun fresh_pf34_cmp_bit6 () Int)
(declare-fun fresh_pf33_cmp_bit5 () Int)
(declare-fun fresh_pf32_cmp_bit4 () Int)
(declare-fun fresh_pf31_cmp_bit3 () Int)
(declare-fun fresh_pf30_cmp_bit2 () Int)
(declare-fun fresh_pf29_cmp_bit1 () Int)
(declare-fun fresh_pf28_cmp_bit0 () Int)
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
(define-fun let0 () Int fresh_pf55_cmp_bit27)
(define-fun let1 () Int fresh_pf27_cmp_bit27)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 134217728)
(define-fun let11 () Int (- let6))
(define-fun let12 () Int (+ let3 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 67108864)
(define-fun let15 () Int fresh_pf54_cmp_bit26)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 33554432)
(define-fun let18 () Int fresh_pf53_cmp_bit25)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 16777216)
(define-fun let21 () Int fresh_pf52_cmp_bit24)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 8388608)
(define-fun let24 () Int fresh_pf51_cmp_bit23)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 4194304)
(define-fun let27 () Int fresh_pf50_cmp_bit22)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 2097152)
(define-fun let30 () Int fresh_pf49_cmp_bit21)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 1048576)
(define-fun let33 () Int fresh_pf48_cmp_bit20)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 524288)
(define-fun let36 () Int fresh_pf47_cmp_bit19)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int 262144)
(define-fun let39 () Int fresh_pf46_cmp_bit18)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int 131072)
(define-fun let42 () Int fresh_pf45_cmp_bit17)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Int 65536)
(define-fun let45 () Int fresh_pf44_cmp_bit16)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int 32768)
(define-fun let48 () Int fresh_pf43_cmp_bit15)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Int 16384)
(define-fun let51 () Int fresh_pf42_cmp_bit14)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Int 8192)
(define-fun let54 () Int fresh_pf41_cmp_bit13)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Int 4096)
(define-fun let57 () Int fresh_pf40_cmp_bit12)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Int 2048)
(define-fun let60 () Int fresh_pf39_cmp_bit11)
(define-fun let61 () Int (* let60 let59))
(define-fun let62 () Int 1024)
(define-fun let63 () Int fresh_pf38_cmp_bit10)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Int 512)
(define-fun let66 () Int fresh_pf37_cmp_bit9)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Int 256)
(define-fun let69 () Int fresh_pf36_cmp_bit8)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Int 128)
(define-fun let72 () Int fresh_pf35_cmp_bit7)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int 64)
(define-fun let75 () Int fresh_pf34_cmp_bit6)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Int 32)
(define-fun let78 () Int fresh_pf33_cmp_bit5)
(define-fun let79 () Int (* let78 let77))
(define-fun let80 () Int 16)
(define-fun let81 () Int fresh_pf32_cmp_bit4)
(define-fun let82 () Int (* let81 let80))
(define-fun let83 () Int 8)
(define-fun let84 () Int fresh_pf31_cmp_bit3)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Int 4)
(define-fun let87 () Int fresh_pf30_cmp_bit2)
(define-fun let88 () Int (* let87 let86))
(define-fun let89 () Int 2)
(define-fun let90 () Int fresh_pf29_cmp_bit1)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int fresh_pf28_cmp_bit0)
(define-fun let93 () Int (+ let92 let91 let88 let85 let82 let79 let76 let73 let70 let67 let64 let61 let58 let55 let52 let49 let46 let43 let40 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let94 () Bool (= (mod (- let93 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let0 let0))
(define-fun let96 () Bool (= (mod (- let95 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let15 let15))
(define-fun let98 () Bool (= (mod (- let97 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let18 let18))
(define-fun let100 () Bool (= (mod (- let99 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let21 let21))
(define-fun let102 () Bool (= (mod (- let101 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let24 let24))
(define-fun let104 () Bool (= (mod (- let103 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let27 let27))
(define-fun let106 () Bool (= (mod (- let105 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let30 let30))
(define-fun let108 () Bool (= (mod (- let107 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let33 let33))
(define-fun let110 () Bool (= (mod (- let109 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let36 let36))
(define-fun let112 () Bool (= (mod (- let111 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let39 let39))
(define-fun let114 () Bool (= (mod (- let113 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let42 let42))
(define-fun let116 () Bool (= (mod (- let115 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let45 let45))
(define-fun let118 () Bool (= (mod (- let117 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let48 let48))
(define-fun let120 () Bool (= (mod (- let119 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let51 let51))
(define-fun let122 () Bool (= (mod (- let121 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let54 let54))
(define-fun let124 () Bool (= (mod (- let123 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let57 let57))
(define-fun let126 () Bool (= (mod (- let125 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let60 let60))
(define-fun let128 () Bool (= (mod (- let127 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let63 let63))
(define-fun let130 () Bool (= (mod (- let129 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let66 let66))
(define-fun let132 () Bool (= (mod (- let131 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let69 let69))
(define-fun let134 () Bool (= (mod (- let133 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let72 let72))
(define-fun let136 () Bool (= (mod (- let135 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let75 let75))
(define-fun let138 () Bool (= (mod (- let137 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let78 let78))
(define-fun let140 () Bool (= (mod (- let139 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let81 let81))
(define-fun let142 () Bool (= (mod (- let141 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let84 let84))
(define-fun let144 () Bool (= (mod (- let143 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let87 let87))
(define-fun let146 () Bool (= (mod (- let145 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let90 let90))
(define-fun let148 () Bool (= (mod (- let147 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let92 let92))
(define-fun let150 () Bool (= (mod (- let149 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (and let150 let148 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let124 let122 let120 let118 let116 let114 let112 let110 let108 let106 let104 let102 let100 let98 let96 let94))
(define-fun let152 () Int (- let7))
(define-fun let153 () Int (+ let4 let152 let10))
(define-fun let154 () Int (* let1 let10))
(define-fun let155 () Int fresh_pf26_cmp_bit26)
(define-fun let156 () Int (* let155 let14))
(define-fun let157 () Int fresh_pf25_cmp_bit25)
(define-fun let158 () Int (* let157 let17))
(define-fun let159 () Int fresh_pf24_cmp_bit24)
(define-fun let160 () Int (* let159 let20))
(define-fun let161 () Int fresh_pf23_cmp_bit23)
(define-fun let162 () Int (* let161 let23))
(define-fun let163 () Int fresh_pf22_cmp_bit22)
(define-fun let164 () Int (* let163 let26))
(define-fun let165 () Int fresh_pf21_cmp_bit21)
(define-fun let166 () Int (* let165 let29))
(define-fun let167 () Int fresh_pf20_cmp_bit20)
(define-fun let168 () Int (* let167 let32))
(define-fun let169 () Int fresh_pf19_cmp_bit19)
(define-fun let170 () Int (* let169 let35))
(define-fun let171 () Int fresh_pf18_cmp_bit18)
(define-fun let172 () Int (* let171 let38))
(define-fun let173 () Int fresh_pf17_cmp_bit17)
(define-fun let174 () Int (* let173 let41))
(define-fun let175 () Int fresh_pf16_cmp_bit16)
(define-fun let176 () Int (* let175 let44))
(define-fun let177 () Int fresh_pf15_cmp_bit15)
(define-fun let178 () Int (* let177 let47))
(define-fun let179 () Int fresh_pf14_cmp_bit14)
(define-fun let180 () Int (* let179 let50))
(define-fun let181 () Int fresh_pf13_cmp_bit13)
(define-fun let182 () Int (* let181 let53))
(define-fun let183 () Int fresh_pf12_cmp_bit12)
(define-fun let184 () Int (* let183 let56))
(define-fun let185 () Int fresh_pf11_cmp_bit11)
(define-fun let186 () Int (* let185 let59))
(define-fun let187 () Int fresh_pf10_cmp_bit10)
(define-fun let188 () Int (* let187 let62))
(define-fun let189 () Int fresh_pf9_cmp_bit9)
(define-fun let190 () Int (* let189 let65))
(define-fun let191 () Int fresh_pf8_cmp_bit8)
(define-fun let192 () Int (* let191 let68))
(define-fun let193 () Int fresh_pf7_cmp_bit7)
(define-fun let194 () Int (* let193 let71))
(define-fun let195 () Int fresh_pf6_cmp_bit6)
(define-fun let196 () Int (* let195 let74))
(define-fun let197 () Int fresh_pf5_cmp_bit5)
(define-fun let198 () Int (* let197 let77))
(define-fun let199 () Int fresh_pf4_cmp_bit4)
(define-fun let200 () Int (* let199 let80))
(define-fun let201 () Int fresh_pf3_cmp_bit3)
(define-fun let202 () Int (* let201 let83))
(define-fun let203 () Int fresh_pf2_cmp_bit2)
(define-fun let204 () Int (* let203 let86))
(define-fun let205 () Int fresh_pf1_cmp_bit1)
(define-fun let206 () Int (* let205 let89))
(define-fun let207 () Int fresh_pf0_cmp_bit0)
(define-fun let208 () Int (+ let207 let206 let204 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158 let156 let154))
(define-fun let209 () Bool (= (mod (- let208 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let1 let1))
(define-fun let211 () Bool (= (mod (- let210 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let155 let155))
(define-fun let213 () Bool (= (mod (- let212 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let157 let157))
(define-fun let215 () Bool (= (mod (- let214 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let159 let159))
(define-fun let217 () Bool (= (mod (- let216 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let161 let161))
(define-fun let219 () Bool (= (mod (- let218 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let163 let163))
(define-fun let221 () Bool (= (mod (- let220 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let165 let165))
(define-fun let223 () Bool (= (mod (- let222 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let167 let167))
(define-fun let225 () Bool (= (mod (- let224 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let169 let169))
(define-fun let227 () Bool (= (mod (- let226 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let171 let171))
(define-fun let229 () Bool (= (mod (- let228 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Int (* let173 let173))
(define-fun let231 () Bool (= (mod (- let230 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (* let175 let175))
(define-fun let233 () Bool (= (mod (- let232 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Int (* let177 let177))
(define-fun let235 () Bool (= (mod (- let234 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int (* let179 let179))
(define-fun let237 () Bool (= (mod (- let236 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let181 let181))
(define-fun let239 () Bool (= (mod (- let238 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let183 let183))
(define-fun let241 () Bool (= (mod (- let240 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let185 let185))
(define-fun let243 () Bool (= (mod (- let242 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int (* let187 let187))
(define-fun let245 () Bool (= (mod (- let244 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let189 let189))
(define-fun let247 () Bool (= (mod (- let246 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let191 let191))
(define-fun let249 () Bool (= (mod (- let248 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let193 let193))
(define-fun let251 () Bool (= (mod (- let250 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let195 let195))
(define-fun let253 () Bool (= (mod (- let252 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let197 let197))
(define-fun let255 () Bool (= (mod (- let254 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let199 let199))
(define-fun let257 () Bool (= (mod (- let256 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let201 let201))
(define-fun let259 () Bool (= (mod (- let258 let201) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let203 let203))
(define-fun let261 () Bool (= (mod (- let260 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let205 let205))
(define-fun let263 () Bool (= (mod (- let262 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let207 let207))
(define-fun let265 () Bool (= (mod (- let264 let207) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Bool (and let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209))
(define-fun let267 () Bool (and let266 let151 let9))
(define-fun let268 () Bool (=> let267 let2))
(define-fun let269 () Bool (not let268))
(define-fun let207!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let264!p () (Poly Int) (PMul let207!p let207!p))
(define-fun let205!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let262!p () (Poly Int) (PMul let205!p let205!p))
(define-fun let203!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let260!p () (Poly Int) (PMul let203!p let203!p))
(define-fun let201!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let258!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let256!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let254!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let252!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let250!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let248!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let246!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let244!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let242!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let240!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let238!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let236!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let234!p () (Poly Int) (PMul let177!p let177!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let232!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let230!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let228!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let226!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let224!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let222!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let220!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let218!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf24_cmp_bit24))
(define-fun let216!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf25_cmp_bit25))
(define-fun let214!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf26_cmp_bit26))
(define-fun let212!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf27_cmp_bit27))
(define-fun let210!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let89!p () (Poly Int) (PConst 2))
(define-fun let206!p () (Poly Int) (PMul let205!p let89!p))
(define-fun let86!p () (Poly Int) (PConst 4))
(define-fun let204!p () (Poly Int) (PMul let203!p let86!p))
(define-fun let83!p () (Poly Int) (PConst 8))
(define-fun let202!p () (Poly Int) (PMul let201!p let83!p))
(define-fun let80!p () (Poly Int) (PConst 16))
(define-fun let200!p () (Poly Int) (PMul let199!p let80!p))
(define-fun let77!p () (Poly Int) (PConst 32))
(define-fun let198!p () (Poly Int) (PMul let197!p let77!p))
(define-fun let74!p () (Poly Int) (PConst 64))
(define-fun let196!p () (Poly Int) (PMul let195!p let74!p))
(define-fun let71!p () (Poly Int) (PConst 128))
(define-fun let194!p () (Poly Int) (PMul let193!p let71!p))
(define-fun let68!p () (Poly Int) (PConst 256))
(define-fun let192!p () (Poly Int) (PMul let191!p let68!p))
(define-fun let65!p () (Poly Int) (PConst 512))
(define-fun let190!p () (Poly Int) (PMul let189!p let65!p))
(define-fun let62!p () (Poly Int) (PConst 1024))
(define-fun let188!p () (Poly Int) (PMul let187!p let62!p))
(define-fun let59!p () (Poly Int) (PConst 2048))
(define-fun let186!p () (Poly Int) (PMul let185!p let59!p))
(define-fun let56!p () (Poly Int) (PConst 4096))
(define-fun let184!p () (Poly Int) (PMul let183!p let56!p))
(define-fun let53!p () (Poly Int) (PConst 8192))
(define-fun let182!p () (Poly Int) (PMul let181!p let53!p))
(define-fun let50!p () (Poly Int) (PConst 16384))
(define-fun let180!p () (Poly Int) (PMul let179!p let50!p))
(define-fun let47!p () (Poly Int) (PConst 32768))
(define-fun let178!p () (Poly Int) (PMul let177!p let47!p))
(define-fun let44!p () (Poly Int) (PConst 65536))
(define-fun let176!p () (Poly Int) (PMul let175!p let44!p))
(define-fun let41!p () (Poly Int) (PConst 131072))
(define-fun let174!p () (Poly Int) (PMul let173!p let41!p))
(define-fun let38!p () (Poly Int) (PConst 262144))
(define-fun let172!p () (Poly Int) (PMul let171!p let38!p))
(define-fun let35!p () (Poly Int) (PConst 524288))
(define-fun let170!p () (Poly Int) (PMul let169!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 1048576))
(define-fun let168!p () (Poly Int) (PMul let167!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 2097152))
(define-fun let166!p () (Poly Int) (PMul let165!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 4194304))
(define-fun let164!p () (Poly Int) (PMul let163!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 8388608))
(define-fun let162!p () (Poly Int) (PMul let161!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 16777216))
(define-fun let160!p () (Poly Int) (PMul let159!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 33554432))
(define-fun let158!p () (Poly Int) (PMul let157!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 67108864))
(define-fun let156!p () (Poly Int) (PMul let155!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 134217728))
(define-fun let154!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let208!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let207!p let206!p) let204!p) let202!p) let200!p) let198!p) let196!p) let194!p) let192!p) let190!p) let188!p) let186!p) let184!p) let182!p) let180!p) let178!p) let176!p) let174!p) let172!p) let170!p) let168!p) let166!p) let164!p) let162!p) let160!p) let158!p) let156!p) let154!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let152!p () (Poly Int) (PNeg let7!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd let4!p let152!p) let10!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf28_cmp_bit0))
(define-fun let149!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf29_cmp_bit1))
(define-fun let147!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf30_cmp_bit2))
(define-fun let145!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf31_cmp_bit3))
(define-fun let143!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf32_cmp_bit4))
(define-fun let141!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf33_cmp_bit5))
(define-fun let139!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf34_cmp_bit6))
(define-fun let137!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf35_cmp_bit7))
(define-fun let135!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf36_cmp_bit8))
(define-fun let133!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf37_cmp_bit9))
(define-fun let131!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf38_cmp_bit10))
(define-fun let129!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf39_cmp_bit11))
(define-fun let127!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf40_cmp_bit12))
(define-fun let125!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf41_cmp_bit13))
(define-fun let123!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf42_cmp_bit14))
(define-fun let121!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf43_cmp_bit15))
(define-fun let119!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf44_cmp_bit16))
(define-fun let117!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf45_cmp_bit17))
(define-fun let115!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf46_cmp_bit18))
(define-fun let113!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf47_cmp_bit19))
(define-fun let111!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf48_cmp_bit20))
(define-fun let109!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf49_cmp_bit21))
(define-fun let107!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf50_cmp_bit22))
(define-fun let105!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf51_cmp_bit23))
(define-fun let103!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf52_cmp_bit24))
(define-fun let101!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf53_cmp_bit25))
(define-fun let99!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf54_cmp_bit26))
(define-fun let97!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf55_cmp_bit27))
(define-fun let95!p () (Poly Int) (PMul let0!p let0!p))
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
(define-fun let93!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let92!p let91!p) let88!p) let85!p) let82!p) let79!p) let76!p) let73!p) let70!p) let67!p) let64!p) let61!p) let58!p) let55!p) let52!p) let49!p) let46!p) let43!p) let40!p) let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let6!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let3!p let11!p) let10!p))
; native part
(assert (>= fresh_pf55_cmp_bit27 0)) ; native 0
(assert (< fresh_pf55_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf27_cmp_bit27 0)) ; native 2
(assert (< fresh_pf27_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf54_cmp_bit26 0)) ; native 12
(assert (< fresh_pf54_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf53_cmp_bit25 0)) ; native 14
(assert (< fresh_pf53_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf52_cmp_bit24 0)) ; native 16
(assert (< fresh_pf52_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf51_cmp_bit23 0)) ; native 18
(assert (< fresh_pf51_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf50_cmp_bit22 0)) ; native 20
(assert (< fresh_pf50_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf49_cmp_bit21 0)) ; native 22
(assert (< fresh_pf49_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf48_cmp_bit20 0)) ; native 24
(assert (< fresh_pf48_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf47_cmp_bit19 0)) ; native 26
(assert (< fresh_pf47_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf46_cmp_bit18 0)) ; native 28
(assert (< fresh_pf46_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf45_cmp_bit17 0)) ; native 30
(assert (< fresh_pf45_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf44_cmp_bit16 0)) ; native 32
(assert (< fresh_pf44_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf43_cmp_bit15 0)) ; native 34
(assert (< fresh_pf43_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf42_cmp_bit14 0)) ; native 36
(assert (< fresh_pf42_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf41_cmp_bit13 0)) ; native 38
(assert (< fresh_pf41_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf40_cmp_bit12 0)) ; native 40
(assert (< fresh_pf40_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf39_cmp_bit11 0)) ; native 42
(assert (< fresh_pf39_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf38_cmp_bit10 0)) ; native 44
(assert (< fresh_pf38_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf37_cmp_bit9 0)) ; native 46
(assert (< fresh_pf37_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf36_cmp_bit8 0)) ; native 48
(assert (< fresh_pf36_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf35_cmp_bit7 0)) ; native 50
(assert (< fresh_pf35_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf34_cmp_bit6 0)) ; native 52
(assert (< fresh_pf34_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf33_cmp_bit5 0)) ; native 54
(assert (< fresh_pf33_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf32_cmp_bit4 0)) ; native 56
(assert (< fresh_pf32_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf31_cmp_bit3 0)) ; native 58
(assert (< fresh_pf31_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf30_cmp_bit2 0)) ; native 60
(assert (< fresh_pf30_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf29_cmp_bit1 0)) ; native 62
(assert (< fresh_pf29_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf28_cmp_bit0 0)) ; native 64
(assert (< fresh_pf28_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf26_cmp_bit26 0)) ; native 66
(assert (< fresh_pf26_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf25_cmp_bit25 0)) ; native 68
(assert (< fresh_pf25_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf24_cmp_bit24 0)) ; native 70
(assert (< fresh_pf24_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 72
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 74
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 76
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 78
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 80
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 82
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 84
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 86
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 88
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 90
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 92
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 94
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 96
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 98
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 100
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 102
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 104
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 106
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 108
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 110
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 112
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 114
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 116
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 118
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert let265) ; native 120
(assert let263) ; native 121
(assert let261) ; native 122
(assert let259) ; native 123
(assert let257) ; native 124
(assert let255) ; native 125
(assert let253) ; native 126
(assert let251) ; native 127
(assert let249) ; native 128
(assert let247) ; native 129
(assert let245) ; native 130
(assert let243) ; native 131
(assert let241) ; native 132
(assert let239) ; native 133
(assert let237) ; native 134
(assert let235) ; native 135
(assert let233) ; native 136
(assert let231) ; native 137
(assert let229) ; native 138
(assert let227) ; native 139
(assert let225) ; native 140
(assert let223) ; native 141
(assert let221) ; native 142
(assert let219) ; native 143
(assert let217) ; native 144
(assert let215) ; native 145
(assert let213) ; native 146
(assert let211) ; native 147
(assert let209) ; native 148
(assert let150) ; native 149
(assert let148) ; native 150
(assert let146) ; native 151
(assert let144) ; native 152
(assert let142) ; native 153
(assert let140) ; native 154
(assert let138) ; native 155
(assert let136) ; native 156
(assert let134) ; native 157
(assert let132) ; native 158
(assert let130) ; native 159
(assert let128) ; native 160
(assert let126) ; native 161
(assert let124) ; native 162
(assert let122) ; native 163
(assert let120) ; native 164
(assert let118) ; native 165
(assert let116) ; native 166
(assert let114) ; native 167
(assert let112) ; native 168
(assert let110) ; native 169
(assert let108) ; native 170
(assert let106) ; native 171
(assert let104) ; native 172
(assert let102) ; native 173
(assert let100) ; native 174
(assert let98) ; native 175
(assert let96) ; native 176
(assert let94) ; native 177
(assert let8) ; native 178
(assert let5) ; native 179
(assert (not let2)) ; native 180
; algebraic part
(assert (eqmodP1 let264!p let207!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let262!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let260!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let258!p let201!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let256!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let254!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let252!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let250!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let248!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let246!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let244!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let242!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let240!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let238!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let236!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let234!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let232!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let230!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let228!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let226!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let224!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let222!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let220!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let218!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let216!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let214!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let212!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let210!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let208!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let149!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let147!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let145!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let143!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let141!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let139!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let137!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let135!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let133!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let131!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let129!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let127!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let125!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let123!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let121!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let119!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let117!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let115!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let113!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let111!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let109!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let107!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let105!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let103!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let101!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let99!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let97!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let95!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let93!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 180
(check-sat)
(exit)
