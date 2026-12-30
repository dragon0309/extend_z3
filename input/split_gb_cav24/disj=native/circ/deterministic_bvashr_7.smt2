; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvashr_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 120/0/120/0; selectors 0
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
(declare-fun fresh_pf18_shift_bit0 () Int)
(declare-fun fresh_pf19_shift_bit1 () Int)
(declare-fun fresh_pf20_shift_bit2 () Int)
(declare-fun fresh_pf21_shift_bit3 () Int)
(declare-fun fresh_pf22_shift_bit4 () Int)
(declare-fun fresh_pf23_shift_bit5 () Int)
(declare-fun fresh_pf24_shift_bit6 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf17_is_zero () Int)
(declare-fun fresh_pf31_shift_bit13 () Int)
(declare-fun fresh_pf30_shift_bit12 () Int)
(declare-fun fresh_pf29_shift_bit11 () Int)
(declare-fun fresh_pf28_shift_bit10 () Int)
(declare-fun fresh_pf27_shift_bit9 () Int)
(declare-fun fresh_pf26_shift_bit8 () Int)
(declare-fun fresh_pf25_shift_bit7 () Int)
(declare-fun fresh_pf16_is_zero_inv () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int 64)
(define-fun let1 () Int fresh_pf18_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 32)
(define-fun let4 () Int fresh_pf19_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 16)
(define-fun let7 () Int fresh_pf20_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 8)
(define-fun let10 () Int fresh_pf21_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 4)
(define-fun let13 () Int fresh_pf22_shift_bit4)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 2)
(define-fun let16 () Int fresh_pf23_shift_bit5)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int fresh_pf24_shift_bit6)
(define-fun let19 () Int (+ let18 let17 let14 let11 let8 let5 let2))
(define-fun let20 () Int fresh_pf2_shift_bit0)
(define-fun let21 () Int (* let20 let0))
(define-fun let22 () Int fresh_pf3_shift_bit1)
(define-fun let23 () Int (* let22 let3))
(define-fun let24 () Int fresh_pf4_shift_bit2)
(define-fun let25 () Int (* let24 let6))
(define-fun let26 () Int fresh_pf5_shift_bit3)
(define-fun let27 () Int (* let26 let9))
(define-fun let28 () Int fresh_pf6_shift_bit4)
(define-fun let29 () Int (* let28 let12))
(define-fun let30 () Int fresh_pf7_shift_bit5)
(define-fun let31 () Int (* let30 let15))
(define-fun let32 () Int fresh_pf8_shift_bit6)
(define-fun let33 () Int (+ let32 let31 let29 let27 let25 let23 let21))
(define-fun let34 () Bool (= (mod (- let33 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int b_def_2_bit6)
(define-fun let36 () Int b_def_1_bit6)
(define-fun let37 () Bool (= (mod (- let36 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int b_def_2_bit5)
(define-fun let39 () Int b_def_1_bit5)
(define-fun let40 () Bool (= (mod (- let39 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int b_def_2_bit4)
(define-fun let42 () Int b_def_1_bit4)
(define-fun let43 () Bool (= (mod (- let42 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int b_def_2_bit3)
(define-fun let45 () Int b_def_1_bit3)
(define-fun let46 () Bool (= (mod (- let45 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int b_def_2_bit2)
(define-fun let48 () Int b_def_1_bit2)
(define-fun let49 () Bool (= (mod (- let48 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int b_def_2_bit1)
(define-fun let51 () Int b_def_1_bit1)
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int b_def_2_bit0)
(define-fun let54 () Int b_def_1_bit0)
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let52 let49 let46 let43 let40 let37))
(define-fun let57 () Int a_def_2_bit6)
(define-fun let58 () Int a_def_1_bit6)
(define-fun let59 () Bool (= (mod (- let58 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int a_def_2_bit5)
(define-fun let61 () Int a_def_1_bit5)
(define-fun let62 () Bool (= (mod (- let61 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int a_def_2_bit4)
(define-fun let64 () Int a_def_1_bit4)
(define-fun let65 () Bool (= (mod (- let64 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int a_def_2_bit3)
(define-fun let67 () Int a_def_1_bit3)
(define-fun let68 () Bool (= (mod (- let67 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int a_def_2_bit2)
(define-fun let70 () Int a_def_1_bit2)
(define-fun let71 () Bool (= (mod (- let70 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int a_def_2_bit1)
(define-fun let73 () Int a_def_1_bit1)
(define-fun let74 () Bool (= (mod (- let73 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int a_def_2_bit0)
(define-fun let76 () Int a_def_1_bit0)
(define-fun let77 () Bool (= (mod (- let76 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Bool (and let77 let74 let71 let68 let65 let62 let59))
(define-fun let79 () Bool (and let78 let56))
(define-fun let80 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let81 () Int (- let57))
(define-fun let82 () Int (* let57 let15))
(define-fun let83 () Int (+ let82 let81))
(define-fun let84 () Int (* let53 let83))
(define-fun let85 () Int (+ let84 let57))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (* let85 let12))
(define-fun let88 () Int (+ let87 let86))
(define-fun let89 () Int (* let50 let88))
(define-fun let90 () Int (+ let89 let85))
(define-fun let91 () Int (- let90))
(define-fun let92 () Int (* let90 let6))
(define-fun let93 () Int (+ let92 let91))
(define-fun let94 () Int (* let47 let93))
(define-fun let95 () Int (+ let94 let90))
(define-fun let96 () Int (+ let95 let80))
(define-fun let97 () Int (* let57 let96))
(define-fun let98 () Int (* let75 let0))
(define-fun let99 () Int (* let72 let3))
(define-fun let100 () Int (* let69 let6))
(define-fun let101 () Int (* let66 let9))
(define-fun let102 () Int (* let63 let12))
(define-fun let103 () Int (* let60 let15))
(define-fun let104 () Int (+ let57 let103 let102 let101 let100 let99 let98))
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (* let104 let15))
(define-fun let107 () Int (+ let106 let105))
(define-fun let108 () Int (* let53 let107))
(define-fun let109 () Int (+ let108 let104))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (* let109 let12))
(define-fun let112 () Int (+ let111 let110))
(define-fun let113 () Int (* let50 let112))
(define-fun let114 () Int (+ let113 let109))
(define-fun let115 () Int (- let114))
(define-fun let116 () Int (* let114 let6))
(define-fun let117 () Int (+ let116 let115))
(define-fun let118 () Int (* let47 let117))
(define-fun let119 () Int (+ let118 let114))
(define-fun let120 () Int (+ let119 let97))
(define-fun let121 () Int (- let120))
(define-fun let122 () Int 127)
(define-fun let123 () Int (* let57 let122))
(define-fun let124 () Int (+ let123 let121))
(define-fun let125 () Int 1)
(define-fun let126 () Int fresh_pf17_is_zero)
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (+ let127 let125))
(define-fun let129 () Int (* let128 let124))
(define-fun let130 () Int (+ let129 let120))
(define-fun let131 () Int 8192)
(define-fun let132 () Int fresh_pf31_shift_bit13)
(define-fun let133 () Int (* let132 let131))
(define-fun let134 () Int 4096)
(define-fun let135 () Int fresh_pf30_shift_bit12)
(define-fun let136 () Int (* let135 let134))
(define-fun let137 () Int 2048)
(define-fun let138 () Int fresh_pf29_shift_bit11)
(define-fun let139 () Int (* let138 let137))
(define-fun let140 () Int 1024)
(define-fun let141 () Int fresh_pf28_shift_bit10)
(define-fun let142 () Int (* let141 let140))
(define-fun let143 () Int 512)
(define-fun let144 () Int fresh_pf27_shift_bit9)
(define-fun let145 () Int (* let144 let143))
(define-fun let146 () Int 256)
(define-fun let147 () Int fresh_pf26_shift_bit8)
(define-fun let148 () Int (* let147 let146))
(define-fun let149 () Int 128)
(define-fun let150 () Int fresh_pf25_shift_bit7)
(define-fun let151 () Int (* let150 let149))
(define-fun let152 () Int (* let18 let0))
(define-fun let153 () Int (* let16 let3))
(define-fun let154 () Int (* let13 let6))
(define-fun let155 () Int (* let7 let12))
(define-fun let156 () Int (* let4 let15))
(define-fun let157 () Int (+ let1 let156 let155 let11 let154 let153 let152 let151 let148 let145 let142 let139 let136 let133))
(define-fun let158 () Bool (= (mod (- let157 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let132 let132))
(define-fun let160 () Bool (= (mod (- let159 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let135 let135))
(define-fun let162 () Bool (= (mod (- let161 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let138 let138))
(define-fun let164 () Bool (= (mod (- let163 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let141 let141))
(define-fun let166 () Bool (= (mod (- let165 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let144 let144))
(define-fun let168 () Bool (= (mod (- let167 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let147 let147))
(define-fun let170 () Bool (= (mod (- let169 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let150 let150))
(define-fun let172 () Bool (= (mod (- let171 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let18 let18))
(define-fun let174 () Bool (= (mod (- let173 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let16 let16))
(define-fun let176 () Bool (= (mod (- let175 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let13 let13))
(define-fun let178 () Bool (= (mod (- let177 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let10 let10))
(define-fun let180 () Bool (= (mod (- let179 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let7 let7))
(define-fun let182 () Bool (= (mod (- let181 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let4 let4))
(define-fun let184 () Bool (= (mod (- let183 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let1 let1))
(define-fun let186 () Bool (= (mod (- let185 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int 0)
(define-fun let188 () Int (+ let44 let41 let38 let35))
(define-fun let189 () Int (* let126 let188))
(define-fun let190 () Bool (= (mod (- let189 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int fresh_pf16_is_zero_inv)
(define-fun let192 () Int (* let191 let188))
(define-fun let193 () Bool (= (mod (- let192 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Bool (and let193 let190 let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158))
(define-fun let195 () Int (- let58))
(define-fun let196 () Int (* let58 let15))
(define-fun let197 () Int (+ let196 let195))
(define-fun let198 () Int (* let54 let197))
(define-fun let199 () Int (+ let198 let58))
(define-fun let200 () Int (- let199))
(define-fun let201 () Int (* let199 let12))
(define-fun let202 () Int (+ let201 let200))
(define-fun let203 () Int (* let51 let202))
(define-fun let204 () Int (+ let203 let199))
(define-fun let205 () Int (- let204))
(define-fun let206 () Int (* let204 let6))
(define-fun let207 () Int (+ let206 let205))
(define-fun let208 () Int (* let48 let207))
(define-fun let209 () Int (+ let208 let204))
(define-fun let210 () Int (+ let209 let80))
(define-fun let211 () Int (* let58 let210))
(define-fun let212 () Int (* let76 let0))
(define-fun let213 () Int (* let73 let3))
(define-fun let214 () Int (* let70 let6))
(define-fun let215 () Int (* let67 let9))
(define-fun let216 () Int (* let64 let12))
(define-fun let217 () Int (* let61 let15))
(define-fun let218 () Int (+ let58 let217 let216 let215 let214 let213 let212))
(define-fun let219 () Int (- let218))
(define-fun let220 () Int (* let218 let15))
(define-fun let221 () Int (+ let220 let219))
(define-fun let222 () Int (* let54 let221))
(define-fun let223 () Int (+ let222 let218))
(define-fun let224 () Int (- let223))
(define-fun let225 () Int (* let223 let12))
(define-fun let226 () Int (+ let225 let224))
(define-fun let227 () Int (* let51 let226))
(define-fun let228 () Int (+ let227 let223))
(define-fun let229 () Int (- let228))
(define-fun let230 () Int (* let228 let6))
(define-fun let231 () Int (+ let230 let229))
(define-fun let232 () Int (* let48 let231))
(define-fun let233 () Int (+ let232 let228))
(define-fun let234 () Int (+ let233 let211))
(define-fun let235 () Int (- let234))
(define-fun let236 () Int (* let58 let122))
(define-fun let237 () Int (+ let236 let235))
(define-fun let238 () Int fresh_pf1_is_zero)
(define-fun let239 () Int (- let238))
(define-fun let240 () Int (+ let239 let125))
(define-fun let241 () Int (* let240 let237))
(define-fun let242 () Int (+ let241 let234))
(define-fun let243 () Int fresh_pf15_shift_bit13)
(define-fun let244 () Int (* let243 let131))
(define-fun let245 () Int fresh_pf14_shift_bit12)
(define-fun let246 () Int (* let245 let134))
(define-fun let247 () Int fresh_pf13_shift_bit11)
(define-fun let248 () Int (* let247 let137))
(define-fun let249 () Int fresh_pf12_shift_bit10)
(define-fun let250 () Int (* let249 let140))
(define-fun let251 () Int fresh_pf11_shift_bit9)
(define-fun let252 () Int (* let251 let143))
(define-fun let253 () Int fresh_pf10_shift_bit8)
(define-fun let254 () Int (* let253 let146))
(define-fun let255 () Int fresh_pf9_shift_bit7)
(define-fun let256 () Int (* let255 let149))
(define-fun let257 () Int (* let32 let0))
(define-fun let258 () Int (* let30 let3))
(define-fun let259 () Int (* let28 let6))
(define-fun let260 () Int (* let24 let12))
(define-fun let261 () Int (* let22 let15))
(define-fun let262 () Int (+ let20 let261 let260 let27 let259 let258 let257 let256 let254 let252 let250 let248 let246 let244))
(define-fun let263 () Bool (= (mod (- let262 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let243 let243))
(define-fun let265 () Bool (= (mod (- let264 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let245 let245))
(define-fun let267 () Bool (= (mod (- let266 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let247 let247))
(define-fun let269 () Bool (= (mod (- let268 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let249 let249))
(define-fun let271 () Bool (= (mod (- let270 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let251 let251))
(define-fun let273 () Bool (= (mod (- let272 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let253 let253))
(define-fun let275 () Bool (= (mod (- let274 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let255 let255))
(define-fun let277 () Bool (= (mod (- let276 let255) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let32 let32))
(define-fun let279 () Bool (= (mod (- let278 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let30 let30))
(define-fun let281 () Bool (= (mod (- let280 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let28 let28))
(define-fun let283 () Bool (= (mod (- let282 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let26 let26))
(define-fun let285 () Bool (= (mod (- let284 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let24 let24))
(define-fun let287 () Bool (= (mod (- let286 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let22 let22))
(define-fun let289 () Bool (= (mod (- let288 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let20 let20))
(define-fun let291 () Bool (= (mod (- let290 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (+ let45 let42 let39 let36))
(define-fun let293 () Int (* let238 let292))
(define-fun let294 () Bool (= (mod (- let293 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int fresh_pf0_is_zero_inv)
(define-fun let296 () Int (* let295 let292))
(define-fun let297 () Bool (= (mod (- let296 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Bool (and let297 let294 let291 let289 let287 let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263))
(define-fun let299 () Bool (and let298 let194 let79))
(define-fun let300 () Bool (=> let299 let34))
(define-fun let301 () Bool (not let300))
(define-fun let295!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let45!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let42!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let39!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let36!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let292!p () (Poly Int) (PAdd (PAdd (PAdd let45!p let42!p) let39!p) let36!p))
(define-fun let296!p () (Poly Int) (PMul let295!p let292!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let239!p () (Poly Int) (PNeg let238!p))
(define-fun let125!p () (Poly Int) (PConst 1))
(define-fun let240!p () (Poly Int) (PAdd let239!p let125!p))
(define-fun let293!p () (Poly Int) (PMul let238!p let292!p))
(define-fun let187!p () (Poly Int) (PConst 0))
(define-fun let20!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let290!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let288!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let286!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let284!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let282!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let280!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let278!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let255!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let276!p () (Poly Int) (PMul let255!p let255!p))
(define-fun let253!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let274!p () (Poly Int) (PMul let253!p let253!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let272!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let249!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let270!p () (Poly Int) (PMul let249!p let249!p))
(define-fun let247!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let268!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let266!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let264!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let15!p () (Poly Int) (PConst 2))
(define-fun let261!p () (Poly Int) (PMul let22!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 4))
(define-fun let260!p () (Poly Int) (PMul let24!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 8))
(define-fun let27!p () (Poly Int) (PMul let26!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 16))
(define-fun let259!p () (Poly Int) (PMul let28!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 32))
(define-fun let258!p () (Poly Int) (PMul let30!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 64))
(define-fun let257!p () (Poly Int) (PMul let32!p let0!p))
(define-fun let149!p () (Poly Int) (PConst 128))
(define-fun let256!p () (Poly Int) (PMul let255!p let149!p))
(define-fun let146!p () (Poly Int) (PConst 256))
(define-fun let254!p () (Poly Int) (PMul let253!p let146!p))
(define-fun let143!p () (Poly Int) (PConst 512))
(define-fun let252!p () (Poly Int) (PMul let251!p let143!p))
(define-fun let140!p () (Poly Int) (PConst 1024))
(define-fun let250!p () (Poly Int) (PMul let249!p let140!p))
(define-fun let137!p () (Poly Int) (PConst 2048))
(define-fun let248!p () (Poly Int) (PMul let247!p let137!p))
(define-fun let134!p () (Poly Int) (PConst 4096))
(define-fun let246!p () (Poly Int) (PMul let245!p let134!p))
(define-fun let131!p () (Poly Int) (PConst 8192))
(define-fun let244!p () (Poly Int) (PMul let243!p let131!p))
(define-fun let262!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let20!p let261!p) let260!p) let27!p) let259!p) let258!p) let257!p) let256!p) let254!p) let252!p) let250!p) let248!p) let246!p) let244!p))
(define-fun let58!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let122!p () (Poly Int) (PConst 127))
(define-fun let236!p () (Poly Int) (PMul let58!p let122!p))
(define-fun let48!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let51!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let54!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let61!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let217!p () (Poly Int) (PMul let61!p let15!p))
(define-fun let64!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let216!p () (Poly Int) (PMul let64!p let12!p))
(define-fun let67!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let215!p () (Poly Int) (PMul let67!p let9!p))
(define-fun let70!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let214!p () (Poly Int) (PMul let70!p let6!p))
(define-fun let73!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let213!p () (Poly Int) (PMul let73!p let3!p))
(define-fun let76!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let212!p () (Poly Int) (PMul let76!p let0!p))
(define-fun let218!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let58!p let217!p) let216!p) let215!p) let214!p) let213!p) let212!p))
(define-fun let220!p () (Poly Int) (PMul let218!p let15!p))
(define-fun let219!p () (Poly Int) (PNeg let218!p))
(define-fun let221!p () (Poly Int) (PAdd let220!p let219!p))
(define-fun let222!p () (Poly Int) (PMul let54!p let221!p))
(define-fun let223!p () (Poly Int) (PAdd let222!p let218!p))
(define-fun let225!p () (Poly Int) (PMul let223!p let12!p))
(define-fun let224!p () (Poly Int) (PNeg let223!p))
(define-fun let226!p () (Poly Int) (PAdd let225!p let224!p))
(define-fun let227!p () (Poly Int) (PMul let51!p let226!p))
(define-fun let228!p () (Poly Int) (PAdd let227!p let223!p))
(define-fun let230!p () (Poly Int) (PMul let228!p let6!p))
(define-fun let229!p () (Poly Int) (PNeg let228!p))
(define-fun let231!p () (Poly Int) (PAdd let230!p let229!p))
(define-fun let232!p () (Poly Int) (PMul let48!p let231!p))
(define-fun let233!p () (Poly Int) (PAdd let232!p let228!p))
(define-fun let196!p () (Poly Int) (PMul let58!p let15!p))
(define-fun let195!p () (Poly Int) (PNeg let58!p))
(define-fun let197!p () (Poly Int) (PAdd let196!p let195!p))
(define-fun let198!p () (Poly Int) (PMul let54!p let197!p))
(define-fun let199!p () (Poly Int) (PAdd let198!p let58!p))
(define-fun let201!p () (Poly Int) (PMul let199!p let12!p))
(define-fun let200!p () (Poly Int) (PNeg let199!p))
(define-fun let202!p () (Poly Int) (PAdd let201!p let200!p))
(define-fun let203!p () (Poly Int) (PMul let51!p let202!p))
(define-fun let204!p () (Poly Int) (PAdd let203!p let199!p))
(define-fun let206!p () (Poly Int) (PMul let204!p let6!p))
(define-fun let205!p () (Poly Int) (PNeg let204!p))
(define-fun let207!p () (Poly Int) (PAdd let206!p let205!p))
(define-fun let208!p () (Poly Int) (PMul let48!p let207!p))
(define-fun let209!p () (Poly Int) (PAdd let208!p let204!p))
(define-fun let80!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let210!p () (Poly Int) (PAdd let209!p let80!p))
(define-fun let211!p () (Poly Int) (PMul let58!p let210!p))
(define-fun let234!p () (Poly Int) (PAdd let233!p let211!p))
(define-fun let235!p () (Poly Int) (PNeg let234!p))
(define-fun let237!p () (Poly Int) (PAdd let236!p let235!p))
(define-fun let241!p () (Poly Int) (PMul let240!p let237!p))
(define-fun let242!p () (Poly Int) (PAdd let241!p let234!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf16_is_zero_inv))
(define-fun let44!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let41!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let188!p () (Poly Int) (PAdd (PAdd (PAdd let44!p let41!p) let38!p) let35!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let188!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf17_is_zero))
(define-fun let127!p () (Poly Int) (PNeg let126!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let125!p))
(define-fun let189!p () (Poly Int) (PMul let126!p let188!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf18_shift_bit0))
(define-fun let185!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf19_shift_bit1))
(define-fun let183!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf20_shift_bit2))
(define-fun let181!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf21_shift_bit3))
(define-fun let179!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf22_shift_bit4))
(define-fun let177!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf23_shift_bit5))
(define-fun let175!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf24_shift_bit6))
(define-fun let173!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf25_shift_bit7))
(define-fun let171!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf26_shift_bit8))
(define-fun let169!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf27_shift_bit9))
(define-fun let167!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf28_shift_bit10))
(define-fun let165!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf29_shift_bit11))
(define-fun let163!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf30_shift_bit12))
(define-fun let161!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf31_shift_bit13))
(define-fun let159!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let156!p () (Poly Int) (PMul let4!p let15!p))
(define-fun let155!p () (Poly Int) (PMul let7!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let154!p () (Poly Int) (PMul let13!p let6!p))
(define-fun let153!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let152!p () (Poly Int) (PMul let18!p let0!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let149!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let146!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let143!p))
(define-fun let142!p () (Poly Int) (PMul let141!p let140!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let137!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let134!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let131!p))
(define-fun let157!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let156!p) let155!p) let11!p) let154!p) let153!p) let152!p) let151!p) let148!p) let145!p) let142!p) let139!p) let136!p) let133!p))
(define-fun let57!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let123!p () (Poly Int) (PMul let57!p let122!p))
(define-fun let47!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let50!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let53!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let103!p () (Poly Int) (PMul let60!p let15!p))
(define-fun let63!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let102!p () (Poly Int) (PMul let63!p let12!p))
(define-fun let66!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let101!p () (Poly Int) (PMul let66!p let9!p))
(define-fun let69!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let100!p () (Poly Int) (PMul let69!p let6!p))
(define-fun let72!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let99!p () (Poly Int) (PMul let72!p let3!p))
(define-fun let75!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let98!p () (Poly Int) (PMul let75!p let0!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let57!p let103!p) let102!p) let101!p) let100!p) let99!p) let98!p))
(define-fun let106!p () (Poly Int) (PMul let104!p let15!p))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let105!p))
(define-fun let108!p () (Poly Int) (PMul let53!p let107!p))
(define-fun let109!p () (Poly Int) (PAdd let108!p let104!p))
(define-fun let111!p () (Poly Int) (PMul let109!p let12!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let110!p))
(define-fun let113!p () (Poly Int) (PMul let50!p let112!p))
(define-fun let114!p () (Poly Int) (PAdd let113!p let109!p))
(define-fun let116!p () (Poly Int) (PMul let114!p let6!p))
(define-fun let115!p () (Poly Int) (PNeg let114!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let115!p))
(define-fun let118!p () (Poly Int) (PMul let47!p let117!p))
(define-fun let119!p () (Poly Int) (PAdd let118!p let114!p))
(define-fun let82!p () (Poly Int) (PMul let57!p let15!p))
(define-fun let81!p () (Poly Int) (PNeg let57!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let81!p))
(define-fun let84!p () (Poly Int) (PMul let53!p let83!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let57!p))
(define-fun let87!p () (Poly Int) (PMul let85!p let12!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let86!p))
(define-fun let89!p () (Poly Int) (PMul let50!p let88!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let85!p))
(define-fun let92!p () (Poly Int) (PMul let90!p let6!p))
(define-fun let91!p () (Poly Int) (PNeg let90!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let91!p))
(define-fun let94!p () (Poly Int) (PMul let47!p let93!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let90!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let80!p))
(define-fun let97!p () (Poly Int) (PMul let57!p let96!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let97!p))
(define-fun let121!p () (Poly Int) (PNeg let120!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let121!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let124!p))
(define-fun let130!p () (Poly Int) (PAdd let129!p let120!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let15!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let12!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let6!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let3!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let0!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let29!p) let27!p) let25!p) let23!p) let21!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf18_shift_bit0 0)) ; native 0
(assert (< fresh_pf18_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf19_shift_bit1 0)) ; native 2
(assert (< fresh_pf19_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf20_shift_bit2 0)) ; native 4
(assert (< fresh_pf20_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf21_shift_bit3 0)) ; native 6
(assert (< fresh_pf21_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf22_shift_bit4 0)) ; native 8
(assert (< fresh_pf22_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf23_shift_bit5 0)) ; native 10
(assert (< fresh_pf23_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf24_shift_bit6 0)) ; native 12
(assert (< fresh_pf24_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_shift_bit0 0)) ; native 14
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_shift_bit1 0)) ; native 16
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_shift_bit2 0)) ; native 18
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf5_shift_bit3 0)) ; native 20
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_shift_bit4 0)) ; native 22
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf7_shift_bit5 0)) ; native 24
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf8_shift_bit6 0)) ; native 26
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit6 0)) ; native 28
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit6 0)) ; native 30
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit5 0)) ; native 32
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit5 0)) ; native 34
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit4 0)) ; native 36
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit4 0)) ; native 38
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit3 0)) ; native 40
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit3 0)) ; native 42
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit2 0)) ; native 44
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit2 0)) ; native 46
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit1 0)) ; native 48
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit1 0)) ; native 50
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit0 0)) ; native 52
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit0 0)) ; native 54
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit6 0)) ; native 56
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit6 0)) ; native 58
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit5 0)) ; native 60
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit5 0)) ; native 62
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit4 0)) ; native 64
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit4 0)) ; native 66
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit3 0)) ; native 68
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit3 0)) ; native 70
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit2 0)) ; native 72
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit2 0)) ; native 74
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit1 0)) ; native 76
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit1 0)) ; native 78
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit0 0)) ; native 80
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit0 0)) ; native 82
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf17_is_zero 0)) ; native 84
(assert (< fresh_pf17_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf31_shift_bit13 0)) ; native 86
(assert (< fresh_pf31_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf30_shift_bit12 0)) ; native 88
(assert (< fresh_pf30_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf29_shift_bit11 0)) ; native 90
(assert (< fresh_pf29_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf28_shift_bit10 0)) ; native 92
(assert (< fresh_pf28_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf27_shift_bit9 0)) ; native 94
(assert (< fresh_pf27_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf26_shift_bit8 0)) ; native 96
(assert (< fresh_pf26_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf25_shift_bit7 0)) ; native 98
(assert (< fresh_pf25_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf16_is_zero_inv 0)) ; native 100
(assert (< fresh_pf16_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf1_is_zero 0)) ; native 102
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf15_shift_bit13 0)) ; native 104
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf14_shift_bit12 0)) ; native 106
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf13_shift_bit11 0)) ; native 108
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf12_shift_bit10 0)) ; native 110
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf11_shift_bit9 0)) ; native 112
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf10_shift_bit8 0)) ; native 114
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf9_shift_bit7 0)) ; native 116
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 118
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert let297) ; native 120
(assert let294) ; native 121
(assert let291) ; native 122
(assert let289) ; native 123
(assert let287) ; native 124
(assert let285) ; native 125
(assert let283) ; native 126
(assert let281) ; native 127
(assert let279) ; native 128
(assert let277) ; native 129
(assert let275) ; native 130
(assert let273) ; native 131
(assert let271) ; native 132
(assert let269) ; native 133
(assert let267) ; native 134
(assert let265) ; native 135
(assert let263) ; native 136
(assert let193) ; native 137
(assert let190) ; native 138
(assert let186) ; native 139
(assert let184) ; native 140
(assert let182) ; native 141
(assert let180) ; native 142
(assert let178) ; native 143
(assert let176) ; native 144
(assert let174) ; native 145
(assert let172) ; native 146
(assert let170) ; native 147
(assert let168) ; native 148
(assert let166) ; native 149
(assert let164) ; native 150
(assert let162) ; native 151
(assert let160) ; native 152
(assert let158) ; native 153
(assert let77) ; native 154
(assert let74) ; native 155
(assert let71) ; native 156
(assert let68) ; native 157
(assert let65) ; native 158
(assert let62) ; native 159
(assert let59) ; native 160
(assert let55) ; native 161
(assert let52) ; native 162
(assert let49) ; native 163
(assert let46) ; native 164
(assert let43) ; native 165
(assert let40) ; native 166
(assert let37) ; native 167
(assert (not let34)) ; native 168
; algebraic part
(assert (eqmodP1 let296!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let293!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let290!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let288!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let286!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let284!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let282!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let280!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let278!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let276!p let255!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let274!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let272!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let270!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let268!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let266!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let264!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let262!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let192!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let189!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let185!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let183!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let181!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let179!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let177!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let175!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let173!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let171!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let169!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let167!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let165!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let163!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let161!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let159!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let157!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let76!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let73!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let70!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let67!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let64!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let61!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let58!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let48!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let45!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let42!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let39!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let36!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (not (eqmodP1 let33!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 168
(check-sat)
(exit)
