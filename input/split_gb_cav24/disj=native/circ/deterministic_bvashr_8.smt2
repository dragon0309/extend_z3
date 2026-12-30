; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvashr_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 52/52/52/52 disj 0/0/0/0 neg 1/1/1/1 other 132/0/132/0; selectors 0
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
(declare-fun fresh_pf19_shift_bit0 () Int)
(declare-fun fresh_pf20_shift_bit1 () Int)
(declare-fun fresh_pf21_shift_bit2 () Int)
(declare-fun fresh_pf22_shift_bit3 () Int)
(declare-fun fresh_pf23_shift_bit4 () Int)
(declare-fun fresh_pf24_shift_bit5 () Int)
(declare-fun fresh_pf25_shift_bit6 () Int)
(declare-fun fresh_pf26_shift_bit7 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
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
(declare-fun a_def_2_bit7 () Int)
(declare-fun a_def_1_bit7 () Int)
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
(declare-fun fresh_pf18_is_zero () Int)
(declare-fun fresh_pf33_shift_bit14 () Int)
(declare-fun fresh_pf32_shift_bit13 () Int)
(declare-fun fresh_pf31_shift_bit12 () Int)
(declare-fun fresh_pf30_shift_bit11 () Int)
(declare-fun fresh_pf29_shift_bit10 () Int)
(declare-fun fresh_pf28_shift_bit9 () Int)
(declare-fun fresh_pf27_shift_bit8 () Int)
(declare-fun fresh_pf17_is_zero_inv () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int fresh_pf19_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 64)
(define-fun let4 () Int fresh_pf20_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 32)
(define-fun let7 () Int fresh_pf21_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 16)
(define-fun let10 () Int fresh_pf22_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 8)
(define-fun let13 () Int fresh_pf23_shift_bit4)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 4)
(define-fun let16 () Int fresh_pf24_shift_bit5)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 2)
(define-fun let19 () Int fresh_pf25_shift_bit6)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int fresh_pf26_shift_bit7)
(define-fun let22 () Int (+ let21 let20 let17 let14 let11 let8 let5 let2))
(define-fun let23 () Int fresh_pf2_shift_bit0)
(define-fun let24 () Int (* let23 let0))
(define-fun let25 () Int fresh_pf3_shift_bit1)
(define-fun let26 () Int (* let25 let3))
(define-fun let27 () Int fresh_pf4_shift_bit2)
(define-fun let28 () Int (* let27 let6))
(define-fun let29 () Int fresh_pf5_shift_bit3)
(define-fun let30 () Int (* let29 let9))
(define-fun let31 () Int fresh_pf6_shift_bit4)
(define-fun let32 () Int (* let31 let12))
(define-fun let33 () Int fresh_pf7_shift_bit5)
(define-fun let34 () Int (* let33 let15))
(define-fun let35 () Int fresh_pf8_shift_bit6)
(define-fun let36 () Int (* let35 let18))
(define-fun let37 () Int fresh_pf9_shift_bit7)
(define-fun let38 () Int (+ let37 let36 let34 let32 let30 let28 let26 let24))
(define-fun let39 () Bool (= (mod (- let38 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int b_def_2_bit7)
(define-fun let41 () Int b_def_1_bit7)
(define-fun let42 () Bool (= (mod (- let41 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int b_def_2_bit6)
(define-fun let44 () Int b_def_1_bit6)
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int b_def_2_bit5)
(define-fun let47 () Int b_def_1_bit5)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int b_def_2_bit4)
(define-fun let50 () Int b_def_1_bit4)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int b_def_2_bit3)
(define-fun let53 () Int b_def_1_bit3)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int b_def_2_bit2)
(define-fun let56 () Int b_def_1_bit2)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int b_def_2_bit1)
(define-fun let59 () Int b_def_1_bit1)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int b_def_2_bit0)
(define-fun let62 () Int b_def_1_bit0)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Bool (and let63 let60 let57 let54 let51 let48 let45 let42))
(define-fun let65 () Int a_def_2_bit7)
(define-fun let66 () Int a_def_1_bit7)
(define-fun let67 () Bool (= (mod (- let66 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int a_def_2_bit6)
(define-fun let69 () Int a_def_1_bit6)
(define-fun let70 () Bool (= (mod (- let69 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int a_def_2_bit5)
(define-fun let72 () Int a_def_1_bit5)
(define-fun let73 () Bool (= (mod (- let72 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int a_def_2_bit4)
(define-fun let75 () Int a_def_1_bit4)
(define-fun let76 () Bool (= (mod (- let75 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int a_def_2_bit3)
(define-fun let78 () Int a_def_1_bit3)
(define-fun let79 () Bool (= (mod (- let78 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int a_def_2_bit2)
(define-fun let81 () Int a_def_1_bit2)
(define-fun let82 () Bool (= (mod (- let81 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int a_def_2_bit1)
(define-fun let84 () Int a_def_1_bit1)
(define-fun let85 () Bool (= (mod (- let84 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int a_def_2_bit0)
(define-fun let87 () Int a_def_1_bit0)
(define-fun let88 () Bool (= (mod (- let87 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Bool (and let88 let85 let82 let79 let76 let73 let70 let67))
(define-fun let90 () Bool (and let89 let64))
(define-fun let91 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let92 () Int (- let65))
(define-fun let93 () Int (* let65 let18))
(define-fun let94 () Int (+ let93 let92))
(define-fun let95 () Int (* let61 let94))
(define-fun let96 () Int (+ let95 let65))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (* let96 let15))
(define-fun let99 () Int (+ let98 let97))
(define-fun let100 () Int (* let58 let99))
(define-fun let101 () Int (+ let100 let96))
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (* let101 let9))
(define-fun let104 () Int (+ let103 let102))
(define-fun let105 () Int (* let55 let104))
(define-fun let106 () Int (+ let105 let101))
(define-fun let107 () Int (+ let106 let91))
(define-fun let108 () Int (* let65 let107))
(define-fun let109 () Int (* let86 let0))
(define-fun let110 () Int (* let83 let3))
(define-fun let111 () Int (* let80 let6))
(define-fun let112 () Int (* let77 let9))
(define-fun let113 () Int (* let74 let12))
(define-fun let114 () Int (* let71 let15))
(define-fun let115 () Int (* let68 let18))
(define-fun let116 () Int (+ let65 let115 let114 let113 let112 let111 let110 let109))
(define-fun let117 () Int (- let116))
(define-fun let118 () Int (* let116 let18))
(define-fun let119 () Int (+ let118 let117))
(define-fun let120 () Int (* let61 let119))
(define-fun let121 () Int (+ let120 let116))
(define-fun let122 () Int (- let121))
(define-fun let123 () Int (* let121 let15))
(define-fun let124 () Int (+ let123 let122))
(define-fun let125 () Int (* let58 let124))
(define-fun let126 () Int (+ let125 let121))
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (* let126 let9))
(define-fun let129 () Int (+ let128 let127))
(define-fun let130 () Int (* let55 let129))
(define-fun let131 () Int (+ let130 let126))
(define-fun let132 () Int (+ let131 let108))
(define-fun let133 () Int (- let132))
(define-fun let134 () Int 255)
(define-fun let135 () Int (* let65 let134))
(define-fun let136 () Int (+ let135 let133))
(define-fun let137 () Int 1)
(define-fun let138 () Int fresh_pf18_is_zero)
(define-fun let139 () Int (- let138))
(define-fun let140 () Int (+ let139 let137))
(define-fun let141 () Int (* let140 let136))
(define-fun let142 () Int (+ let141 let132))
(define-fun let143 () Int 16384)
(define-fun let144 () Int fresh_pf33_shift_bit14)
(define-fun let145 () Int (* let144 let143))
(define-fun let146 () Int 8192)
(define-fun let147 () Int fresh_pf32_shift_bit13)
(define-fun let148 () Int (* let147 let146))
(define-fun let149 () Int 4096)
(define-fun let150 () Int fresh_pf31_shift_bit12)
(define-fun let151 () Int (* let150 let149))
(define-fun let152 () Int 2048)
(define-fun let153 () Int fresh_pf30_shift_bit11)
(define-fun let154 () Int (* let153 let152))
(define-fun let155 () Int 1024)
(define-fun let156 () Int fresh_pf29_shift_bit10)
(define-fun let157 () Int (* let156 let155))
(define-fun let158 () Int 512)
(define-fun let159 () Int fresh_pf28_shift_bit9)
(define-fun let160 () Int (* let159 let158))
(define-fun let161 () Int 256)
(define-fun let162 () Int fresh_pf27_shift_bit8)
(define-fun let163 () Int (* let162 let161))
(define-fun let164 () Int (* let21 let0))
(define-fun let165 () Int (* let19 let3))
(define-fun let166 () Int (* let16 let6))
(define-fun let167 () Int (* let13 let9))
(define-fun let168 () Int (* let10 let12))
(define-fun let169 () Int (* let7 let15))
(define-fun let170 () Int (* let4 let18))
(define-fun let171 () Int (+ let1 let170 let169 let168 let167 let166 let165 let164 let163 let160 let157 let154 let151 let148 let145))
(define-fun let172 () Bool (= (mod (- let171 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let144 let144))
(define-fun let174 () Bool (= (mod (- let173 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let147 let147))
(define-fun let176 () Bool (= (mod (- let175 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let150 let150))
(define-fun let178 () Bool (= (mod (- let177 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let153 let153))
(define-fun let180 () Bool (= (mod (- let179 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let156 let156))
(define-fun let182 () Bool (= (mod (- let181 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let159 let159))
(define-fun let184 () Bool (= (mod (- let183 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let162 let162))
(define-fun let186 () Bool (= (mod (- let185 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let21 let21))
(define-fun let188 () Bool (= (mod (- let187 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let19 let19))
(define-fun let190 () Bool (= (mod (- let189 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let16 let16))
(define-fun let192 () Bool (= (mod (- let191 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let13 let13))
(define-fun let194 () Bool (= (mod (- let193 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let10 let10))
(define-fun let196 () Bool (= (mod (- let195 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let7 let7))
(define-fun let198 () Bool (= (mod (- let197 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let4 let4))
(define-fun let200 () Bool (= (mod (- let199 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let1 let1))
(define-fun let202 () Bool (= (mod (- let201 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int 0)
(define-fun let204 () Int (+ let52 let49 let46 let43 let40))
(define-fun let205 () Int (* let138 let204))
(define-fun let206 () Bool (= (mod (- let205 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int fresh_pf17_is_zero_inv)
(define-fun let208 () Int (* let207 let204))
(define-fun let209 () Bool (= (mod (- let208 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Bool (and let209 let206 let202 let200 let198 let196 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172))
(define-fun let211 () Int (- let66))
(define-fun let212 () Int (* let66 let18))
(define-fun let213 () Int (+ let212 let211))
(define-fun let214 () Int (* let62 let213))
(define-fun let215 () Int (+ let214 let66))
(define-fun let216 () Int (- let215))
(define-fun let217 () Int (* let215 let15))
(define-fun let218 () Int (+ let217 let216))
(define-fun let219 () Int (* let59 let218))
(define-fun let220 () Int (+ let219 let215))
(define-fun let221 () Int (- let220))
(define-fun let222 () Int (* let220 let9))
(define-fun let223 () Int (+ let222 let221))
(define-fun let224 () Int (* let56 let223))
(define-fun let225 () Int (+ let224 let220))
(define-fun let226 () Int (+ let225 let91))
(define-fun let227 () Int (* let66 let226))
(define-fun let228 () Int (* let87 let0))
(define-fun let229 () Int (* let84 let3))
(define-fun let230 () Int (* let81 let6))
(define-fun let231 () Int (* let78 let9))
(define-fun let232 () Int (* let75 let12))
(define-fun let233 () Int (* let72 let15))
(define-fun let234 () Int (* let69 let18))
(define-fun let235 () Int (+ let66 let234 let233 let232 let231 let230 let229 let228))
(define-fun let236 () Int (- let235))
(define-fun let237 () Int (* let235 let18))
(define-fun let238 () Int (+ let237 let236))
(define-fun let239 () Int (* let62 let238))
(define-fun let240 () Int (+ let239 let235))
(define-fun let241 () Int (- let240))
(define-fun let242 () Int (* let240 let15))
(define-fun let243 () Int (+ let242 let241))
(define-fun let244 () Int (* let59 let243))
(define-fun let245 () Int (+ let244 let240))
(define-fun let246 () Int (- let245))
(define-fun let247 () Int (* let245 let9))
(define-fun let248 () Int (+ let247 let246))
(define-fun let249 () Int (* let56 let248))
(define-fun let250 () Int (+ let249 let245))
(define-fun let251 () Int (+ let250 let227))
(define-fun let252 () Int (- let251))
(define-fun let253 () Int (* let66 let134))
(define-fun let254 () Int (+ let253 let252))
(define-fun let255 () Int fresh_pf1_is_zero)
(define-fun let256 () Int (- let255))
(define-fun let257 () Int (+ let256 let137))
(define-fun let258 () Int (* let257 let254))
(define-fun let259 () Int (+ let258 let251))
(define-fun let260 () Int fresh_pf16_shift_bit14)
(define-fun let261 () Int (* let260 let143))
(define-fun let262 () Int fresh_pf15_shift_bit13)
(define-fun let263 () Int (* let262 let146))
(define-fun let264 () Int fresh_pf14_shift_bit12)
(define-fun let265 () Int (* let264 let149))
(define-fun let266 () Int fresh_pf13_shift_bit11)
(define-fun let267 () Int (* let266 let152))
(define-fun let268 () Int fresh_pf12_shift_bit10)
(define-fun let269 () Int (* let268 let155))
(define-fun let270 () Int fresh_pf11_shift_bit9)
(define-fun let271 () Int (* let270 let158))
(define-fun let272 () Int fresh_pf10_shift_bit8)
(define-fun let273 () Int (* let272 let161))
(define-fun let274 () Int (* let37 let0))
(define-fun let275 () Int (* let35 let3))
(define-fun let276 () Int (* let33 let6))
(define-fun let277 () Int (* let31 let9))
(define-fun let278 () Int (* let29 let12))
(define-fun let279 () Int (* let27 let15))
(define-fun let280 () Int (* let25 let18))
(define-fun let281 () Int (+ let23 let280 let279 let278 let277 let276 let275 let274 let273 let271 let269 let267 let265 let263 let261))
(define-fun let282 () Bool (= (mod (- let281 let259) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let260 let260))
(define-fun let284 () Bool (= (mod (- let283 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let262 let262))
(define-fun let286 () Bool (= (mod (- let285 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let264 let264))
(define-fun let288 () Bool (= (mod (- let287 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let266 let266))
(define-fun let290 () Bool (= (mod (- let289 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let268 let268))
(define-fun let292 () Bool (= (mod (- let291 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let270 let270))
(define-fun let294 () Bool (= (mod (- let293 let270) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let272 let272))
(define-fun let296 () Bool (= (mod (- let295 let272) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let37 let37))
(define-fun let298 () Bool (= (mod (- let297 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let35 let35))
(define-fun let300 () Bool (= (mod (- let299 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let33 let33))
(define-fun let302 () Bool (= (mod (- let301 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let31 let31))
(define-fun let304 () Bool (= (mod (- let303 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let29 let29))
(define-fun let306 () Bool (= (mod (- let305 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let27 let27))
(define-fun let308 () Bool (= (mod (- let307 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let25 let25))
(define-fun let310 () Bool (= (mod (- let309 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let23 let23))
(define-fun let312 () Bool (= (mod (- let311 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (+ let53 let50 let47 let44 let41))
(define-fun let314 () Int (* let255 let313))
(define-fun let315 () Bool (= (mod (- let314 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Int fresh_pf0_is_zero_inv)
(define-fun let317 () Int (* let316 let313))
(define-fun let318 () Bool (= (mod (- let317 let257) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Bool (and let318 let315 let312 let310 let308 let306 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282))
(define-fun let320 () Bool (and let319 let210 let90))
(define-fun let321 () Bool (=> let320 let39))
(define-fun let322 () Bool (not let321))
(define-fun let316!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let53!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let50!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let47!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let44!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let41!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let313!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let53!p let50!p) let47!p) let44!p) let41!p))
(define-fun let317!p () (Poly Int) (PMul let316!p let313!p))
(define-fun let255!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let256!p () (Poly Int) (PNeg let255!p))
(define-fun let137!p () (Poly Int) (PConst 1))
(define-fun let257!p () (Poly Int) (PAdd let256!p let137!p))
(define-fun let314!p () (Poly Int) (PMul let255!p let313!p))
(define-fun let203!p () (Poly Int) (PConst 0))
(define-fun let23!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let311!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let309!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let307!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let305!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let303!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let301!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let299!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let297!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let272!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let295!p () (Poly Int) (PMul let272!p let272!p))
(define-fun let270!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let293!p () (Poly Int) (PMul let270!p let270!p))
(define-fun let268!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let291!p () (Poly Int) (PMul let268!p let268!p))
(define-fun let266!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let289!p () (Poly Int) (PMul let266!p let266!p))
(define-fun let264!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let287!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let285!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let283!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let280!p () (Poly Int) (PMul let25!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 4))
(define-fun let279!p () (Poly Int) (PMul let27!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 8))
(define-fun let278!p () (Poly Int) (PMul let29!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 16))
(define-fun let277!p () (Poly Int) (PMul let31!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 32))
(define-fun let276!p () (Poly Int) (PMul let33!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 64))
(define-fun let275!p () (Poly Int) (PMul let35!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 128))
(define-fun let274!p () (Poly Int) (PMul let37!p let0!p))
(define-fun let161!p () (Poly Int) (PConst 256))
(define-fun let273!p () (Poly Int) (PMul let272!p let161!p))
(define-fun let158!p () (Poly Int) (PConst 512))
(define-fun let271!p () (Poly Int) (PMul let270!p let158!p))
(define-fun let155!p () (Poly Int) (PConst 1024))
(define-fun let269!p () (Poly Int) (PMul let268!p let155!p))
(define-fun let152!p () (Poly Int) (PConst 2048))
(define-fun let267!p () (Poly Int) (PMul let266!p let152!p))
(define-fun let149!p () (Poly Int) (PConst 4096))
(define-fun let265!p () (Poly Int) (PMul let264!p let149!p))
(define-fun let146!p () (Poly Int) (PConst 8192))
(define-fun let263!p () (Poly Int) (PMul let262!p let146!p))
(define-fun let143!p () (Poly Int) (PConst 16384))
(define-fun let261!p () (Poly Int) (PMul let260!p let143!p))
(define-fun let281!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let23!p let280!p) let279!p) let278!p) let277!p) let276!p) let275!p) let274!p) let273!p) let271!p) let269!p) let267!p) let265!p) let263!p) let261!p))
(define-fun let66!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let134!p () (Poly Int) (PConst 255))
(define-fun let253!p () (Poly Int) (PMul let66!p let134!p))
(define-fun let56!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let59!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let62!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let69!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let234!p () (Poly Int) (PMul let69!p let18!p))
(define-fun let72!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let233!p () (Poly Int) (PMul let72!p let15!p))
(define-fun let75!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let232!p () (Poly Int) (PMul let75!p let12!p))
(define-fun let78!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let231!p () (Poly Int) (PMul let78!p let9!p))
(define-fun let81!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let230!p () (Poly Int) (PMul let81!p let6!p))
(define-fun let84!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let229!p () (Poly Int) (PMul let84!p let3!p))
(define-fun let87!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let228!p () (Poly Int) (PMul let87!p let0!p))
(define-fun let235!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let66!p let234!p) let233!p) let232!p) let231!p) let230!p) let229!p) let228!p))
(define-fun let237!p () (Poly Int) (PMul let235!p let18!p))
(define-fun let236!p () (Poly Int) (PNeg let235!p))
(define-fun let238!p () (Poly Int) (PAdd let237!p let236!p))
(define-fun let239!p () (Poly Int) (PMul let62!p let238!p))
(define-fun let240!p () (Poly Int) (PAdd let239!p let235!p))
(define-fun let242!p () (Poly Int) (PMul let240!p let15!p))
(define-fun let241!p () (Poly Int) (PNeg let240!p))
(define-fun let243!p () (Poly Int) (PAdd let242!p let241!p))
(define-fun let244!p () (Poly Int) (PMul let59!p let243!p))
(define-fun let245!p () (Poly Int) (PAdd let244!p let240!p))
(define-fun let247!p () (Poly Int) (PMul let245!p let9!p))
(define-fun let246!p () (Poly Int) (PNeg let245!p))
(define-fun let248!p () (Poly Int) (PAdd let247!p let246!p))
(define-fun let249!p () (Poly Int) (PMul let56!p let248!p))
(define-fun let250!p () (Poly Int) (PAdd let249!p let245!p))
(define-fun let212!p () (Poly Int) (PMul let66!p let18!p))
(define-fun let211!p () (Poly Int) (PNeg let66!p))
(define-fun let213!p () (Poly Int) (PAdd let212!p let211!p))
(define-fun let214!p () (Poly Int) (PMul let62!p let213!p))
(define-fun let215!p () (Poly Int) (PAdd let214!p let66!p))
(define-fun let217!p () (Poly Int) (PMul let215!p let15!p))
(define-fun let216!p () (Poly Int) (PNeg let215!p))
(define-fun let218!p () (Poly Int) (PAdd let217!p let216!p))
(define-fun let219!p () (Poly Int) (PMul let59!p let218!p))
(define-fun let220!p () (Poly Int) (PAdd let219!p let215!p))
(define-fun let222!p () (Poly Int) (PMul let220!p let9!p))
(define-fun let221!p () (Poly Int) (PNeg let220!p))
(define-fun let223!p () (Poly Int) (PAdd let222!p let221!p))
(define-fun let224!p () (Poly Int) (PMul let56!p let223!p))
(define-fun let225!p () (Poly Int) (PAdd let224!p let220!p))
(define-fun let91!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let226!p () (Poly Int) (PAdd let225!p let91!p))
(define-fun let227!p () (Poly Int) (PMul let66!p let226!p))
(define-fun let251!p () (Poly Int) (PAdd let250!p let227!p))
(define-fun let252!p () (Poly Int) (PNeg let251!p))
(define-fun let254!p () (Poly Int) (PAdd let253!p let252!p))
(define-fun let258!p () (Poly Int) (PMul let257!p let254!p))
(define-fun let259!p () (Poly Int) (PAdd let258!p let251!p))
(define-fun let207!p () (Poly Int) (PConst fresh_pf17_is_zero_inv))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let49!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let43!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let40!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let204!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let52!p let49!p) let46!p) let43!p) let40!p))
(define-fun let208!p () (Poly Int) (PMul let207!p let204!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf18_is_zero))
(define-fun let139!p () (Poly Int) (PNeg let138!p))
(define-fun let140!p () (Poly Int) (PAdd let139!p let137!p))
(define-fun let205!p () (Poly Int) (PMul let138!p let204!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf19_shift_bit0))
(define-fun let201!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf20_shift_bit1))
(define-fun let199!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf21_shift_bit2))
(define-fun let197!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf22_shift_bit3))
(define-fun let195!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf23_shift_bit4))
(define-fun let193!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf24_shift_bit5))
(define-fun let191!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf25_shift_bit6))
(define-fun let189!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf26_shift_bit7))
(define-fun let187!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf27_shift_bit8))
(define-fun let185!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf28_shift_bit9))
(define-fun let183!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf29_shift_bit10))
(define-fun let181!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf30_shift_bit11))
(define-fun let179!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf31_shift_bit12))
(define-fun let177!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf32_shift_bit13))
(define-fun let175!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf33_shift_bit14))
(define-fun let173!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let170!p () (Poly Int) (PMul let4!p let18!p))
(define-fun let169!p () (Poly Int) (PMul let7!p let15!p))
(define-fun let168!p () (Poly Int) (PMul let10!p let12!p))
(define-fun let167!p () (Poly Int) (PMul let13!p let9!p))
(define-fun let166!p () (Poly Int) (PMul let16!p let6!p))
(define-fun let165!p () (Poly Int) (PMul let19!p let3!p))
(define-fun let164!p () (Poly Int) (PMul let21!p let0!p))
(define-fun let163!p () (Poly Int) (PMul let162!p let161!p))
(define-fun let160!p () (Poly Int) (PMul let159!p let158!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let155!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let152!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let149!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let146!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let143!p))
(define-fun let171!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let170!p) let169!p) let168!p) let167!p) let166!p) let165!p) let164!p) let163!p) let160!p) let157!p) let154!p) let151!p) let148!p) let145!p))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let135!p () (Poly Int) (PMul let65!p let134!p))
(define-fun let55!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let58!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let61!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let68!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let115!p () (Poly Int) (PMul let68!p let18!p))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let114!p () (Poly Int) (PMul let71!p let15!p))
(define-fun let74!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let113!p () (Poly Int) (PMul let74!p let12!p))
(define-fun let77!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let112!p () (Poly Int) (PMul let77!p let9!p))
(define-fun let80!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let111!p () (Poly Int) (PMul let80!p let6!p))
(define-fun let83!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let110!p () (Poly Int) (PMul let83!p let3!p))
(define-fun let86!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let109!p () (Poly Int) (PMul let86!p let0!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let65!p let115!p) let114!p) let113!p) let112!p) let111!p) let110!p) let109!p))
(define-fun let118!p () (Poly Int) (PMul let116!p let18!p))
(define-fun let117!p () (Poly Int) (PNeg let116!p))
(define-fun let119!p () (Poly Int) (PAdd let118!p let117!p))
(define-fun let120!p () (Poly Int) (PMul let61!p let119!p))
(define-fun let121!p () (Poly Int) (PAdd let120!p let116!p))
(define-fun let123!p () (Poly Int) (PMul let121!p let15!p))
(define-fun let122!p () (Poly Int) (PNeg let121!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let122!p))
(define-fun let125!p () (Poly Int) (PMul let58!p let124!p))
(define-fun let126!p () (Poly Int) (PAdd let125!p let121!p))
(define-fun let128!p () (Poly Int) (PMul let126!p let9!p))
(define-fun let127!p () (Poly Int) (PNeg let126!p))
(define-fun let129!p () (Poly Int) (PAdd let128!p let127!p))
(define-fun let130!p () (Poly Int) (PMul let55!p let129!p))
(define-fun let131!p () (Poly Int) (PAdd let130!p let126!p))
(define-fun let93!p () (Poly Int) (PMul let65!p let18!p))
(define-fun let92!p () (Poly Int) (PNeg let65!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let92!p))
(define-fun let95!p () (Poly Int) (PMul let61!p let94!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let65!p))
(define-fun let98!p () (Poly Int) (PMul let96!p let15!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let99!p () (Poly Int) (PAdd let98!p let97!p))
(define-fun let100!p () (Poly Int) (PMul let58!p let99!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let96!p))
(define-fun let103!p () (Poly Int) (PMul let101!p let9!p))
(define-fun let102!p () (Poly Int) (PNeg let101!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let102!p))
(define-fun let105!p () (Poly Int) (PMul let55!p let104!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let101!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let91!p))
(define-fun let108!p () (Poly Int) (PMul let65!p let107!p))
(define-fun let132!p () (Poly Int) (PAdd let131!p let108!p))
(define-fun let133!p () (Poly Int) (PNeg let132!p))
(define-fun let136!p () (Poly Int) (PAdd let135!p let133!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let136!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let132!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let18!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let15!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let12!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let9!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let6!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let0!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let37!p let36!p) let34!p) let32!p) let30!p) let28!p) let26!p) let24!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf19_shift_bit0 0)) ; native 0
(assert (< fresh_pf19_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf20_shift_bit1 0)) ; native 2
(assert (< fresh_pf20_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf21_shift_bit2 0)) ; native 4
(assert (< fresh_pf21_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf22_shift_bit3 0)) ; native 6
(assert (< fresh_pf22_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf23_shift_bit4 0)) ; native 8
(assert (< fresh_pf23_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf24_shift_bit5 0)) ; native 10
(assert (< fresh_pf24_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf25_shift_bit6 0)) ; native 12
(assert (< fresh_pf25_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf26_shift_bit7 0)) ; native 14
(assert (< fresh_pf26_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf2_shift_bit0 0)) ; native 16
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf3_shift_bit1 0)) ; native 18
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf4_shift_bit2 0)) ; native 20
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf5_shift_bit3 0)) ; native 22
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf6_shift_bit4 0)) ; native 24
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf7_shift_bit5 0)) ; native 26
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf8_shift_bit6 0)) ; native 28
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf9_shift_bit7 0)) ; native 30
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit7 0)) ; native 32
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit7 0)) ; native 34
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit6 0)) ; native 36
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit6 0)) ; native 38
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit5 0)) ; native 40
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit5 0)) ; native 42
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit4 0)) ; native 44
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit4 0)) ; native 46
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit3 0)) ; native 48
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit3 0)) ; native 50
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit2 0)) ; native 52
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit2 0)) ; native 54
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit1 0)) ; native 56
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit1 0)) ; native 58
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_2_bit0 0)) ; native 60
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit0 0)) ; native 62
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit7 0)) ; native 64
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit7 0)) ; native 66
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit6 0)) ; native 68
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit6 0)) ; native 70
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit5 0)) ; native 72
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit5 0)) ; native 74
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit4 0)) ; native 76
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit4 0)) ; native 78
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit3 0)) ; native 80
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit3 0)) ; native 82
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit2 0)) ; native 84
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit2 0)) ; native 86
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_2_bit1 0)) ; native 88
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit1 0)) ; native 90
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_2_bit0 0)) ; native 92
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit0 0)) ; native 94
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf18_is_zero 0)) ; native 96
(assert (< fresh_pf18_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf33_shift_bit14 0)) ; native 98
(assert (< fresh_pf33_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf32_shift_bit13 0)) ; native 100
(assert (< fresh_pf32_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf31_shift_bit12 0)) ; native 102
(assert (< fresh_pf31_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf30_shift_bit11 0)) ; native 104
(assert (< fresh_pf30_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf29_shift_bit10 0)) ; native 106
(assert (< fresh_pf29_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= fresh_pf28_shift_bit9 0)) ; native 108
(assert (< fresh_pf28_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= fresh_pf27_shift_bit8 0)) ; native 110
(assert (< fresh_pf27_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= fresh_pf17_is_zero_inv 0)) ; native 112
(assert (< fresh_pf17_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= fresh_pf1_is_zero 0)) ; native 114
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf16_shift_bit14 0)) ; native 116
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf15_shift_bit13 0)) ; native 118
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf14_shift_bit12 0)) ; native 120
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf13_shift_bit11 0)) ; native 122
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf12_shift_bit10 0)) ; native 124
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf11_shift_bit9 0)) ; native 126
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf10_shift_bit8 0)) ; native 128
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 130
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert let318) ; native 132
(assert let315) ; native 133
(assert let312) ; native 134
(assert let310) ; native 135
(assert let308) ; native 136
(assert let306) ; native 137
(assert let304) ; native 138
(assert let302) ; native 139
(assert let300) ; native 140
(assert let298) ; native 141
(assert let296) ; native 142
(assert let294) ; native 143
(assert let292) ; native 144
(assert let290) ; native 145
(assert let288) ; native 146
(assert let286) ; native 147
(assert let284) ; native 148
(assert let282) ; native 149
(assert let209) ; native 150
(assert let206) ; native 151
(assert let202) ; native 152
(assert let200) ; native 153
(assert let198) ; native 154
(assert let196) ; native 155
(assert let194) ; native 156
(assert let192) ; native 157
(assert let190) ; native 158
(assert let188) ; native 159
(assert let186) ; native 160
(assert let184) ; native 161
(assert let182) ; native 162
(assert let180) ; native 163
(assert let178) ; native 164
(assert let176) ; native 165
(assert let174) ; native 166
(assert let172) ; native 167
(assert let88) ; native 168
(assert let85) ; native 169
(assert let82) ; native 170
(assert let79) ; native 171
(assert let76) ; native 172
(assert let73) ; native 173
(assert let70) ; native 174
(assert let67) ; native 175
(assert let63) ; native 176
(assert let60) ; native 177
(assert let57) ; native 178
(assert let54) ; native 179
(assert let51) ; native 180
(assert let48) ; native 181
(assert let45) ; native 182
(assert let42) ; native 183
(assert (not let39)) ; native 184
; algebraic part
(assert (eqmodP1 let317!p let257!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let314!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let311!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let309!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let307!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let305!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let303!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let301!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let299!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let297!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let295!p let272!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let293!p let270!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let291!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let289!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let287!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let285!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let283!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let281!p let259!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let208!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let205!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let201!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let199!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let197!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let195!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let193!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let191!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let189!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let187!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let185!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let183!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let181!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let179!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let177!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let175!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let173!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let171!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let87!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let84!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let81!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let78!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let75!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let72!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let69!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let66!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let41!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (not (eqmodP1 let38!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 184
(check-sat)
(exit)
