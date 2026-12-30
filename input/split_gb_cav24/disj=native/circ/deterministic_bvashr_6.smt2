; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvashr_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 44/44/44/44 disj 0/0/0/0 neg 1/1/1/1 other 108/0/108/0; selectors 0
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
(declare-fun fresh_pf17_shift_bit0 () Int)
(declare-fun fresh_pf18_shift_bit1 () Int)
(declare-fun fresh_pf19_shift_bit2 () Int)
(declare-fun fresh_pf20_shift_bit3 () Int)
(declare-fun fresh_pf21_shift_bit4 () Int)
(declare-fun fresh_pf22_shift_bit5 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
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
(declare-fun fresh_pf16_is_zero () Int)
(declare-fun fresh_pf29_shift_bit12 () Int)
(declare-fun fresh_pf28_shift_bit11 () Int)
(declare-fun fresh_pf27_shift_bit10 () Int)
(declare-fun fresh_pf26_shift_bit9 () Int)
(declare-fun fresh_pf25_shift_bit8 () Int)
(declare-fun fresh_pf24_shift_bit7 () Int)
(declare-fun fresh_pf23_shift_bit6 () Int)
(declare-fun fresh_pf15_is_zero_inv () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int 32)
(define-fun let1 () Int fresh_pf17_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 16)
(define-fun let4 () Int fresh_pf18_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 8)
(define-fun let7 () Int fresh_pf19_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 4)
(define-fun let10 () Int fresh_pf20_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 2)
(define-fun let13 () Int fresh_pf21_shift_bit4)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int fresh_pf22_shift_bit5)
(define-fun let16 () Int (+ let15 let14 let11 let8 let5 let2))
(define-fun let17 () Int fresh_pf2_shift_bit0)
(define-fun let18 () Int (* let17 let0))
(define-fun let19 () Int fresh_pf3_shift_bit1)
(define-fun let20 () Int (* let19 let3))
(define-fun let21 () Int fresh_pf4_shift_bit2)
(define-fun let22 () Int (* let21 let6))
(define-fun let23 () Int fresh_pf5_shift_bit3)
(define-fun let24 () Int (* let23 let9))
(define-fun let25 () Int fresh_pf6_shift_bit4)
(define-fun let26 () Int (* let25 let12))
(define-fun let27 () Int fresh_pf7_shift_bit5)
(define-fun let28 () Int (+ let27 let26 let24 let22 let20 let18))
(define-fun let29 () Bool (= (mod (- let28 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_bit5)
(define-fun let31 () Int b_def_1_bit5)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int b_def_2_bit4)
(define-fun let34 () Int b_def_1_bit4)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int b_def_2_bit3)
(define-fun let37 () Int b_def_1_bit3)
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int b_def_2_bit2)
(define-fun let40 () Int b_def_1_bit2)
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int b_def_2_bit1)
(define-fun let43 () Int b_def_1_bit1)
(define-fun let44 () Bool (= (mod (- let43 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int b_def_2_bit0)
(define-fun let46 () Int b_def_1_bit0)
(define-fun let47 () Bool (= (mod (- let46 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Bool (and let47 let44 let41 let38 let35 let32))
(define-fun let49 () Int a_def_2_bit5)
(define-fun let50 () Int a_def_1_bit5)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit4)
(define-fun let53 () Int a_def_1_bit4)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit3)
(define-fun let56 () Int a_def_1_bit3)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit2)
(define-fun let59 () Int a_def_1_bit2)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit1)
(define-fun let62 () Int a_def_1_bit1)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int a_def_2_bit0)
(define-fun let65 () Int a_def_1_bit0)
(define-fun let66 () Bool (= (mod (- let65 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (and let66 let63 let60 let57 let54 let51))
(define-fun let68 () Bool (and let67 let48))
(define-fun let69 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let70 () Int (- let49))
(define-fun let71 () Int (* let49 let12))
(define-fun let72 () Int (+ let71 let70))
(define-fun let73 () Int (* let45 let72))
(define-fun let74 () Int (+ let73 let49))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (* let74 let9))
(define-fun let77 () Int (+ let76 let75))
(define-fun let78 () Int (* let42 let77))
(define-fun let79 () Int (+ let78 let74))
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (* let79 let3))
(define-fun let82 () Int (+ let81 let80))
(define-fun let83 () Int (* let39 let82))
(define-fun let84 () Int (+ let83 let79))
(define-fun let85 () Int (+ let84 let69))
(define-fun let86 () Int (* let49 let85))
(define-fun let87 () Int (* let64 let0))
(define-fun let88 () Int (* let61 let3))
(define-fun let89 () Int (* let58 let6))
(define-fun let90 () Int (* let55 let9))
(define-fun let91 () Int (* let52 let12))
(define-fun let92 () Int (+ let49 let91 let90 let89 let88 let87))
(define-fun let93 () Int (- let92))
(define-fun let94 () Int (* let92 let12))
(define-fun let95 () Int (+ let94 let93))
(define-fun let96 () Int (* let45 let95))
(define-fun let97 () Int (+ let96 let92))
(define-fun let98 () Int (- let97))
(define-fun let99 () Int (* let97 let9))
(define-fun let100 () Int (+ let99 let98))
(define-fun let101 () Int (* let42 let100))
(define-fun let102 () Int (+ let101 let97))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (* let102 let3))
(define-fun let105 () Int (+ let104 let103))
(define-fun let106 () Int (* let39 let105))
(define-fun let107 () Int (+ let106 let102))
(define-fun let108 () Int (+ let107 let86))
(define-fun let109 () Int (- let108))
(define-fun let110 () Int 63)
(define-fun let111 () Int (* let49 let110))
(define-fun let112 () Int (+ let111 let109))
(define-fun let113 () Int 1)
(define-fun let114 () Int fresh_pf16_is_zero)
(define-fun let115 () Int (- let114))
(define-fun let116 () Int (+ let115 let113))
(define-fun let117 () Int (* let116 let112))
(define-fun let118 () Int (+ let117 let108))
(define-fun let119 () Int 4096)
(define-fun let120 () Int fresh_pf29_shift_bit12)
(define-fun let121 () Int (* let120 let119))
(define-fun let122 () Int 2048)
(define-fun let123 () Int fresh_pf28_shift_bit11)
(define-fun let124 () Int (* let123 let122))
(define-fun let125 () Int 1024)
(define-fun let126 () Int fresh_pf27_shift_bit10)
(define-fun let127 () Int (* let126 let125))
(define-fun let128 () Int 512)
(define-fun let129 () Int fresh_pf26_shift_bit9)
(define-fun let130 () Int (* let129 let128))
(define-fun let131 () Int 256)
(define-fun let132 () Int fresh_pf25_shift_bit8)
(define-fun let133 () Int (* let132 let131))
(define-fun let134 () Int 128)
(define-fun let135 () Int fresh_pf24_shift_bit7)
(define-fun let136 () Int (* let135 let134))
(define-fun let137 () Int 64)
(define-fun let138 () Int fresh_pf23_shift_bit6)
(define-fun let139 () Int (* let138 let137))
(define-fun let140 () Int (* let15 let0))
(define-fun let141 () Int (* let13 let3))
(define-fun let142 () Int (* let10 let6))
(define-fun let143 () Int (* let7 let9))
(define-fun let144 () Int (* let4 let12))
(define-fun let145 () Int (+ let1 let144 let143 let142 let141 let140 let139 let136 let133 let130 let127 let124 let121))
(define-fun let146 () Bool (= (mod (- let145 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let120 let120))
(define-fun let148 () Bool (= (mod (- let147 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let123 let123))
(define-fun let150 () Bool (= (mod (- let149 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let126 let126))
(define-fun let152 () Bool (= (mod (- let151 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let129 let129))
(define-fun let154 () Bool (= (mod (- let153 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let132 let132))
(define-fun let156 () Bool (= (mod (- let155 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let135 let135))
(define-fun let158 () Bool (= (mod (- let157 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let138 let138))
(define-fun let160 () Bool (= (mod (- let159 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let15 let15))
(define-fun let162 () Bool (= (mod (- let161 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let13 let13))
(define-fun let164 () Bool (= (mod (- let163 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let10 let10))
(define-fun let166 () Bool (= (mod (- let165 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let7 let7))
(define-fun let168 () Bool (= (mod (- let167 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let4 let4))
(define-fun let170 () Bool (= (mod (- let169 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let1 let1))
(define-fun let172 () Bool (= (mod (- let171 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int 0)
(define-fun let174 () Int (+ let36 let33 let30))
(define-fun let175 () Int (* let114 let174))
(define-fun let176 () Bool (= (mod (- let175 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int fresh_pf15_is_zero_inv)
(define-fun let178 () Int (* let177 let174))
(define-fun let179 () Bool (= (mod (- let178 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Bool (and let179 let176 let172 let170 let168 let166 let164 let162 let160 let158 let156 let154 let152 let150 let148 let146))
(define-fun let181 () Int (- let50))
(define-fun let182 () Int (* let50 let12))
(define-fun let183 () Int (+ let182 let181))
(define-fun let184 () Int (* let46 let183))
(define-fun let185 () Int (+ let184 let50))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (* let185 let9))
(define-fun let188 () Int (+ let187 let186))
(define-fun let189 () Int (* let43 let188))
(define-fun let190 () Int (+ let189 let185))
(define-fun let191 () Int (- let190))
(define-fun let192 () Int (* let190 let3))
(define-fun let193 () Int (+ let192 let191))
(define-fun let194 () Int (* let40 let193))
(define-fun let195 () Int (+ let194 let190))
(define-fun let196 () Int (+ let195 let69))
(define-fun let197 () Int (* let50 let196))
(define-fun let198 () Int (* let65 let0))
(define-fun let199 () Int (* let62 let3))
(define-fun let200 () Int (* let59 let6))
(define-fun let201 () Int (* let56 let9))
(define-fun let202 () Int (* let53 let12))
(define-fun let203 () Int (+ let50 let202 let201 let200 let199 let198))
(define-fun let204 () Int (- let203))
(define-fun let205 () Int (* let203 let12))
(define-fun let206 () Int (+ let205 let204))
(define-fun let207 () Int (* let46 let206))
(define-fun let208 () Int (+ let207 let203))
(define-fun let209 () Int (- let208))
(define-fun let210 () Int (* let208 let9))
(define-fun let211 () Int (+ let210 let209))
(define-fun let212 () Int (* let43 let211))
(define-fun let213 () Int (+ let212 let208))
(define-fun let214 () Int (- let213))
(define-fun let215 () Int (* let213 let3))
(define-fun let216 () Int (+ let215 let214))
(define-fun let217 () Int (* let40 let216))
(define-fun let218 () Int (+ let217 let213))
(define-fun let219 () Int (+ let218 let197))
(define-fun let220 () Int (- let219))
(define-fun let221 () Int (* let50 let110))
(define-fun let222 () Int (+ let221 let220))
(define-fun let223 () Int fresh_pf1_is_zero)
(define-fun let224 () Int (- let223))
(define-fun let225 () Int (+ let224 let113))
(define-fun let226 () Int (* let225 let222))
(define-fun let227 () Int (+ let226 let219))
(define-fun let228 () Int fresh_pf14_shift_bit12)
(define-fun let229 () Int (* let228 let119))
(define-fun let230 () Int fresh_pf13_shift_bit11)
(define-fun let231 () Int (* let230 let122))
(define-fun let232 () Int fresh_pf12_shift_bit10)
(define-fun let233 () Int (* let232 let125))
(define-fun let234 () Int fresh_pf11_shift_bit9)
(define-fun let235 () Int (* let234 let128))
(define-fun let236 () Int fresh_pf10_shift_bit8)
(define-fun let237 () Int (* let236 let131))
(define-fun let238 () Int fresh_pf9_shift_bit7)
(define-fun let239 () Int (* let238 let134))
(define-fun let240 () Int fresh_pf8_shift_bit6)
(define-fun let241 () Int (* let240 let137))
(define-fun let242 () Int (* let27 let0))
(define-fun let243 () Int (* let25 let3))
(define-fun let244 () Int (* let23 let6))
(define-fun let245 () Int (* let21 let9))
(define-fun let246 () Int (* let19 let12))
(define-fun let247 () Int (+ let17 let246 let245 let244 let243 let242 let241 let239 let237 let235 let233 let231 let229))
(define-fun let248 () Bool (= (mod (- let247 let227) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let228 let228))
(define-fun let250 () Bool (= (mod (- let249 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let230 let230))
(define-fun let252 () Bool (= (mod (- let251 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let232 let232))
(define-fun let254 () Bool (= (mod (- let253 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let234 let234))
(define-fun let256 () Bool (= (mod (- let255 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let236 let236))
(define-fun let258 () Bool (= (mod (- let257 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let238 let238))
(define-fun let260 () Bool (= (mod (- let259 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let240 let240))
(define-fun let262 () Bool (= (mod (- let261 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let27 let27))
(define-fun let264 () Bool (= (mod (- let263 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let25 let25))
(define-fun let266 () Bool (= (mod (- let265 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let23 let23))
(define-fun let268 () Bool (= (mod (- let267 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let21 let21))
(define-fun let270 () Bool (= (mod (- let269 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let19 let19))
(define-fun let272 () Bool (= (mod (- let271 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let17 let17))
(define-fun let274 () Bool (= (mod (- let273 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (+ let37 let34 let31))
(define-fun let276 () Int (* let223 let275))
(define-fun let277 () Bool (= (mod (- let276 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int fresh_pf0_is_zero_inv)
(define-fun let279 () Int (* let278 let275))
(define-fun let280 () Bool (= (mod (- let279 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Bool (and let280 let277 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248))
(define-fun let282 () Bool (and let281 let180 let68))
(define-fun let283 () Bool (=> let282 let29))
(define-fun let284 () Bool (not let283))
(define-fun let278!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let37!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let275!p () (Poly Int) (PAdd (PAdd let37!p let34!p) let31!p))
(define-fun let279!p () (Poly Int) (PMul let278!p let275!p))
(define-fun let223!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let224!p () (Poly Int) (PNeg let223!p))
(define-fun let113!p () (Poly Int) (PConst 1))
(define-fun let225!p () (Poly Int) (PAdd let224!p let113!p))
(define-fun let276!p () (Poly Int) (PMul let223!p let275!p))
(define-fun let173!p () (Poly Int) (PConst 0))
(define-fun let17!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let273!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let271!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let269!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let267!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let265!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let263!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let240!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let261!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let259!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let257!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let255!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let253!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let251!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let249!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let12!p () (Poly Int) (PConst 2))
(define-fun let246!p () (Poly Int) (PMul let19!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 4))
(define-fun let245!p () (Poly Int) (PMul let21!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 8))
(define-fun let244!p () (Poly Int) (PMul let23!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 16))
(define-fun let243!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 32))
(define-fun let242!p () (Poly Int) (PMul let27!p let0!p))
(define-fun let137!p () (Poly Int) (PConst 64))
(define-fun let241!p () (Poly Int) (PMul let240!p let137!p))
(define-fun let134!p () (Poly Int) (PConst 128))
(define-fun let239!p () (Poly Int) (PMul let238!p let134!p))
(define-fun let131!p () (Poly Int) (PConst 256))
(define-fun let237!p () (Poly Int) (PMul let236!p let131!p))
(define-fun let128!p () (Poly Int) (PConst 512))
(define-fun let235!p () (Poly Int) (PMul let234!p let128!p))
(define-fun let125!p () (Poly Int) (PConst 1024))
(define-fun let233!p () (Poly Int) (PMul let232!p let125!p))
(define-fun let122!p () (Poly Int) (PConst 2048))
(define-fun let231!p () (Poly Int) (PMul let230!p let122!p))
(define-fun let119!p () (Poly Int) (PConst 4096))
(define-fun let229!p () (Poly Int) (PMul let228!p let119!p))
(define-fun let247!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let17!p let246!p) let245!p) let244!p) let243!p) let242!p) let241!p) let239!p) let237!p) let235!p) let233!p) let231!p) let229!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let110!p () (Poly Int) (PConst 63))
(define-fun let221!p () (Poly Int) (PMul let50!p let110!p))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let46!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let202!p () (Poly Int) (PMul let53!p let12!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let201!p () (Poly Int) (PMul let56!p let9!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let200!p () (Poly Int) (PMul let59!p let6!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let199!p () (Poly Int) (PMul let62!p let3!p))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let198!p () (Poly Int) (PMul let65!p let0!p))
(define-fun let203!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let50!p let202!p) let201!p) let200!p) let199!p) let198!p))
(define-fun let205!p () (Poly Int) (PMul let203!p let12!p))
(define-fun let204!p () (Poly Int) (PNeg let203!p))
(define-fun let206!p () (Poly Int) (PAdd let205!p let204!p))
(define-fun let207!p () (Poly Int) (PMul let46!p let206!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let203!p))
(define-fun let210!p () (Poly Int) (PMul let208!p let9!p))
(define-fun let209!p () (Poly Int) (PNeg let208!p))
(define-fun let211!p () (Poly Int) (PAdd let210!p let209!p))
(define-fun let212!p () (Poly Int) (PMul let43!p let211!p))
(define-fun let213!p () (Poly Int) (PAdd let212!p let208!p))
(define-fun let215!p () (Poly Int) (PMul let213!p let3!p))
(define-fun let214!p () (Poly Int) (PNeg let213!p))
(define-fun let216!p () (Poly Int) (PAdd let215!p let214!p))
(define-fun let217!p () (Poly Int) (PMul let40!p let216!p))
(define-fun let218!p () (Poly Int) (PAdd let217!p let213!p))
(define-fun let182!p () (Poly Int) (PMul let50!p let12!p))
(define-fun let181!p () (Poly Int) (PNeg let50!p))
(define-fun let183!p () (Poly Int) (PAdd let182!p let181!p))
(define-fun let184!p () (Poly Int) (PMul let46!p let183!p))
(define-fun let185!p () (Poly Int) (PAdd let184!p let50!p))
(define-fun let187!p () (Poly Int) (PMul let185!p let9!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let186!p))
(define-fun let189!p () (Poly Int) (PMul let43!p let188!p))
(define-fun let190!p () (Poly Int) (PAdd let189!p let185!p))
(define-fun let192!p () (Poly Int) (PMul let190!p let3!p))
(define-fun let191!p () (Poly Int) (PNeg let190!p))
(define-fun let193!p () (Poly Int) (PAdd let192!p let191!p))
(define-fun let194!p () (Poly Int) (PMul let40!p let193!p))
(define-fun let195!p () (Poly Int) (PAdd let194!p let190!p))
(define-fun let69!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let196!p () (Poly Int) (PAdd let195!p let69!p))
(define-fun let197!p () (Poly Int) (PMul let50!p let196!p))
(define-fun let219!p () (Poly Int) (PAdd let218!p let197!p))
(define-fun let220!p () (Poly Int) (PNeg let219!p))
(define-fun let222!p () (Poly Int) (PAdd let221!p let220!p))
(define-fun let226!p () (Poly Int) (PMul let225!p let222!p))
(define-fun let227!p () (Poly Int) (PAdd let226!p let219!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf15_is_zero_inv))
(define-fun let36!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let33!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let174!p () (Poly Int) (PAdd (PAdd let36!p let33!p) let30!p))
(define-fun let178!p () (Poly Int) (PMul let177!p let174!p))
(define-fun let114!p () (Poly Int) (PConst fresh_pf16_is_zero))
(define-fun let115!p () (Poly Int) (PNeg let114!p))
(define-fun let116!p () (Poly Int) (PAdd let115!p let113!p))
(define-fun let175!p () (Poly Int) (PMul let114!p let174!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf17_shift_bit0))
(define-fun let171!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf18_shift_bit1))
(define-fun let169!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf19_shift_bit2))
(define-fun let167!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf20_shift_bit3))
(define-fun let165!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf21_shift_bit4))
(define-fun let163!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf22_shift_bit5))
(define-fun let161!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf23_shift_bit6))
(define-fun let159!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf24_shift_bit7))
(define-fun let157!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf25_shift_bit8))
(define-fun let155!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf26_shift_bit9))
(define-fun let153!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf27_shift_bit10))
(define-fun let151!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf28_shift_bit11))
(define-fun let149!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf29_shift_bit12))
(define-fun let147!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let144!p () (Poly Int) (PMul let4!p let12!p))
(define-fun let143!p () (Poly Int) (PMul let7!p let9!p))
(define-fun let142!p () (Poly Int) (PMul let10!p let6!p))
(define-fun let141!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let140!p () (Poly Int) (PMul let15!p let0!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let137!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let134!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let131!p))
(define-fun let130!p () (Poly Int) (PMul let129!p let128!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let125!p))
(define-fun let124!p () (Poly Int) (PMul let123!p let122!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let119!p))
(define-fun let145!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let144!p) let143!p) let142!p) let141!p) let140!p) let139!p) let136!p) let133!p) let130!p) let127!p) let124!p) let121!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let111!p () (Poly Int) (PMul let49!p let110!p))
(define-fun let39!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let42!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let91!p () (Poly Int) (PMul let52!p let12!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let90!p () (Poly Int) (PMul let55!p let9!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let89!p () (Poly Int) (PMul let58!p let6!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let88!p () (Poly Int) (PMul let61!p let3!p))
(define-fun let64!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let87!p () (Poly Int) (PMul let64!p let0!p))
(define-fun let92!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let49!p let91!p) let90!p) let89!p) let88!p) let87!p))
(define-fun let94!p () (Poly Int) (PMul let92!p let12!p))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let93!p))
(define-fun let96!p () (Poly Int) (PMul let45!p let95!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let92!p))
(define-fun let99!p () (Poly Int) (PMul let97!p let9!p))
(define-fun let98!p () (Poly Int) (PNeg let97!p))
(define-fun let100!p () (Poly Int) (PAdd let99!p let98!p))
(define-fun let101!p () (Poly Int) (PMul let42!p let100!p))
(define-fun let102!p () (Poly Int) (PAdd let101!p let97!p))
(define-fun let104!p () (Poly Int) (PMul let102!p let3!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let103!p))
(define-fun let106!p () (Poly Int) (PMul let39!p let105!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let102!p))
(define-fun let71!p () (Poly Int) (PMul let49!p let12!p))
(define-fun let70!p () (Poly Int) (PNeg let49!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let70!p))
(define-fun let73!p () (Poly Int) (PMul let45!p let72!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let49!p))
(define-fun let76!p () (Poly Int) (PMul let74!p let9!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let75!p))
(define-fun let78!p () (Poly Int) (PMul let42!p let77!p))
(define-fun let79!p () (Poly Int) (PAdd let78!p let74!p))
(define-fun let81!p () (Poly Int) (PMul let79!p let3!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let82!p () (Poly Int) (PAdd let81!p let80!p))
(define-fun let83!p () (Poly Int) (PMul let39!p let82!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let79!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let69!p))
(define-fun let86!p () (Poly Int) (PMul let49!p let85!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let86!p))
(define-fun let109!p () (Poly Int) (PNeg let108!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let109!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let112!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let108!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let12!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let9!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let6!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let3!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let26!p) let24!p) let22!p) let20!p) let18!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let16!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let15!p let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf17_shift_bit0 0)) ; native 0
(assert (< fresh_pf17_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf18_shift_bit1 0)) ; native 2
(assert (< fresh_pf18_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_shift_bit2 0)) ; native 4
(assert (< fresh_pf19_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf20_shift_bit3 0)) ; native 6
(assert (< fresh_pf20_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf21_shift_bit4 0)) ; native 8
(assert (< fresh_pf21_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf22_shift_bit5 0)) ; native 10
(assert (< fresh_pf22_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf2_shift_bit0 0)) ; native 12
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_shift_bit1 0)) ; native 14
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf4_shift_bit2 0)) ; native 16
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf5_shift_bit3 0)) ; native 18
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf6_shift_bit4 0)) ; native 20
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf7_shift_bit5 0)) ; native 22
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit5 0)) ; native 24
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit5 0)) ; native 26
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit4 0)) ; native 28
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit4 0)) ; native 30
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit3 0)) ; native 32
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit3 0)) ; native 34
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit2 0)) ; native 36
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit2 0)) ; native 38
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit1 0)) ; native 40
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit1 0)) ; native 42
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit0 0)) ; native 44
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit0 0)) ; native 46
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit5 0)) ; native 48
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit5 0)) ; native 50
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit4 0)) ; native 52
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit4 0)) ; native 54
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit3 0)) ; native 56
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit3 0)) ; native 58
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit2 0)) ; native 60
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit2 0)) ; native 62
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit1 0)) ; native 64
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit1 0)) ; native 66
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit0 0)) ; native 68
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit0 0)) ; native 70
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf16_is_zero 0)) ; native 72
(assert (< fresh_pf16_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf29_shift_bit12 0)) ; native 74
(assert (< fresh_pf29_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf28_shift_bit11 0)) ; native 76
(assert (< fresh_pf28_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf27_shift_bit10 0)) ; native 78
(assert (< fresh_pf27_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf26_shift_bit9 0)) ; native 80
(assert (< fresh_pf26_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf25_shift_bit8 0)) ; native 82
(assert (< fresh_pf25_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf24_shift_bit7 0)) ; native 84
(assert (< fresh_pf24_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf23_shift_bit6 0)) ; native 86
(assert (< fresh_pf23_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf15_is_zero_inv 0)) ; native 88
(assert (< fresh_pf15_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf1_is_zero 0)) ; native 90
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf14_shift_bit12 0)) ; native 92
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf13_shift_bit11 0)) ; native 94
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf12_shift_bit10 0)) ; native 96
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf11_shift_bit9 0)) ; native 98
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf10_shift_bit8 0)) ; native 100
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf9_shift_bit7 0)) ; native 102
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf8_shift_bit6 0)) ; native 104
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 106
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert let280) ; native 108
(assert let277) ; native 109
(assert let274) ; native 110
(assert let272) ; native 111
(assert let270) ; native 112
(assert let268) ; native 113
(assert let266) ; native 114
(assert let264) ; native 115
(assert let262) ; native 116
(assert let260) ; native 117
(assert let258) ; native 118
(assert let256) ; native 119
(assert let254) ; native 120
(assert let252) ; native 121
(assert let250) ; native 122
(assert let248) ; native 123
(assert let179) ; native 124
(assert let176) ; native 125
(assert let172) ; native 126
(assert let170) ; native 127
(assert let168) ; native 128
(assert let166) ; native 129
(assert let164) ; native 130
(assert let162) ; native 131
(assert let160) ; native 132
(assert let158) ; native 133
(assert let156) ; native 134
(assert let154) ; native 135
(assert let152) ; native 136
(assert let150) ; native 137
(assert let148) ; native 138
(assert let146) ; native 139
(assert let66) ; native 140
(assert let63) ; native 141
(assert let60) ; native 142
(assert let57) ; native 143
(assert let54) ; native 144
(assert let51) ; native 145
(assert let47) ; native 146
(assert let44) ; native 147
(assert let41) ; native 148
(assert let38) ; native 149
(assert let35) ; native 150
(assert let32) ; native 151
(assert (not let29)) ; native 152
; algebraic part
(assert (eqmodP1 let279!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let276!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let273!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let271!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let269!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let267!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let265!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let263!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let261!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let259!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let257!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let255!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let253!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let251!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let249!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let247!p let227!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let178!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let175!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let171!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let169!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let167!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let165!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let163!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let161!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let159!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let157!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let155!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let153!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let151!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let149!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let147!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let145!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let65!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let46!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (not (eqmodP1 let28!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 152
(check-sat)
(exit)
