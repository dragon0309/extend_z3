; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_16.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 34/34/34/34 disj 0/0/0/0 neg 1/0/1/0 other 66/0/66/0; selectors 32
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
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun b () (_ BitVec 16))
(declare-fun a () (_ BitVec 16))
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun fresh_pf17_shift_bit15 () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf32_shift_bit30 () Int)
(declare-fun fresh_pf31_shift_bit29 () Int)
(declare-fun fresh_pf30_shift_bit28 () Int)
(declare-fun fresh_pf29_shift_bit27 () Int)
(declare-fun fresh_pf28_shift_bit26 () Int)
(declare-fun fresh_pf27_shift_bit25 () Int)
(declare-fun fresh_pf26_shift_bit24 () Int)
(declare-fun fresh_pf25_shift_bit23 () Int)
(declare-fun fresh_pf24_shift_bit22 () Int)
(declare-fun fresh_pf23_shift_bit21 () Int)
(declare-fun fresh_pf22_shift_bit20 () Int)
(declare-fun fresh_pf21_shift_bit19 () Int)
(declare-fun fresh_pf20_shift_bit18 () Int)
(declare-fun fresh_pf19_shift_bit17 () Int)
(declare-fun fresh_pf18_shift_bit16 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(declare-fun sel_9 () Int)
(declare-fun sel_10 () Int)
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(declare-fun sel_13 () Int)
(declare-fun sel_14 () Int)
(declare-fun sel_15 () Int)
(declare-fun sel_16 () Int)
(declare-fun sel_17 () Int)
(declare-fun sel_18 () Int)
(declare-fun sel_19 () Int)
(declare-fun sel_20 () Int)
(declare-fun sel_21 () Int)
(declare-fun sel_22 () Int)
(declare-fun sel_23 () Int)
(declare-fun sel_24 () Int)
(declare-fun sel_25 () Int)
(declare-fun sel_26 () Int)
(declare-fun sel_27 () Int)
(declare-fun sel_28 () Int)
(declare-fun sel_29 () Int)
(declare-fun sel_30 () Int)
(declare-fun sel_31 () Int)
(declare-fun sel_32 () Int)
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 16) b)
(define-fun let5 () (_ BitVec 16) a)
(define-fun let6 () (_ BitVec 16) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf13_shift_bit11)
(define-fun let62 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_shift_bit12)
(define-fun let67 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf15_shift_bit13)
(define-fun let72 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf16_shift_bit14)
(define-fun let77 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf17_shift_bit15)
(define-fun let82 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (and let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let87 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let88 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let2 let1))
(define-fun let91 () Int (- let90))
(define-fun let92 () Int 2)
(define-fun let93 () Int (* let90 let92))
(define-fun let94 () Int (+ let93 let91))
(define-fun let95 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let96 () Bool (= let95 let3))
(define-fun let97 () Int (ite let96 let2 let1))
(define-fun let98 () Int (* let97 let94))
(define-fun let99 () Int (+ let98 let90))
(define-fun let100 () Int (- let99))
(define-fun let101 () Int 4)
(define-fun let102 () Int (* let99 let101))
(define-fun let103 () Int (+ let102 let100))
(define-fun let104 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let105 () Bool (= let104 let3))
(define-fun let106 () Int (ite let105 let2 let1))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int (+ let107 let99))
(define-fun let109 () Int (- let108))
(define-fun let110 () Int 16)
(define-fun let111 () Int (* let108 let110))
(define-fun let112 () Int (+ let111 let109))
(define-fun let113 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let114 () Bool (= let113 let3))
(define-fun let115 () Int (ite let114 let2 let1))
(define-fun let116 () Int (* let115 let112))
(define-fun let117 () Int (+ let116 let108))
(define-fun let118 () Int (- let117))
(define-fun let119 () Int 256)
(define-fun let120 () Int (* let117 let119))
(define-fun let121 () Int (+ let120 let118))
(define-fun let122 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let2 let1))
(define-fun let125 () Int (* let124 let121))
(define-fun let126 () Int (+ let125 let117))
(define-fun let127 () Int (+ let126 let87))
(define-fun let128 () Int (* let90 let127))
(define-fun let129 () Int 32768)
(define-fun let130 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let2 let1))
(define-fun let133 () Int (* let132 let129))
(define-fun let134 () Int 16384)
(define-fun let135 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let2 let1))
(define-fun let138 () Int (* let137 let134))
(define-fun let139 () Int 8192)
(define-fun let140 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let141 () Bool (= let140 let3))
(define-fun let142 () Int (ite let141 let2 let1))
(define-fun let143 () Int (* let142 let139))
(define-fun let144 () Int 4096)
(define-fun let145 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let2 let1))
(define-fun let148 () Int (* let147 let144))
(define-fun let149 () Int 2048)
(define-fun let150 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let2 let1))
(define-fun let153 () Int (* let152 let149))
(define-fun let154 () Int 1024)
(define-fun let155 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let156 () Bool (= let155 let3))
(define-fun let157 () Int (ite let156 let2 let1))
(define-fun let158 () Int (* let157 let154))
(define-fun let159 () Int 512)
(define-fun let160 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let161 () Bool (= let160 let3))
(define-fun let162 () Int (ite let161 let2 let1))
(define-fun let163 () Int (* let162 let159))
(define-fun let164 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let165 () Bool (= let164 let3))
(define-fun let166 () Int (ite let165 let2 let1))
(define-fun let167 () Int (* let166 let119))
(define-fun let168 () Int 128)
(define-fun let169 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let2 let1))
(define-fun let172 () Int (* let171 let168))
(define-fun let173 () Int 64)
(define-fun let174 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let175 () Bool (= let174 let3))
(define-fun let176 () Int (ite let175 let2 let1))
(define-fun let177 () Int (* let176 let173))
(define-fun let178 () Int 32)
(define-fun let179 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let180 () Bool (= let179 let3))
(define-fun let181 () Int (ite let180 let2 let1))
(define-fun let182 () Int (* let181 let178))
(define-fun let183 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let184 () Bool (= let183 let3))
(define-fun let185 () Int (ite let184 let2 let1))
(define-fun let186 () Int (* let185 let110))
(define-fun let187 () Int 8)
(define-fun let188 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let189 () Bool (= let188 let3))
(define-fun let190 () Int (ite let189 let2 let1))
(define-fun let191 () Int (* let190 let187))
(define-fun let192 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let193 () Bool (= let192 let3))
(define-fun let194 () Int (ite let193 let2 let1))
(define-fun let195 () Int (* let194 let101))
(define-fun let196 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let197 () Bool (= let196 let3))
(define-fun let198 () Int (ite let197 let2 let1))
(define-fun let199 () Int (* let198 let92))
(define-fun let200 () Int (+ let90 let199 let195 let191 let186 let182 let177 let172 let167 let163 let158 let153 let148 let143 let138 let133))
(define-fun let201 () Int (- let200))
(define-fun let202 () Int (* let200 let92))
(define-fun let203 () Int (+ let202 let201))
(define-fun let204 () Int (* let97 let203))
(define-fun let205 () Int (+ let204 let200))
(define-fun let206 () Int (- let205))
(define-fun let207 () Int (* let205 let101))
(define-fun let208 () Int (+ let207 let206))
(define-fun let209 () Int (* let106 let208))
(define-fun let210 () Int (+ let209 let205))
(define-fun let211 () Int (- let210))
(define-fun let212 () Int (* let210 let110))
(define-fun let213 () Int (+ let212 let211))
(define-fun let214 () Int (* let115 let213))
(define-fun let215 () Int (+ let214 let210))
(define-fun let216 () Int (- let215))
(define-fun let217 () Int (* let215 let119))
(define-fun let218 () Int (+ let217 let216))
(define-fun let219 () Int (* let124 let218))
(define-fun let220 () Int (+ let219 let215))
(define-fun let221 () Int (+ let220 let128))
(define-fun let222 () Int (- let221))
(define-fun let223 () Int 65535)
(define-fun let224 () Int (* let90 let223))
(define-fun let225 () Int (+ let224 let222))
(define-fun let226 () Int fresh_pf1_is_zero)
(define-fun let227 () Int (- let226))
(define-fun let228 () Int (+ let227 let2))
(define-fun let229 () Int (* let228 let225))
(define-fun let230 () Int (+ let229 let221))
(define-fun let231 () Int 1073741824)
(define-fun let232 () Int fresh_pf32_shift_bit30)
(define-fun let233 () Int (* let232 let231))
(define-fun let234 () Int 536870912)
(define-fun let235 () Int fresh_pf31_shift_bit29)
(define-fun let236 () Int (* let235 let234))
(define-fun let237 () Int 268435456)
(define-fun let238 () Int fresh_pf30_shift_bit28)
(define-fun let239 () Int (* let238 let237))
(define-fun let240 () Int 134217728)
(define-fun let241 () Int fresh_pf29_shift_bit27)
(define-fun let242 () Int (* let241 let240))
(define-fun let243 () Int 67108864)
(define-fun let244 () Int fresh_pf28_shift_bit26)
(define-fun let245 () Int (* let244 let243))
(define-fun let246 () Int 33554432)
(define-fun let247 () Int fresh_pf27_shift_bit25)
(define-fun let248 () Int (* let247 let246))
(define-fun let249 () Int 16777216)
(define-fun let250 () Int fresh_pf26_shift_bit24)
(define-fun let251 () Int (* let250 let249))
(define-fun let252 () Int 8388608)
(define-fun let253 () Int fresh_pf25_shift_bit23)
(define-fun let254 () Int (* let253 let252))
(define-fun let255 () Int 4194304)
(define-fun let256 () Int fresh_pf24_shift_bit22)
(define-fun let257 () Int (* let256 let255))
(define-fun let258 () Int 2097152)
(define-fun let259 () Int fresh_pf23_shift_bit21)
(define-fun let260 () Int (* let259 let258))
(define-fun let261 () Int 1048576)
(define-fun let262 () Int fresh_pf22_shift_bit20)
(define-fun let263 () Int (* let262 let261))
(define-fun let264 () Int 524288)
(define-fun let265 () Int fresh_pf21_shift_bit19)
(define-fun let266 () Int (* let265 let264))
(define-fun let267 () Int 262144)
(define-fun let268 () Int fresh_pf20_shift_bit18)
(define-fun let269 () Int (* let268 let267))
(define-fun let270 () Int 131072)
(define-fun let271 () Int fresh_pf19_shift_bit17)
(define-fun let272 () Int (* let271 let270))
(define-fun let273 () Int 65536)
(define-fun let274 () Int fresh_pf18_shift_bit16)
(define-fun let275 () Int (* let274 let273))
(define-fun let276 () Int (* let81 let129))
(define-fun let277 () Int (* let76 let134))
(define-fun let278 () Int (* let71 let139))
(define-fun let279 () Int (* let66 let144))
(define-fun let280 () Int (* let61 let149))
(define-fun let281 () Int (* let56 let154))
(define-fun let282 () Int (* let51 let159))
(define-fun let283 () Int (* let46 let119))
(define-fun let284 () Int (* let41 let168))
(define-fun let285 () Int (* let36 let173))
(define-fun let286 () Int (* let31 let178))
(define-fun let287 () Int (* let26 let110))
(define-fun let288 () Int (* let21 let187))
(define-fun let289 () Int (* let16 let101))
(define-fun let290 () Int (* let11 let92))
(define-fun let291 () Int (+ let0 let290 let289 let288 let287 let286 let285 let284 let283 let282 let281 let280 let279 let278 let277 let276 let275 let272 let269 let266 let263 let260 let257 let254 let251 let248 let245 let242 let239 let236 let233))
(define-fun let292 () Bool (= (mod (- let291 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let232 let232))
(define-fun let294 () Bool (= (mod (- let293 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let235 let235))
(define-fun let296 () Bool (= (mod (- let295 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let238 let238))
(define-fun let298 () Bool (= (mod (- let297 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let241 let241))
(define-fun let300 () Bool (= (mod (- let299 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let244 let244))
(define-fun let302 () Bool (= (mod (- let301 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let247 let247))
(define-fun let304 () Bool (= (mod (- let303 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let250 let250))
(define-fun let306 () Bool (= (mod (- let305 let250) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let253 let253))
(define-fun let308 () Bool (= (mod (- let307 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let256 let256))
(define-fun let310 () Bool (= (mod (- let309 let256) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let259 let259))
(define-fun let312 () Bool (= (mod (- let311 let259) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let262 let262))
(define-fun let314 () Bool (= (mod (- let313 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Int (* let265 let265))
(define-fun let316 () Bool (= (mod (- let315 let265) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Int (* let268 let268))
(define-fun let318 () Bool (= (mod (- let317 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Int (* let271 let271))
(define-fun let320 () Bool (= (mod (- let319 let271) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Int (* let274 let274))
(define-fun let322 () Bool (= (mod (- let321 let274) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Int (* let81 let81))
(define-fun let324 () Bool (= (mod (- let323 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let325 () Int (* let76 let76))
(define-fun let326 () Bool (= (mod (- let325 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Int (* let71 let71))
(define-fun let328 () Bool (= (mod (- let327 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let329 () Int (* let66 let66))
(define-fun let330 () Bool (= (mod (- let329 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let331 () Int (* let61 let61))
(define-fun let332 () Bool (= (mod (- let331 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let333 () Int (* let56 let56))
(define-fun let334 () Bool (= (mod (- let333 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let335 () Int (* let51 let51))
(define-fun let336 () Bool (= (mod (- let335 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let337 () Int (* let46 let46))
(define-fun let338 () Bool (= (mod (- let337 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let339 () Int (* let41 let41))
(define-fun let340 () Bool (= (mod (- let339 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let341 () Int (* let36 let36))
(define-fun let342 () Bool (= (mod (- let341 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let343 () Int (* let31 let31))
(define-fun let344 () Bool (= (mod (- let343 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let345 () Int (* let26 let26))
(define-fun let346 () Bool (= (mod (- let345 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let347 () Int (* let21 let21))
(define-fun let348 () Bool (= (mod (- let347 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let349 () Int (* let16 let16))
(define-fun let350 () Bool (= (mod (- let349 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let351 () Int (* let11 let11))
(define-fun let352 () Bool (= (mod (- let351 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let353 () Int (* let0 let0))
(define-fun let354 () Bool (= (mod (- let353 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let356 () Bool (= let355 let3))
(define-fun let357 () Int (ite let356 let2 let1))
(define-fun let358 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let359 () Bool (= let358 let3))
(define-fun let360 () Int (ite let359 let2 let1))
(define-fun let361 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let362 () Bool (= let361 let3))
(define-fun let363 () Int (ite let362 let2 let1))
(define-fun let364 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let365 () Bool (= let364 let3))
(define-fun let366 () Int (ite let365 let2 let1))
(define-fun let367 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let368 () Bool (= let367 let3))
(define-fun let369 () Int (ite let368 let2 let1))
(define-fun let370 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let371 () Bool (= let370 let3))
(define-fun let372 () Int (ite let371 let2 let1))
(define-fun let373 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let374 () Bool (= let373 let3))
(define-fun let375 () Int (ite let374 let2 let1))
(define-fun let376 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let377 () Bool (= let376 let3))
(define-fun let378 () Int (ite let377 let2 let1))
(define-fun let379 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let380 () Bool (= let379 let3))
(define-fun let381 () Int (ite let380 let2 let1))
(define-fun let382 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let383 () Bool (= let382 let3))
(define-fun let384 () Int (ite let383 let2 let1))
(define-fun let385 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let386 () Bool (= let385 let3))
(define-fun let387 () Int (ite let386 let2 let1))
(define-fun let388 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let389 () Bool (= let388 let3))
(define-fun let390 () Int (ite let389 let2 let1))
(define-fun let391 () Int (+ let390 let387 let384 let381 let378 let375 let372 let369 let366 let363 let360 let357))
(define-fun let392 () Int (* let226 let391))
(define-fun let393 () Bool (= (mod (- let392 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let394 () Int fresh_pf0_is_zero_inv)
(define-fun let395 () Int (* let394 let391))
(define-fun let396 () Bool (= (mod (- let395 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let397 () Bool (and let396 let393 let354 let352 let350 let348 let346 let344 let342 let340 let338 let336 let334 let332 let330 let328 let326 let324 let322 let320 let318 let316 let314 let312 let310 let308 let306 let304 let302 let300 let298 let296 let294 let292))
(define-fun let398 () Bool (=> let397 let86))
(define-fun let399 () Bool (not let398))
(define-fun let394!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let390!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let387!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let384!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let381!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let378!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let375!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let372!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let369!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let366!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let363!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let360!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let357!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let391!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let390!p let387!p) let384!p) let381!p) let378!p) let375!p) let372!p) let369!p) let366!p) let363!p) let360!p) let357!p))
(define-fun let395!p () (Poly Int) (PMul let394!p let391!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let227!p () (Poly Int) (PNeg let226!p))
(define-fun let228!p () (Poly Int) (PAdd let227!p let2!p))
(define-fun let392!p () (Poly Int) (PMul let226!p let391!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let353!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let351!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let349!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let347!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let345!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let343!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let341!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let339!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let337!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let335!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let333!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let331!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let329!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let327!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let325!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let323!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let274!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let321!p () (Poly Int) (PMul let274!p let274!p))
(define-fun let271!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let319!p () (Poly Int) (PMul let271!p let271!p))
(define-fun let268!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let317!p () (Poly Int) (PMul let268!p let268!p))
(define-fun let265!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let315!p () (Poly Int) (PMul let265!p let265!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let313!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let259!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let311!p () (Poly Int) (PMul let259!p let259!p))
(define-fun let256!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let309!p () (Poly Int) (PMul let256!p let256!p))
(define-fun let253!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let307!p () (Poly Int) (PMul let253!p let253!p))
(define-fun let250!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let305!p () (Poly Int) (PMul let250!p let250!p))
(define-fun let247!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let303!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let301!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let299!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let297!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf31_shift_bit29))
(define-fun let295!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf32_shift_bit30))
(define-fun let293!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let92!p () (Poly Int) (PConst 2))
(define-fun let290!p () (Poly Int) (PMul let11!p let92!p))
(define-fun let101!p () (Poly Int) (PConst 4))
(define-fun let289!p () (Poly Int) (PMul let16!p let101!p))
(define-fun let187!p () (Poly Int) (PConst 8))
(define-fun let288!p () (Poly Int) (PMul let21!p let187!p))
(define-fun let110!p () (Poly Int) (PConst 16))
(define-fun let287!p () (Poly Int) (PMul let26!p let110!p))
(define-fun let178!p () (Poly Int) (PConst 32))
(define-fun let286!p () (Poly Int) (PMul let31!p let178!p))
(define-fun let173!p () (Poly Int) (PConst 64))
(define-fun let285!p () (Poly Int) (PMul let36!p let173!p))
(define-fun let168!p () (Poly Int) (PConst 128))
(define-fun let284!p () (Poly Int) (PMul let41!p let168!p))
(define-fun let119!p () (Poly Int) (PConst 256))
(define-fun let283!p () (Poly Int) (PMul let46!p let119!p))
(define-fun let159!p () (Poly Int) (PConst 512))
(define-fun let282!p () (Poly Int) (PMul let51!p let159!p))
(define-fun let154!p () (Poly Int) (PConst 1024))
(define-fun let281!p () (Poly Int) (PMul let56!p let154!p))
(define-fun let149!p () (Poly Int) (PConst 2048))
(define-fun let280!p () (Poly Int) (PMul let61!p let149!p))
(define-fun let144!p () (Poly Int) (PConst 4096))
(define-fun let279!p () (Poly Int) (PMul let66!p let144!p))
(define-fun let139!p () (Poly Int) (PConst 8192))
(define-fun let278!p () (Poly Int) (PMul let71!p let139!p))
(define-fun let134!p () (Poly Int) (PConst 16384))
(define-fun let277!p () (Poly Int) (PMul let76!p let134!p))
(define-fun let129!p () (Poly Int) (PConst 32768))
(define-fun let276!p () (Poly Int) (PMul let81!p let129!p))
(define-fun let273!p () (Poly Int) (PConst 65536))
(define-fun let275!p () (Poly Int) (PMul let274!p let273!p))
(define-fun let270!p () (Poly Int) (PConst 131072))
(define-fun let272!p () (Poly Int) (PMul let271!p let270!p))
(define-fun let267!p () (Poly Int) (PConst 262144))
(define-fun let269!p () (Poly Int) (PMul let268!p let267!p))
(define-fun let264!p () (Poly Int) (PConst 524288))
(define-fun let266!p () (Poly Int) (PMul let265!p let264!p))
(define-fun let261!p () (Poly Int) (PConst 1048576))
(define-fun let263!p () (Poly Int) (PMul let262!p let261!p))
(define-fun let258!p () (Poly Int) (PConst 2097152))
(define-fun let260!p () (Poly Int) (PMul let259!p let258!p))
(define-fun let255!p () (Poly Int) (PConst 4194304))
(define-fun let257!p () (Poly Int) (PMul let256!p let255!p))
(define-fun let252!p () (Poly Int) (PConst 8388608))
(define-fun let254!p () (Poly Int) (PMul let253!p let252!p))
(define-fun let249!p () (Poly Int) (PConst 16777216))
(define-fun let251!p () (Poly Int) (PMul let250!p let249!p))
(define-fun let246!p () (Poly Int) (PConst 33554432))
(define-fun let248!p () (Poly Int) (PMul let247!p let246!p))
(define-fun let243!p () (Poly Int) (PConst 67108864))
(define-fun let245!p () (Poly Int) (PMul let244!p let243!p))
(define-fun let240!p () (Poly Int) (PConst 134217728))
(define-fun let242!p () (Poly Int) (PMul let241!p let240!p))
(define-fun let237!p () (Poly Int) (PConst 268435456))
(define-fun let239!p () (Poly Int) (PMul let238!p let237!p))
(define-fun let234!p () (Poly Int) (PConst 536870912))
(define-fun let236!p () (Poly Int) (PMul let235!p let234!p))
(define-fun let231!p () (Poly Int) (PConst 1073741824))
(define-fun let233!p () (Poly Int) (PMul let232!p let231!p))
(define-fun let291!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let290!p) let289!p) let288!p) let287!p) let286!p) let285!p) let284!p) let283!p) let282!p) let281!p) let280!p) let279!p) let278!p) let277!p) let276!p) let275!p) let272!p) let269!p) let266!p) let263!p) let260!p) let257!p) let254!p) let251!p) let248!p) let245!p) let242!p) let239!p) let236!p) let233!p))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let223!p () (Poly Int) (PConst 65535))
(define-fun let224!p () (Poly Int) (PMul let90!p let223!p))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let198!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let199!p () (Poly Int) (PMul let198!p let92!p))
(define-fun let194!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let195!p () (Poly Int) (PMul let194!p let101!p))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let191!p () (Poly Int) (PMul let190!p let187!p))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let186!p () (Poly Int) (PMul let185!p let110!p))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let182!p () (Poly Int) (PMul let181!p let178!p))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let177!p () (Poly Int) (PMul let176!p let173!p))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_24) let2!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let172!p () (Poly Int) (PMul let171!p let168!p))
(define-fun let166!p () (Poly Int) (PAdd (PMul (PConst sel_25) let2!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let167!p () (Poly Int) (PMul let166!p let119!p))
(define-fun let162!p () (Poly Int) (PAdd (PMul (PConst sel_26) let2!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let163!p () (Poly Int) (PMul let162!p let159!p))
(define-fun let157!p () (Poly Int) (PAdd (PMul (PConst sel_27) let2!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let158!p () (Poly Int) (PMul let157!p let154!p))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_28) let2!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let153!p () (Poly Int) (PMul let152!p let149!p))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_29) let2!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let148!p () (Poly Int) (PMul let147!p let144!p))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_30) let2!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let143!p () (Poly Int) (PMul let142!p let139!p))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_31) let2!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let138!p () (Poly Int) (PMul let137!p let134!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_32) let2!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let133!p () (Poly Int) (PMul let132!p let129!p))
(define-fun let200!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let90!p let199!p) let195!p) let191!p) let186!p) let182!p) let177!p) let172!p) let167!p) let163!p) let158!p) let153!p) let148!p) let143!p) let138!p) let133!p))
(define-fun let202!p () (Poly Int) (PMul let200!p let92!p))
(define-fun let201!p () (Poly Int) (PNeg let200!p))
(define-fun let203!p () (Poly Int) (PAdd let202!p let201!p))
(define-fun let204!p () (Poly Int) (PMul let97!p let203!p))
(define-fun let205!p () (Poly Int) (PAdd let204!p let200!p))
(define-fun let207!p () (Poly Int) (PMul let205!p let101!p))
(define-fun let206!p () (Poly Int) (PNeg let205!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let206!p))
(define-fun let209!p () (Poly Int) (PMul let106!p let208!p))
(define-fun let210!p () (Poly Int) (PAdd let209!p let205!p))
(define-fun let212!p () (Poly Int) (PMul let210!p let110!p))
(define-fun let211!p () (Poly Int) (PNeg let210!p))
(define-fun let213!p () (Poly Int) (PAdd let212!p let211!p))
(define-fun let214!p () (Poly Int) (PMul let115!p let213!p))
(define-fun let215!p () (Poly Int) (PAdd let214!p let210!p))
(define-fun let217!p () (Poly Int) (PMul let215!p let119!p))
(define-fun let216!p () (Poly Int) (PNeg let215!p))
(define-fun let218!p () (Poly Int) (PAdd let217!p let216!p))
(define-fun let219!p () (Poly Int) (PMul let124!p let218!p))
(define-fun let220!p () (Poly Int) (PAdd let219!p let215!p))
(define-fun let93!p () (Poly Int) (PMul let90!p let92!p))
(define-fun let91!p () (Poly Int) (PNeg let90!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let91!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let94!p))
(define-fun let99!p () (Poly Int) (PAdd let98!p let90!p))
(define-fun let102!p () (Poly Int) (PMul let99!p let101!p))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let100!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let99!p))
(define-fun let111!p () (Poly Int) (PMul let108!p let110!p))
(define-fun let109!p () (Poly Int) (PNeg let108!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let109!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let112!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let108!p))
(define-fun let120!p () (Poly Int) (PMul let117!p let119!p))
(define-fun let118!p () (Poly Int) (PNeg let117!p))
(define-fun let121!p () (Poly Int) (PAdd let120!p let118!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let121!p))
(define-fun let126!p () (Poly Int) (PAdd let125!p let117!p))
(define-fun let87!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let127!p () (Poly Int) (PAdd let126!p let87!p))
(define-fun let128!p () (Poly Int) (PMul let90!p let127!p))
(define-fun let221!p () (Poly Int) (PAdd let220!p let128!p))
(define-fun let222!p () (Poly Int) (PNeg let221!p))
(define-fun let225!p () (Poly Int) (PAdd let224!p let222!p))
(define-fun let229!p () (Poly Int) (PMul let228!p let225!p))
(define-fun let230!p () (Poly Int) (PAdd let229!p let221!p))
; native part
(assert (>= fresh_pf2_shift_bit0 0)) ; native 0
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_shift_bit1 0)) ; native 2
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf4_shift_bit2 0)) ; native 4
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf5_shift_bit3 0)) ; native 6
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_shift_bit4 0)) ; native 8
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf7_shift_bit5 0)) ; native 10
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_shift_bit6 0)) ; native 12
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_shift_bit7 0)) ; native 14
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf10_shift_bit8 0)) ; native 16
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf11_shift_bit9 0)) ; native 18
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_shift_bit10 0)) ; native 20
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf13_shift_bit11 0)) ; native 22
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf14_shift_bit12 0)) ; native 24
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf15_shift_bit13 0)) ; native 26
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf16_shift_bit14 0)) ; native 28
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf17_shift_bit15 0)) ; native 30
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf1_is_zero 0)) ; native 32
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf32_shift_bit30 0)) ; native 34
(assert (< fresh_pf32_shift_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf31_shift_bit29 0)) ; native 36
(assert (< fresh_pf31_shift_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf30_shift_bit28 0)) ; native 38
(assert (< fresh_pf30_shift_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf29_shift_bit27 0)) ; native 40
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf28_shift_bit26 0)) ; native 42
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf27_shift_bit25 0)) ; native 44
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf26_shift_bit24 0)) ; native 46
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf25_shift_bit23 0)) ; native 48
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf24_shift_bit22 0)) ; native 50
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf23_shift_bit21 0)) ; native 52
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf22_shift_bit20 0)) ; native 54
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf21_shift_bit19 0)) ; native 56
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf20_shift_bit18 0)) ; native 58
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf19_shift_bit17 0)) ; native 60
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf18_shift_bit16 0)) ; native 62
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 64
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert let396) ; native 66
(assert let393) ; native 67
(assert let354) ; native 68
(assert let352) ; native 69
(assert let350) ; native 70
(assert let348) ; native 71
(assert let346) ; native 72
(assert let344) ; native 73
(assert let342) ; native 74
(assert let340) ; native 75
(assert let338) ; native 76
(assert let336) ; native 77
(assert let334) ; native 78
(assert let332) ; native 79
(assert let330) ; native 80
(assert let328) ; native 81
(assert let326) ; native 82
(assert let324) ; native 83
(assert let322) ; native 84
(assert let320) ; native 85
(assert let318) ; native 86
(assert let316) ; native 87
(assert let314) ; native 88
(assert let312) ; native 89
(assert let310) ; native 90
(assert let308) ; native 91
(assert let306) ; native 92
(assert let304) ; native 93
(assert let302) ; native 94
(assert let300) ; native 95
(assert let298) ; native 96
(assert let296) ; native 97
(assert let294) ; native 98
(assert let292) ; native 99
(assert (not let86)) ; native 100
; selector definitions
(assert (= sel_1 (ite let389 1 0))) ; def sel_1
(assert (= sel_2 (ite let386 1 0))) ; def sel_2
(assert (= sel_3 (ite let383 1 0))) ; def sel_3
(assert (= sel_4 (ite let380 1 0))) ; def sel_4
(assert (= sel_5 (ite let377 1 0))) ; def sel_5
(assert (= sel_6 (ite let374 1 0))) ; def sel_6
(assert (= sel_7 (ite let371 1 0))) ; def sel_7
(assert (= sel_8 (ite let368 1 0))) ; def sel_8
(assert (= sel_9 (ite let365 1 0))) ; def sel_9
(assert (= sel_10 (ite let362 1 0))) ; def sel_10
(assert (= sel_11 (ite let359 1 0))) ; def sel_11
(assert (= sel_12 (ite let356 1 0))) ; def sel_12
(assert (= sel_13 (ite let89 1 0))) ; def sel_13
(assert (= sel_14 (ite let123 1 0))) ; def sel_14
(assert (= sel_15 (ite let114 1 0))) ; def sel_15
(assert (= sel_16 (ite let105 1 0))) ; def sel_16
(assert (= sel_17 (ite let96 1 0))) ; def sel_17
(assert (= sel_18 (ite let197 1 0))) ; def sel_18
(assert (= sel_19 (ite let193 1 0))) ; def sel_19
(assert (= sel_20 (ite let189 1 0))) ; def sel_20
(assert (= sel_21 (ite let184 1 0))) ; def sel_21
(assert (= sel_22 (ite let180 1 0))) ; def sel_22
(assert (= sel_23 (ite let175 1 0))) ; def sel_23
(assert (= sel_24 (ite let170 1 0))) ; def sel_24
(assert (= sel_25 (ite let165 1 0))) ; def sel_25
(assert (= sel_26 (ite let161 1 0))) ; def sel_26
(assert (= sel_27 (ite let156 1 0))) ; def sel_27
(assert (= sel_28 (ite let151 1 0))) ; def sel_28
(assert (= sel_29 (ite let146 1 0))) ; def sel_29
(assert (= sel_30 (ite let141 1 0))) ; def sel_30
(assert (= sel_31 (ite let136 1 0))) ; def sel_31
(assert (= sel_32 (ite let131 1 0))) ; def sel_32
; algebraic part
(assert (eqmodP1 let395!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let392!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let353!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let351!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let349!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let347!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let345!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let343!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let341!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let339!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let337!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let335!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let333!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let331!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let329!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let327!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let325!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let323!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let321!p let274!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let319!p let271!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let317!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let315!p let265!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let313!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let311!p let259!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let309!p let256!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let307!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let305!p let250!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let303!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let301!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let299!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let297!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let295!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let293!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let291!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(assert (eqP (PMul (PConst sel_9) (PSub (PConst sel_9) (PConst 1))) (PConst 0))) ; selfact sel_9
(assert (eqP (PMul (PConst sel_10) (PSub (PConst sel_10) (PConst 1))) (PConst 0))) ; selfact sel_10
(assert (eqP (PMul (PConst sel_11) (PSub (PConst sel_11) (PConst 1))) (PConst 0))) ; selfact sel_11
(assert (eqP (PMul (PConst sel_12) (PSub (PConst sel_12) (PConst 1))) (PConst 0))) ; selfact sel_12
(assert (eqP (PMul (PConst sel_13) (PSub (PConst sel_13) (PConst 1))) (PConst 0))) ; selfact sel_13
(assert (eqP (PMul (PConst sel_14) (PSub (PConst sel_14) (PConst 1))) (PConst 0))) ; selfact sel_14
(assert (eqP (PMul (PConst sel_15) (PSub (PConst sel_15) (PConst 1))) (PConst 0))) ; selfact sel_15
(assert (eqP (PMul (PConst sel_16) (PSub (PConst sel_16) (PConst 1))) (PConst 0))) ; selfact sel_16
(assert (eqP (PMul (PConst sel_17) (PSub (PConst sel_17) (PConst 1))) (PConst 0))) ; selfact sel_17
(assert (eqP (PMul (PConst sel_18) (PSub (PConst sel_18) (PConst 1))) (PConst 0))) ; selfact sel_18
(assert (eqP (PMul (PConst sel_19) (PSub (PConst sel_19) (PConst 1))) (PConst 0))) ; selfact sel_19
(assert (eqP (PMul (PConst sel_20) (PSub (PConst sel_20) (PConst 1))) (PConst 0))) ; selfact sel_20
(assert (eqP (PMul (PConst sel_21) (PSub (PConst sel_21) (PConst 1))) (PConst 0))) ; selfact sel_21
(assert (eqP (PMul (PConst sel_22) (PSub (PConst sel_22) (PConst 1))) (PConst 0))) ; selfact sel_22
(assert (eqP (PMul (PConst sel_23) (PSub (PConst sel_23) (PConst 1))) (PConst 0))) ; selfact sel_23
(assert (eqP (PMul (PConst sel_24) (PSub (PConst sel_24) (PConst 1))) (PConst 0))) ; selfact sel_24
(assert (eqP (PMul (PConst sel_25) (PSub (PConst sel_25) (PConst 1))) (PConst 0))) ; selfact sel_25
(assert (eqP (PMul (PConst sel_26) (PSub (PConst sel_26) (PConst 1))) (PConst 0))) ; selfact sel_26
(assert (eqP (PMul (PConst sel_27) (PSub (PConst sel_27) (PConst 1))) (PConst 0))) ; selfact sel_27
(assert (eqP (PMul (PConst sel_28) (PSub (PConst sel_28) (PConst 1))) (PConst 0))) ; selfact sel_28
(assert (eqP (PMul (PConst sel_29) (PSub (PConst sel_29) (PConst 1))) (PConst 0))) ; selfact sel_29
(assert (eqP (PMul (PConst sel_30) (PSub (PConst sel_30) (PConst 1))) (PConst 0))) ; selfact sel_30
(assert (eqP (PMul (PConst sel_31) (PSub (PConst sel_31) (PConst 1))) (PConst 0))) ; selfact sel_31
(assert (eqP (PMul (PConst sel_32) (PSub (PConst sel_32) (PConst 1))) (PConst 0))) ; selfact sel_32
(check-sat)
(exit)
