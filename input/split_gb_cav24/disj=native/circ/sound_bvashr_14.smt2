; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/0/1/0 other 62/0/62/0; selectors 28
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
(declare-fun b () (_ BitVec 14))
(declare-fun a () (_ BitVec 14))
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
(declare-fun fresh_pf1_is_zero () Int)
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
(declare-fun fresh_pf17_shift_bit15 () Int)
(declare-fun fresh_pf16_shift_bit14 () Int)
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
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 14) b)
(define-fun let5 () (_ BitVec 14) a)
(define-fun let6 () (_ BitVec 14) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf13_shift_bit11)
(define-fun let62 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_shift_bit12)
(define-fun let67 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf15_shift_bit13)
(define-fun let72 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let77 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let78 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let2 let1))
(define-fun let81 () Int (- let80))
(define-fun let82 () Int 2)
(define-fun let83 () Int (* let80 let82))
(define-fun let84 () Int (+ let83 let81))
(define-fun let85 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let2 let1))
(define-fun let88 () Int (* let87 let84))
(define-fun let89 () Int (+ let88 let80))
(define-fun let90 () Int (- let89))
(define-fun let91 () Int 4)
(define-fun let92 () Int (* let89 let91))
(define-fun let93 () Int (+ let92 let90))
(define-fun let94 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let95 () Bool (= let94 let3))
(define-fun let96 () Int (ite let95 let2 let1))
(define-fun let97 () Int (* let96 let93))
(define-fun let98 () Int (+ let97 let89))
(define-fun let99 () Int (- let98))
(define-fun let100 () Int 16)
(define-fun let101 () Int (* let98 let100))
(define-fun let102 () Int (+ let101 let99))
(define-fun let103 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let2 let1))
(define-fun let106 () Int (* let105 let102))
(define-fun let107 () Int (+ let106 let98))
(define-fun let108 () Int (- let107))
(define-fun let109 () Int 256)
(define-fun let110 () Int (* let107 let109))
(define-fun let111 () Int (+ let110 let108))
(define-fun let112 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let2 let1))
(define-fun let115 () Int (* let114 let111))
(define-fun let116 () Int (+ let115 let107))
(define-fun let117 () Int (+ let116 let77))
(define-fun let118 () Int (* let80 let117))
(define-fun let119 () Int 8192)
(define-fun let120 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let2 let1))
(define-fun let123 () Int (* let122 let119))
(define-fun let124 () Int 4096)
(define-fun let125 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let126 () Bool (= let125 let3))
(define-fun let127 () Int (ite let126 let2 let1))
(define-fun let128 () Int (* let127 let124))
(define-fun let129 () Int 2048)
(define-fun let130 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let2 let1))
(define-fun let133 () Int (* let132 let129))
(define-fun let134 () Int 1024)
(define-fun let135 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let2 let1))
(define-fun let138 () Int (* let137 let134))
(define-fun let139 () Int 512)
(define-fun let140 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let141 () Bool (= let140 let3))
(define-fun let142 () Int (ite let141 let2 let1))
(define-fun let143 () Int (* let142 let139))
(define-fun let144 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let2 let1))
(define-fun let147 () Int (* let146 let109))
(define-fun let148 () Int 128)
(define-fun let149 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let150 () Bool (= let149 let3))
(define-fun let151 () Int (ite let150 let2 let1))
(define-fun let152 () Int (* let151 let148))
(define-fun let153 () Int 64)
(define-fun let154 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let2 let1))
(define-fun let157 () Int (* let156 let153))
(define-fun let158 () Int 32)
(define-fun let159 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let2 let1))
(define-fun let162 () Int (* let161 let158))
(define-fun let163 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let164 () Bool (= let163 let3))
(define-fun let165 () Int (ite let164 let2 let1))
(define-fun let166 () Int (* let165 let100))
(define-fun let167 () Int 8)
(define-fun let168 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let169 () Bool (= let168 let3))
(define-fun let170 () Int (ite let169 let2 let1))
(define-fun let171 () Int (* let170 let167))
(define-fun let172 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let173 () Bool (= let172 let3))
(define-fun let174 () Int (ite let173 let2 let1))
(define-fun let175 () Int (* let174 let91))
(define-fun let176 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let177 () Bool (= let176 let3))
(define-fun let178 () Int (ite let177 let2 let1))
(define-fun let179 () Int (* let178 let82))
(define-fun let180 () Int (+ let80 let179 let175 let171 let166 let162 let157 let152 let147 let143 let138 let133 let128 let123))
(define-fun let181 () Int (- let180))
(define-fun let182 () Int (* let180 let82))
(define-fun let183 () Int (+ let182 let181))
(define-fun let184 () Int (* let87 let183))
(define-fun let185 () Int (+ let184 let180))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (* let185 let91))
(define-fun let188 () Int (+ let187 let186))
(define-fun let189 () Int (* let96 let188))
(define-fun let190 () Int (+ let189 let185))
(define-fun let191 () Int (- let190))
(define-fun let192 () Int (* let190 let100))
(define-fun let193 () Int (+ let192 let191))
(define-fun let194 () Int (* let105 let193))
(define-fun let195 () Int (+ let194 let190))
(define-fun let196 () Int (- let195))
(define-fun let197 () Int (* let195 let109))
(define-fun let198 () Int (+ let197 let196))
(define-fun let199 () Int (* let114 let198))
(define-fun let200 () Int (+ let199 let195))
(define-fun let201 () Int (+ let200 let118))
(define-fun let202 () Int (- let201))
(define-fun let203 () Int 16383)
(define-fun let204 () Int (* let80 let203))
(define-fun let205 () Int (+ let204 let202))
(define-fun let206 () Int fresh_pf1_is_zero)
(define-fun let207 () Int (- let206))
(define-fun let208 () Int (+ let207 let2))
(define-fun let209 () Int (* let208 let205))
(define-fun let210 () Int (+ let209 let201))
(define-fun let211 () Int 268435456)
(define-fun let212 () Int fresh_pf30_shift_bit28)
(define-fun let213 () Int (* let212 let211))
(define-fun let214 () Int 134217728)
(define-fun let215 () Int fresh_pf29_shift_bit27)
(define-fun let216 () Int (* let215 let214))
(define-fun let217 () Int 67108864)
(define-fun let218 () Int fresh_pf28_shift_bit26)
(define-fun let219 () Int (* let218 let217))
(define-fun let220 () Int 33554432)
(define-fun let221 () Int fresh_pf27_shift_bit25)
(define-fun let222 () Int (* let221 let220))
(define-fun let223 () Int 16777216)
(define-fun let224 () Int fresh_pf26_shift_bit24)
(define-fun let225 () Int (* let224 let223))
(define-fun let226 () Int 8388608)
(define-fun let227 () Int fresh_pf25_shift_bit23)
(define-fun let228 () Int (* let227 let226))
(define-fun let229 () Int 4194304)
(define-fun let230 () Int fresh_pf24_shift_bit22)
(define-fun let231 () Int (* let230 let229))
(define-fun let232 () Int 2097152)
(define-fun let233 () Int fresh_pf23_shift_bit21)
(define-fun let234 () Int (* let233 let232))
(define-fun let235 () Int 1048576)
(define-fun let236 () Int fresh_pf22_shift_bit20)
(define-fun let237 () Int (* let236 let235))
(define-fun let238 () Int 524288)
(define-fun let239 () Int fresh_pf21_shift_bit19)
(define-fun let240 () Int (* let239 let238))
(define-fun let241 () Int 262144)
(define-fun let242 () Int fresh_pf20_shift_bit18)
(define-fun let243 () Int (* let242 let241))
(define-fun let244 () Int 131072)
(define-fun let245 () Int fresh_pf19_shift_bit17)
(define-fun let246 () Int (* let245 let244))
(define-fun let247 () Int 65536)
(define-fun let248 () Int fresh_pf18_shift_bit16)
(define-fun let249 () Int (* let248 let247))
(define-fun let250 () Int 32768)
(define-fun let251 () Int fresh_pf17_shift_bit15)
(define-fun let252 () Int (* let251 let250))
(define-fun let253 () Int 16384)
(define-fun let254 () Int fresh_pf16_shift_bit14)
(define-fun let255 () Int (* let254 let253))
(define-fun let256 () Int (* let71 let119))
(define-fun let257 () Int (* let66 let124))
(define-fun let258 () Int (* let61 let129))
(define-fun let259 () Int (* let56 let134))
(define-fun let260 () Int (* let51 let139))
(define-fun let261 () Int (* let46 let109))
(define-fun let262 () Int (* let41 let148))
(define-fun let263 () Int (* let36 let153))
(define-fun let264 () Int (* let31 let158))
(define-fun let265 () Int (* let26 let100))
(define-fun let266 () Int (* let21 let167))
(define-fun let267 () Int (* let16 let91))
(define-fun let268 () Int (* let11 let82))
(define-fun let269 () Int (+ let0 let268 let267 let266 let265 let264 let263 let262 let261 let260 let259 let258 let257 let256 let255 let252 let249 let246 let243 let240 let237 let234 let231 let228 let225 let222 let219 let216 let213))
(define-fun let270 () Bool (= (mod (- let269 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let212 let212))
(define-fun let272 () Bool (= (mod (- let271 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let215 let215))
(define-fun let274 () Bool (= (mod (- let273 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let218 let218))
(define-fun let276 () Bool (= (mod (- let275 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let221 let221))
(define-fun let278 () Bool (= (mod (- let277 let221) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let224 let224))
(define-fun let280 () Bool (= (mod (- let279 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let227 let227))
(define-fun let282 () Bool (= (mod (- let281 let227) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let230 let230))
(define-fun let284 () Bool (= (mod (- let283 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let233 let233))
(define-fun let286 () Bool (= (mod (- let285 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let236 let236))
(define-fun let288 () Bool (= (mod (- let287 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let239 let239))
(define-fun let290 () Bool (= (mod (- let289 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let242 let242))
(define-fun let292 () Bool (= (mod (- let291 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let245 let245))
(define-fun let294 () Bool (= (mod (- let293 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let248 let248))
(define-fun let296 () Bool (= (mod (- let295 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let251 let251))
(define-fun let298 () Bool (= (mod (- let297 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let254 let254))
(define-fun let300 () Bool (= (mod (- let299 let254) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let71 let71))
(define-fun let302 () Bool (= (mod (- let301 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let66 let66))
(define-fun let304 () Bool (= (mod (- let303 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let61 let61))
(define-fun let306 () Bool (= (mod (- let305 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let56 let56))
(define-fun let308 () Bool (= (mod (- let307 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let51 let51))
(define-fun let310 () Bool (= (mod (- let309 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let46 let46))
(define-fun let312 () Bool (= (mod (- let311 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let41 let41))
(define-fun let314 () Bool (= (mod (- let313 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Int (* let36 let36))
(define-fun let316 () Bool (= (mod (- let315 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Int (* let31 let31))
(define-fun let318 () Bool (= (mod (- let317 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Int (* let26 let26))
(define-fun let320 () Bool (= (mod (- let319 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Int (* let21 let21))
(define-fun let322 () Bool (= (mod (- let321 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Int (* let16 let16))
(define-fun let324 () Bool (= (mod (- let323 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let325 () Int (* let11 let11))
(define-fun let326 () Bool (= (mod (- let325 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Int (* let0 let0))
(define-fun let328 () Bool (= (mod (- let327 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let329 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let330 () Bool (= let329 let3))
(define-fun let331 () Int (ite let330 let2 let1))
(define-fun let332 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let333 () Bool (= let332 let3))
(define-fun let334 () Int (ite let333 let2 let1))
(define-fun let335 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let336 () Bool (= let335 let3))
(define-fun let337 () Int (ite let336 let2 let1))
(define-fun let338 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let339 () Bool (= let338 let3))
(define-fun let340 () Int (ite let339 let2 let1))
(define-fun let341 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let342 () Bool (= let341 let3))
(define-fun let343 () Int (ite let342 let2 let1))
(define-fun let344 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let345 () Bool (= let344 let3))
(define-fun let346 () Int (ite let345 let2 let1))
(define-fun let347 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let348 () Bool (= let347 let3))
(define-fun let349 () Int (ite let348 let2 let1))
(define-fun let350 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let351 () Bool (= let350 let3))
(define-fun let352 () Int (ite let351 let2 let1))
(define-fun let353 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let354 () Bool (= let353 let3))
(define-fun let355 () Int (ite let354 let2 let1))
(define-fun let356 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let357 () Bool (= let356 let3))
(define-fun let358 () Int (ite let357 let2 let1))
(define-fun let359 () Int (+ let358 let355 let352 let349 let346 let343 let340 let337 let334 let331))
(define-fun let360 () Int (* let206 let359))
(define-fun let361 () Bool (= (mod (- let360 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let362 () Int fresh_pf0_is_zero_inv)
(define-fun let363 () Int (* let362 let359))
(define-fun let364 () Bool (= (mod (- let363 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let365 () Bool (and let364 let361 let328 let326 let324 let322 let320 let318 let316 let314 let312 let310 let308 let306 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270))
(define-fun let366 () Bool (=> let365 let76))
(define-fun let367 () Bool (not let366))
(define-fun let362!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let358!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let355!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let352!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let349!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let346!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let343!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let340!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let337!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let334!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let331!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let359!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let358!p let355!p) let352!p) let349!p) let346!p) let343!p) let340!p) let337!p) let334!p) let331!p))
(define-fun let363!p () (Poly Int) (PMul let362!p let359!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let207!p () (Poly Int) (PNeg let206!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let2!p))
(define-fun let360!p () (Poly Int) (PMul let206!p let359!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let327!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let325!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let323!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let321!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let319!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let317!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let315!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let313!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let311!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let309!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let307!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let305!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let303!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let301!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let254!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let299!p () (Poly Int) (PMul let254!p let254!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let297!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let248!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let295!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let293!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let291!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let289!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let287!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let285!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let283!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let227!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let281!p () (Poly Int) (PMul let227!p let227!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let279!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let221!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let277!p () (Poly Int) (PMul let221!p let221!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let275!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let215!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let273!p () (Poly Int) (PMul let215!p let215!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let271!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let82!p () (Poly Int) (PConst 2))
(define-fun let268!p () (Poly Int) (PMul let11!p let82!p))
(define-fun let91!p () (Poly Int) (PConst 4))
(define-fun let267!p () (Poly Int) (PMul let16!p let91!p))
(define-fun let167!p () (Poly Int) (PConst 8))
(define-fun let266!p () (Poly Int) (PMul let21!p let167!p))
(define-fun let100!p () (Poly Int) (PConst 16))
(define-fun let265!p () (Poly Int) (PMul let26!p let100!p))
(define-fun let158!p () (Poly Int) (PConst 32))
(define-fun let264!p () (Poly Int) (PMul let31!p let158!p))
(define-fun let153!p () (Poly Int) (PConst 64))
(define-fun let263!p () (Poly Int) (PMul let36!p let153!p))
(define-fun let148!p () (Poly Int) (PConst 128))
(define-fun let262!p () (Poly Int) (PMul let41!p let148!p))
(define-fun let109!p () (Poly Int) (PConst 256))
(define-fun let261!p () (Poly Int) (PMul let46!p let109!p))
(define-fun let139!p () (Poly Int) (PConst 512))
(define-fun let260!p () (Poly Int) (PMul let51!p let139!p))
(define-fun let134!p () (Poly Int) (PConst 1024))
(define-fun let259!p () (Poly Int) (PMul let56!p let134!p))
(define-fun let129!p () (Poly Int) (PConst 2048))
(define-fun let258!p () (Poly Int) (PMul let61!p let129!p))
(define-fun let124!p () (Poly Int) (PConst 4096))
(define-fun let257!p () (Poly Int) (PMul let66!p let124!p))
(define-fun let119!p () (Poly Int) (PConst 8192))
(define-fun let256!p () (Poly Int) (PMul let71!p let119!p))
(define-fun let253!p () (Poly Int) (PConst 16384))
(define-fun let255!p () (Poly Int) (PMul let254!p let253!p))
(define-fun let250!p () (Poly Int) (PConst 32768))
(define-fun let252!p () (Poly Int) (PMul let251!p let250!p))
(define-fun let247!p () (Poly Int) (PConst 65536))
(define-fun let249!p () (Poly Int) (PMul let248!p let247!p))
(define-fun let244!p () (Poly Int) (PConst 131072))
(define-fun let246!p () (Poly Int) (PMul let245!p let244!p))
(define-fun let241!p () (Poly Int) (PConst 262144))
(define-fun let243!p () (Poly Int) (PMul let242!p let241!p))
(define-fun let238!p () (Poly Int) (PConst 524288))
(define-fun let240!p () (Poly Int) (PMul let239!p let238!p))
(define-fun let235!p () (Poly Int) (PConst 1048576))
(define-fun let237!p () (Poly Int) (PMul let236!p let235!p))
(define-fun let232!p () (Poly Int) (PConst 2097152))
(define-fun let234!p () (Poly Int) (PMul let233!p let232!p))
(define-fun let229!p () (Poly Int) (PConst 4194304))
(define-fun let231!p () (Poly Int) (PMul let230!p let229!p))
(define-fun let226!p () (Poly Int) (PConst 8388608))
(define-fun let228!p () (Poly Int) (PMul let227!p let226!p))
(define-fun let223!p () (Poly Int) (PConst 16777216))
(define-fun let225!p () (Poly Int) (PMul let224!p let223!p))
(define-fun let220!p () (Poly Int) (PConst 33554432))
(define-fun let222!p () (Poly Int) (PMul let221!p let220!p))
(define-fun let217!p () (Poly Int) (PConst 67108864))
(define-fun let219!p () (Poly Int) (PMul let218!p let217!p))
(define-fun let214!p () (Poly Int) (PConst 134217728))
(define-fun let216!p () (Poly Int) (PMul let215!p let214!p))
(define-fun let211!p () (Poly Int) (PConst 268435456))
(define-fun let213!p () (Poly Int) (PMul let212!p let211!p))
(define-fun let269!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let268!p) let267!p) let266!p) let265!p) let264!p) let263!p) let262!p) let261!p) let260!p) let259!p) let258!p) let257!p) let256!p) let255!p) let252!p) let249!p) let246!p) let243!p) let240!p) let237!p) let234!p) let231!p) let228!p) let225!p) let222!p) let219!p) let216!p) let213!p))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let203!p () (Poly Int) (PConst 16383))
(define-fun let204!p () (Poly Int) (PMul let80!p let203!p))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let178!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let179!p () (Poly Int) (PMul let178!p let82!p))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let175!p () (Poly Int) (PMul let174!p let91!p))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let171!p () (Poly Int) (PMul let170!p let167!p))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let166!p () (Poly Int) (PMul let165!p let100!p))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let162!p () (Poly Int) (PMul let161!p let158!p))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let157!p () (Poly Int) (PMul let156!p let153!p))
(define-fun let151!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let152!p () (Poly Int) (PMul let151!p let148!p))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let147!p () (Poly Int) (PMul let146!p let109!p))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_24) let2!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let143!p () (Poly Int) (PMul let142!p let139!p))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_25) let2!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let138!p () (Poly Int) (PMul let137!p let134!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_26) let2!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let133!p () (Poly Int) (PMul let132!p let129!p))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_27) let2!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let128!p () (Poly Int) (PMul let127!p let124!p))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_28) let2!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let123!p () (Poly Int) (PMul let122!p let119!p))
(define-fun let180!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let80!p let179!p) let175!p) let171!p) let166!p) let162!p) let157!p) let152!p) let147!p) let143!p) let138!p) let133!p) let128!p) let123!p))
(define-fun let182!p () (Poly Int) (PMul let180!p let82!p))
(define-fun let181!p () (Poly Int) (PNeg let180!p))
(define-fun let183!p () (Poly Int) (PAdd let182!p let181!p))
(define-fun let184!p () (Poly Int) (PMul let87!p let183!p))
(define-fun let185!p () (Poly Int) (PAdd let184!p let180!p))
(define-fun let187!p () (Poly Int) (PMul let185!p let91!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let186!p))
(define-fun let189!p () (Poly Int) (PMul let96!p let188!p))
(define-fun let190!p () (Poly Int) (PAdd let189!p let185!p))
(define-fun let192!p () (Poly Int) (PMul let190!p let100!p))
(define-fun let191!p () (Poly Int) (PNeg let190!p))
(define-fun let193!p () (Poly Int) (PAdd let192!p let191!p))
(define-fun let194!p () (Poly Int) (PMul let105!p let193!p))
(define-fun let195!p () (Poly Int) (PAdd let194!p let190!p))
(define-fun let197!p () (Poly Int) (PMul let195!p let109!p))
(define-fun let196!p () (Poly Int) (PNeg let195!p))
(define-fun let198!p () (Poly Int) (PAdd let197!p let196!p))
(define-fun let199!p () (Poly Int) (PMul let114!p let198!p))
(define-fun let200!p () (Poly Int) (PAdd let199!p let195!p))
(define-fun let83!p () (Poly Int) (PMul let80!p let82!p))
(define-fun let81!p () (Poly Int) (PNeg let80!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let81!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let84!p))
(define-fun let89!p () (Poly Int) (PAdd let88!p let80!p))
(define-fun let92!p () (Poly Int) (PMul let89!p let91!p))
(define-fun let90!p () (Poly Int) (PNeg let89!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let90!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let93!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let89!p))
(define-fun let101!p () (Poly Int) (PMul let98!p let100!p))
(define-fun let99!p () (Poly Int) (PNeg let98!p))
(define-fun let102!p () (Poly Int) (PAdd let101!p let99!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let102!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let98!p))
(define-fun let110!p () (Poly Int) (PMul let107!p let109!p))
(define-fun let108!p () (Poly Int) (PNeg let107!p))
(define-fun let111!p () (Poly Int) (PAdd let110!p let108!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let111!p))
(define-fun let116!p () (Poly Int) (PAdd let115!p let107!p))
(define-fun let77!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let117!p () (Poly Int) (PAdd let116!p let77!p))
(define-fun let118!p () (Poly Int) (PMul let80!p let117!p))
(define-fun let201!p () (Poly Int) (PAdd let200!p let118!p))
(define-fun let202!p () (Poly Int) (PNeg let201!p))
(define-fun let205!p () (Poly Int) (PAdd let204!p let202!p))
(define-fun let209!p () (Poly Int) (PMul let208!p let205!p))
(define-fun let210!p () (Poly Int) (PAdd let209!p let201!p))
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
(assert (>= fresh_pf1_is_zero 0)) ; native 28
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf30_shift_bit28 0)) ; native 30
(assert (< fresh_pf30_shift_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf29_shift_bit27 0)) ; native 32
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf28_shift_bit26 0)) ; native 34
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf27_shift_bit25 0)) ; native 36
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf26_shift_bit24 0)) ; native 38
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf25_shift_bit23 0)) ; native 40
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf24_shift_bit22 0)) ; native 42
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf23_shift_bit21 0)) ; native 44
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf22_shift_bit20 0)) ; native 46
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf21_shift_bit19 0)) ; native 48
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf20_shift_bit18 0)) ; native 50
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf19_shift_bit17 0)) ; native 52
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf18_shift_bit16 0)) ; native 54
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf17_shift_bit15 0)) ; native 56
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf16_shift_bit14 0)) ; native 58
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 60
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert let364) ; native 62
(assert let361) ; native 63
(assert let328) ; native 64
(assert let326) ; native 65
(assert let324) ; native 66
(assert let322) ; native 67
(assert let320) ; native 68
(assert let318) ; native 69
(assert let316) ; native 70
(assert let314) ; native 71
(assert let312) ; native 72
(assert let310) ; native 73
(assert let308) ; native 74
(assert let306) ; native 75
(assert let304) ; native 76
(assert let302) ; native 77
(assert let300) ; native 78
(assert let298) ; native 79
(assert let296) ; native 80
(assert let294) ; native 81
(assert let292) ; native 82
(assert let290) ; native 83
(assert let288) ; native 84
(assert let286) ; native 85
(assert let284) ; native 86
(assert let282) ; native 87
(assert let280) ; native 88
(assert let278) ; native 89
(assert let276) ; native 90
(assert let274) ; native 91
(assert let272) ; native 92
(assert let270) ; native 93
(assert (not let76)) ; native 94
; selector definitions
(assert (= sel_1 (ite let357 1 0))) ; def sel_1
(assert (= sel_2 (ite let354 1 0))) ; def sel_2
(assert (= sel_3 (ite let351 1 0))) ; def sel_3
(assert (= sel_4 (ite let348 1 0))) ; def sel_4
(assert (= sel_5 (ite let345 1 0))) ; def sel_5
(assert (= sel_6 (ite let342 1 0))) ; def sel_6
(assert (= sel_7 (ite let339 1 0))) ; def sel_7
(assert (= sel_8 (ite let336 1 0))) ; def sel_8
(assert (= sel_9 (ite let333 1 0))) ; def sel_9
(assert (= sel_10 (ite let330 1 0))) ; def sel_10
(assert (= sel_11 (ite let79 1 0))) ; def sel_11
(assert (= sel_12 (ite let113 1 0))) ; def sel_12
(assert (= sel_13 (ite let104 1 0))) ; def sel_13
(assert (= sel_14 (ite let95 1 0))) ; def sel_14
(assert (= sel_15 (ite let86 1 0))) ; def sel_15
(assert (= sel_16 (ite let177 1 0))) ; def sel_16
(assert (= sel_17 (ite let173 1 0))) ; def sel_17
(assert (= sel_18 (ite let169 1 0))) ; def sel_18
(assert (= sel_19 (ite let164 1 0))) ; def sel_19
(assert (= sel_20 (ite let160 1 0))) ; def sel_20
(assert (= sel_21 (ite let155 1 0))) ; def sel_21
(assert (= sel_22 (ite let150 1 0))) ; def sel_22
(assert (= sel_23 (ite let145 1 0))) ; def sel_23
(assert (= sel_24 (ite let141 1 0))) ; def sel_24
(assert (= sel_25 (ite let136 1 0))) ; def sel_25
(assert (= sel_26 (ite let131 1 0))) ; def sel_26
(assert (= sel_27 (ite let126 1 0))) ; def sel_27
(assert (= sel_28 (ite let121 1 0))) ; def sel_28
; algebraic part
(assert (eqmodP1 let363!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let360!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let327!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let325!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let323!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let321!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let319!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let317!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let315!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let313!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let311!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let309!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let307!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let305!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let303!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let301!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let299!p let254!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let297!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let295!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let293!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let291!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let289!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let287!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let285!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let283!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let281!p let227!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let279!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let277!p let221!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let275!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let273!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let271!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let269!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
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
(check-sat)
(exit)
