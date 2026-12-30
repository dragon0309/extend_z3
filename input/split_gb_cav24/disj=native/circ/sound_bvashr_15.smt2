; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 33/33/33/33 disj 0/0/0/0 neg 1/0/1/0 other 64/0/64/0; selectors 30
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
(declare-fun b () (_ BitVec 15))
(declare-fun a () (_ BitVec 15))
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
(declare-fun fresh_pf1_is_zero () Int)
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
(declare-fun fresh_pf17_shift_bit15 () Int)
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
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 15) b)
(define-fun let5 () (_ BitVec 15) a)
(define-fun let6 () (_ BitVec 15) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf13_shift_bit11)
(define-fun let62 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_shift_bit12)
(define-fun let67 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf15_shift_bit13)
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf16_shift_bit14)
(define-fun let77 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Bool (and let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let82 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let83 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let84 () Bool (= let83 let3))
(define-fun let85 () Int (ite let84 let2 let1))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int 2)
(define-fun let88 () Int (* let85 let87))
(define-fun let89 () Int (+ let88 let86))
(define-fun let90 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let2 let1))
(define-fun let93 () Int (* let92 let89))
(define-fun let94 () Int (+ let93 let85))
(define-fun let95 () Int (- let94))
(define-fun let96 () Int 4)
(define-fun let97 () Int (* let94 let96))
(define-fun let98 () Int (+ let97 let95))
(define-fun let99 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let100 () Bool (= let99 let3))
(define-fun let101 () Int (ite let100 let2 let1))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Int (+ let102 let94))
(define-fun let104 () Int (- let103))
(define-fun let105 () Int 16)
(define-fun let106 () Int (* let103 let105))
(define-fun let107 () Int (+ let106 let104))
(define-fun let108 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let2 let1))
(define-fun let111 () Int (* let110 let107))
(define-fun let112 () Int (+ let111 let103))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int 256)
(define-fun let115 () Int (* let112 let114))
(define-fun let116 () Int (+ let115 let113))
(define-fun let117 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let2 let1))
(define-fun let120 () Int (* let119 let116))
(define-fun let121 () Int (+ let120 let112))
(define-fun let122 () Int (+ let121 let82))
(define-fun let123 () Int (* let85 let122))
(define-fun let124 () Int 16384)
(define-fun let125 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let126 () Bool (= let125 let3))
(define-fun let127 () Int (ite let126 let2 let1))
(define-fun let128 () Int (* let127 let124))
(define-fun let129 () Int 8192)
(define-fun let130 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let2 let1))
(define-fun let133 () Int (* let132 let129))
(define-fun let134 () Int 4096)
(define-fun let135 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let2 let1))
(define-fun let138 () Int (* let137 let134))
(define-fun let139 () Int 2048)
(define-fun let140 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let141 () Bool (= let140 let3))
(define-fun let142 () Int (ite let141 let2 let1))
(define-fun let143 () Int (* let142 let139))
(define-fun let144 () Int 1024)
(define-fun let145 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let2 let1))
(define-fun let148 () Int (* let147 let144))
(define-fun let149 () Int 512)
(define-fun let150 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let2 let1))
(define-fun let153 () Int (* let152 let149))
(define-fun let154 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let2 let1))
(define-fun let157 () Int (* let156 let114))
(define-fun let158 () Int 128)
(define-fun let159 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let2 let1))
(define-fun let162 () Int (* let161 let158))
(define-fun let163 () Int 64)
(define-fun let164 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let165 () Bool (= let164 let3))
(define-fun let166 () Int (ite let165 let2 let1))
(define-fun let167 () Int (* let166 let163))
(define-fun let168 () Int 32)
(define-fun let169 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let2 let1))
(define-fun let172 () Int (* let171 let168))
(define-fun let173 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let174 () Bool (= let173 let3))
(define-fun let175 () Int (ite let174 let2 let1))
(define-fun let176 () Int (* let175 let105))
(define-fun let177 () Int 8)
(define-fun let178 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let2 let1))
(define-fun let181 () Int (* let180 let177))
(define-fun let182 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let183 () Bool (= let182 let3))
(define-fun let184 () Int (ite let183 let2 let1))
(define-fun let185 () Int (* let184 let96))
(define-fun let186 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let187 () Bool (= let186 let3))
(define-fun let188 () Int (ite let187 let2 let1))
(define-fun let189 () Int (* let188 let87))
(define-fun let190 () Int (+ let85 let189 let185 let181 let176 let172 let167 let162 let157 let153 let148 let143 let138 let133 let128))
(define-fun let191 () Int (- let190))
(define-fun let192 () Int (* let190 let87))
(define-fun let193 () Int (+ let192 let191))
(define-fun let194 () Int (* let92 let193))
(define-fun let195 () Int (+ let194 let190))
(define-fun let196 () Int (- let195))
(define-fun let197 () Int (* let195 let96))
(define-fun let198 () Int (+ let197 let196))
(define-fun let199 () Int (* let101 let198))
(define-fun let200 () Int (+ let199 let195))
(define-fun let201 () Int (- let200))
(define-fun let202 () Int (* let200 let105))
(define-fun let203 () Int (+ let202 let201))
(define-fun let204 () Int (* let110 let203))
(define-fun let205 () Int (+ let204 let200))
(define-fun let206 () Int (- let205))
(define-fun let207 () Int (* let205 let114))
(define-fun let208 () Int (+ let207 let206))
(define-fun let209 () Int (* let119 let208))
(define-fun let210 () Int (+ let209 let205))
(define-fun let211 () Int (+ let210 let123))
(define-fun let212 () Int (- let211))
(define-fun let213 () Int 32767)
(define-fun let214 () Int (* let85 let213))
(define-fun let215 () Int (+ let214 let212))
(define-fun let216 () Int fresh_pf1_is_zero)
(define-fun let217 () Int (- let216))
(define-fun let218 () Int (+ let217 let2))
(define-fun let219 () Int (* let218 let215))
(define-fun let220 () Int (+ let219 let211))
(define-fun let221 () Int 536870912)
(define-fun let222 () Int fresh_pf31_shift_bit29)
(define-fun let223 () Int (* let222 let221))
(define-fun let224 () Int 268435456)
(define-fun let225 () Int fresh_pf30_shift_bit28)
(define-fun let226 () Int (* let225 let224))
(define-fun let227 () Int 134217728)
(define-fun let228 () Int fresh_pf29_shift_bit27)
(define-fun let229 () Int (* let228 let227))
(define-fun let230 () Int 67108864)
(define-fun let231 () Int fresh_pf28_shift_bit26)
(define-fun let232 () Int (* let231 let230))
(define-fun let233 () Int 33554432)
(define-fun let234 () Int fresh_pf27_shift_bit25)
(define-fun let235 () Int (* let234 let233))
(define-fun let236 () Int 16777216)
(define-fun let237 () Int fresh_pf26_shift_bit24)
(define-fun let238 () Int (* let237 let236))
(define-fun let239 () Int 8388608)
(define-fun let240 () Int fresh_pf25_shift_bit23)
(define-fun let241 () Int (* let240 let239))
(define-fun let242 () Int 4194304)
(define-fun let243 () Int fresh_pf24_shift_bit22)
(define-fun let244 () Int (* let243 let242))
(define-fun let245 () Int 2097152)
(define-fun let246 () Int fresh_pf23_shift_bit21)
(define-fun let247 () Int (* let246 let245))
(define-fun let248 () Int 1048576)
(define-fun let249 () Int fresh_pf22_shift_bit20)
(define-fun let250 () Int (* let249 let248))
(define-fun let251 () Int 524288)
(define-fun let252 () Int fresh_pf21_shift_bit19)
(define-fun let253 () Int (* let252 let251))
(define-fun let254 () Int 262144)
(define-fun let255 () Int fresh_pf20_shift_bit18)
(define-fun let256 () Int (* let255 let254))
(define-fun let257 () Int 131072)
(define-fun let258 () Int fresh_pf19_shift_bit17)
(define-fun let259 () Int (* let258 let257))
(define-fun let260 () Int 65536)
(define-fun let261 () Int fresh_pf18_shift_bit16)
(define-fun let262 () Int (* let261 let260))
(define-fun let263 () Int 32768)
(define-fun let264 () Int fresh_pf17_shift_bit15)
(define-fun let265 () Int (* let264 let263))
(define-fun let266 () Int (* let76 let124))
(define-fun let267 () Int (* let71 let129))
(define-fun let268 () Int (* let66 let134))
(define-fun let269 () Int (* let61 let139))
(define-fun let270 () Int (* let56 let144))
(define-fun let271 () Int (* let51 let149))
(define-fun let272 () Int (* let46 let114))
(define-fun let273 () Int (* let41 let158))
(define-fun let274 () Int (* let36 let163))
(define-fun let275 () Int (* let31 let168))
(define-fun let276 () Int (* let26 let105))
(define-fun let277 () Int (* let21 let177))
(define-fun let278 () Int (* let16 let96))
(define-fun let279 () Int (* let11 let87))
(define-fun let280 () Int (+ let0 let279 let278 let277 let276 let275 let274 let273 let272 let271 let270 let269 let268 let267 let266 let265 let262 let259 let256 let253 let250 let247 let244 let241 let238 let235 let232 let229 let226 let223))
(define-fun let281 () Bool (= (mod (- let280 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let222 let222))
(define-fun let283 () Bool (= (mod (- let282 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let225 let225))
(define-fun let285 () Bool (= (mod (- let284 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let228 let228))
(define-fun let287 () Bool (= (mod (- let286 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let231 let231))
(define-fun let289 () Bool (= (mod (- let288 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let234 let234))
(define-fun let291 () Bool (= (mod (- let290 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let237 let237))
(define-fun let293 () Bool (= (mod (- let292 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let240 let240))
(define-fun let295 () Bool (= (mod (- let294 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let243 let243))
(define-fun let297 () Bool (= (mod (- let296 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let246 let246))
(define-fun let299 () Bool (= (mod (- let298 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let249 let249))
(define-fun let301 () Bool (= (mod (- let300 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let252 let252))
(define-fun let303 () Bool (= (mod (- let302 let252) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let255 let255))
(define-fun let305 () Bool (= (mod (- let304 let255) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let258 let258))
(define-fun let307 () Bool (= (mod (- let306 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let261 let261))
(define-fun let309 () Bool (= (mod (- let308 let261) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let264 let264))
(define-fun let311 () Bool (= (mod (- let310 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let76 let76))
(define-fun let313 () Bool (= (mod (- let312 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let71 let71))
(define-fun let315 () Bool (= (mod (- let314 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Int (* let66 let66))
(define-fun let317 () Bool (= (mod (- let316 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Int (* let61 let61))
(define-fun let319 () Bool (= (mod (- let318 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Int (* let56 let56))
(define-fun let321 () Bool (= (mod (- let320 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Int (* let51 let51))
(define-fun let323 () Bool (= (mod (- let322 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Int (* let46 let46))
(define-fun let325 () Bool (= (mod (- let324 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Int (* let41 let41))
(define-fun let327 () Bool (= (mod (- let326 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let328 () Int (* let36 let36))
(define-fun let329 () Bool (= (mod (- let328 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Int (* let31 let31))
(define-fun let331 () Bool (= (mod (- let330 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let26 let26))
(define-fun let333 () Bool (= (mod (- let332 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Int (* let21 let21))
(define-fun let335 () Bool (= (mod (- let334 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int (* let16 let16))
(define-fun let337 () Bool (= (mod (- let336 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int (* let11 let11))
(define-fun let339 () Bool (= (mod (- let338 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Int (* let0 let0))
(define-fun let341 () Bool (= (mod (- let340 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let343 () Bool (= let342 let3))
(define-fun let344 () Int (ite let343 let2 let1))
(define-fun let345 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let346 () Bool (= let345 let3))
(define-fun let347 () Int (ite let346 let2 let1))
(define-fun let348 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let349 () Bool (= let348 let3))
(define-fun let350 () Int (ite let349 let2 let1))
(define-fun let351 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let352 () Bool (= let351 let3))
(define-fun let353 () Int (ite let352 let2 let1))
(define-fun let354 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let355 () Bool (= let354 let3))
(define-fun let356 () Int (ite let355 let2 let1))
(define-fun let357 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let358 () Bool (= let357 let3))
(define-fun let359 () Int (ite let358 let2 let1))
(define-fun let360 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let361 () Bool (= let360 let3))
(define-fun let362 () Int (ite let361 let2 let1))
(define-fun let363 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let364 () Bool (= let363 let3))
(define-fun let365 () Int (ite let364 let2 let1))
(define-fun let366 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let367 () Bool (= let366 let3))
(define-fun let368 () Int (ite let367 let2 let1))
(define-fun let369 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let370 () Bool (= let369 let3))
(define-fun let371 () Int (ite let370 let2 let1))
(define-fun let372 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let373 () Bool (= let372 let3))
(define-fun let374 () Int (ite let373 let2 let1))
(define-fun let375 () Int (+ let374 let371 let368 let365 let362 let359 let356 let353 let350 let347 let344))
(define-fun let376 () Int (* let216 let375))
(define-fun let377 () Bool (= (mod (- let376 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let378 () Int fresh_pf0_is_zero_inv)
(define-fun let379 () Int (* let378 let375))
(define-fun let380 () Bool (= (mod (- let379 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let381 () Bool (and let380 let377 let341 let339 let337 let335 let333 let331 let329 let327 let325 let323 let321 let319 let317 let315 let313 let311 let309 let307 let305 let303 let301 let299 let297 let295 let293 let291 let289 let287 let285 let283 let281))
(define-fun let382 () Bool (=> let381 let81))
(define-fun let383 () Bool (not let382))
(define-fun let378!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let374!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let371!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let368!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let365!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let362!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let359!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let356!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let353!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let350!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let347!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let344!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let375!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let374!p let371!p) let368!p) let365!p) let362!p) let359!p) let356!p) let353!p) let350!p) let347!p) let344!p))
(define-fun let379!p () (Poly Int) (PMul let378!p let375!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let217!p () (Poly Int) (PNeg let216!p))
(define-fun let218!p () (Poly Int) (PAdd let217!p let2!p))
(define-fun let376!p () (Poly Int) (PMul let216!p let375!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let340!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let338!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let336!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let334!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let332!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let330!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let328!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let326!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let324!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let322!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let320!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let318!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let316!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let314!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let312!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let264!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let310!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let261!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let308!p () (Poly Int) (PMul let261!p let261!p))
(define-fun let258!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let306!p () (Poly Int) (PMul let258!p let258!p))
(define-fun let255!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let304!p () (Poly Int) (PMul let255!p let255!p))
(define-fun let252!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let302!p () (Poly Int) (PMul let252!p let252!p))
(define-fun let249!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let300!p () (Poly Int) (PMul let249!p let249!p))
(define-fun let246!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let298!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let296!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let240!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let294!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let292!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let290!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let231!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let288!p () (Poly Int) (PMul let231!p let231!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let286!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let225!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let284!p () (Poly Int) (PMul let225!p let225!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf31_shift_bit29))
(define-fun let282!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let87!p () (Poly Int) (PConst 2))
(define-fun let279!p () (Poly Int) (PMul let11!p let87!p))
(define-fun let96!p () (Poly Int) (PConst 4))
(define-fun let278!p () (Poly Int) (PMul let16!p let96!p))
(define-fun let177!p () (Poly Int) (PConst 8))
(define-fun let277!p () (Poly Int) (PMul let21!p let177!p))
(define-fun let105!p () (Poly Int) (PConst 16))
(define-fun let276!p () (Poly Int) (PMul let26!p let105!p))
(define-fun let168!p () (Poly Int) (PConst 32))
(define-fun let275!p () (Poly Int) (PMul let31!p let168!p))
(define-fun let163!p () (Poly Int) (PConst 64))
(define-fun let274!p () (Poly Int) (PMul let36!p let163!p))
(define-fun let158!p () (Poly Int) (PConst 128))
(define-fun let273!p () (Poly Int) (PMul let41!p let158!p))
(define-fun let114!p () (Poly Int) (PConst 256))
(define-fun let272!p () (Poly Int) (PMul let46!p let114!p))
(define-fun let149!p () (Poly Int) (PConst 512))
(define-fun let271!p () (Poly Int) (PMul let51!p let149!p))
(define-fun let144!p () (Poly Int) (PConst 1024))
(define-fun let270!p () (Poly Int) (PMul let56!p let144!p))
(define-fun let139!p () (Poly Int) (PConst 2048))
(define-fun let269!p () (Poly Int) (PMul let61!p let139!p))
(define-fun let134!p () (Poly Int) (PConst 4096))
(define-fun let268!p () (Poly Int) (PMul let66!p let134!p))
(define-fun let129!p () (Poly Int) (PConst 8192))
(define-fun let267!p () (Poly Int) (PMul let71!p let129!p))
(define-fun let124!p () (Poly Int) (PConst 16384))
(define-fun let266!p () (Poly Int) (PMul let76!p let124!p))
(define-fun let263!p () (Poly Int) (PConst 32768))
(define-fun let265!p () (Poly Int) (PMul let264!p let263!p))
(define-fun let260!p () (Poly Int) (PConst 65536))
(define-fun let262!p () (Poly Int) (PMul let261!p let260!p))
(define-fun let257!p () (Poly Int) (PConst 131072))
(define-fun let259!p () (Poly Int) (PMul let258!p let257!p))
(define-fun let254!p () (Poly Int) (PConst 262144))
(define-fun let256!p () (Poly Int) (PMul let255!p let254!p))
(define-fun let251!p () (Poly Int) (PConst 524288))
(define-fun let253!p () (Poly Int) (PMul let252!p let251!p))
(define-fun let248!p () (Poly Int) (PConst 1048576))
(define-fun let250!p () (Poly Int) (PMul let249!p let248!p))
(define-fun let245!p () (Poly Int) (PConst 2097152))
(define-fun let247!p () (Poly Int) (PMul let246!p let245!p))
(define-fun let242!p () (Poly Int) (PConst 4194304))
(define-fun let244!p () (Poly Int) (PMul let243!p let242!p))
(define-fun let239!p () (Poly Int) (PConst 8388608))
(define-fun let241!p () (Poly Int) (PMul let240!p let239!p))
(define-fun let236!p () (Poly Int) (PConst 16777216))
(define-fun let238!p () (Poly Int) (PMul let237!p let236!p))
(define-fun let233!p () (Poly Int) (PConst 33554432))
(define-fun let235!p () (Poly Int) (PMul let234!p let233!p))
(define-fun let230!p () (Poly Int) (PConst 67108864))
(define-fun let232!p () (Poly Int) (PMul let231!p let230!p))
(define-fun let227!p () (Poly Int) (PConst 134217728))
(define-fun let229!p () (Poly Int) (PMul let228!p let227!p))
(define-fun let224!p () (Poly Int) (PConst 268435456))
(define-fun let226!p () (Poly Int) (PMul let225!p let224!p))
(define-fun let221!p () (Poly Int) (PConst 536870912))
(define-fun let223!p () (Poly Int) (PMul let222!p let221!p))
(define-fun let280!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let279!p) let278!p) let277!p) let276!p) let275!p) let274!p) let273!p) let272!p) let271!p) let270!p) let269!p) let268!p) let267!p) let266!p) let265!p) let262!p) let259!p) let256!p) let253!p) let250!p) let247!p) let244!p) let241!p) let238!p) let235!p) let232!p) let229!p) let226!p) let223!p))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let213!p () (Poly Int) (PConst 32767))
(define-fun let214!p () (Poly Int) (PMul let85!p let213!p))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let188!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let189!p () (Poly Int) (PMul let188!p let87!p))
(define-fun let184!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let185!p () (Poly Int) (PMul let184!p let96!p))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let181!p () (Poly Int) (PMul let180!p let177!p))
(define-fun let175!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let176!p () (Poly Int) (PMul let175!p let105!p))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let172!p () (Poly Int) (PMul let171!p let168!p))
(define-fun let166!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let167!p () (Poly Int) (PMul let166!p let163!p))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let162!p () (Poly Int) (PMul let161!p let158!p))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_24) let2!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let157!p () (Poly Int) (PMul let156!p let114!p))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_25) let2!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let153!p () (Poly Int) (PMul let152!p let149!p))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_26) let2!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let148!p () (Poly Int) (PMul let147!p let144!p))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_27) let2!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let143!p () (Poly Int) (PMul let142!p let139!p))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_28) let2!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let138!p () (Poly Int) (PMul let137!p let134!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_29) let2!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let133!p () (Poly Int) (PMul let132!p let129!p))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_30) let2!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let128!p () (Poly Int) (PMul let127!p let124!p))
(define-fun let190!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let85!p let189!p) let185!p) let181!p) let176!p) let172!p) let167!p) let162!p) let157!p) let153!p) let148!p) let143!p) let138!p) let133!p) let128!p))
(define-fun let192!p () (Poly Int) (PMul let190!p let87!p))
(define-fun let191!p () (Poly Int) (PNeg let190!p))
(define-fun let193!p () (Poly Int) (PAdd let192!p let191!p))
(define-fun let194!p () (Poly Int) (PMul let92!p let193!p))
(define-fun let195!p () (Poly Int) (PAdd let194!p let190!p))
(define-fun let197!p () (Poly Int) (PMul let195!p let96!p))
(define-fun let196!p () (Poly Int) (PNeg let195!p))
(define-fun let198!p () (Poly Int) (PAdd let197!p let196!p))
(define-fun let199!p () (Poly Int) (PMul let101!p let198!p))
(define-fun let200!p () (Poly Int) (PAdd let199!p let195!p))
(define-fun let202!p () (Poly Int) (PMul let200!p let105!p))
(define-fun let201!p () (Poly Int) (PNeg let200!p))
(define-fun let203!p () (Poly Int) (PAdd let202!p let201!p))
(define-fun let204!p () (Poly Int) (PMul let110!p let203!p))
(define-fun let205!p () (Poly Int) (PAdd let204!p let200!p))
(define-fun let207!p () (Poly Int) (PMul let205!p let114!p))
(define-fun let206!p () (Poly Int) (PNeg let205!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let206!p))
(define-fun let209!p () (Poly Int) (PMul let119!p let208!p))
(define-fun let210!p () (Poly Int) (PAdd let209!p let205!p))
(define-fun let88!p () (Poly Int) (PMul let85!p let87!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let89!p () (Poly Int) (PAdd let88!p let86!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let89!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let85!p))
(define-fun let97!p () (Poly Int) (PMul let94!p let96!p))
(define-fun let95!p () (Poly Int) (PNeg let94!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let95!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let94!p))
(define-fun let106!p () (Poly Int) (PMul let103!p let105!p))
(define-fun let104!p () (Poly Int) (PNeg let103!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let104!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let107!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let103!p))
(define-fun let115!p () (Poly Int) (PMul let112!p let114!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let116!p () (Poly Int) (PAdd let115!p let113!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let116!p))
(define-fun let121!p () (Poly Int) (PAdd let120!p let112!p))
(define-fun let82!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let122!p () (Poly Int) (PAdd let121!p let82!p))
(define-fun let123!p () (Poly Int) (PMul let85!p let122!p))
(define-fun let211!p () (Poly Int) (PAdd let210!p let123!p))
(define-fun let212!p () (Poly Int) (PNeg let211!p))
(define-fun let215!p () (Poly Int) (PAdd let214!p let212!p))
(define-fun let219!p () (Poly Int) (PMul let218!p let215!p))
(define-fun let220!p () (Poly Int) (PAdd let219!p let211!p))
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
(assert (>= fresh_pf1_is_zero 0)) ; native 30
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf31_shift_bit29 0)) ; native 32
(assert (< fresh_pf31_shift_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf30_shift_bit28 0)) ; native 34
(assert (< fresh_pf30_shift_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf29_shift_bit27 0)) ; native 36
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf28_shift_bit26 0)) ; native 38
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf27_shift_bit25 0)) ; native 40
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf26_shift_bit24 0)) ; native 42
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf25_shift_bit23 0)) ; native 44
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf24_shift_bit22 0)) ; native 46
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf23_shift_bit21 0)) ; native 48
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf22_shift_bit20 0)) ; native 50
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf21_shift_bit19 0)) ; native 52
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf20_shift_bit18 0)) ; native 54
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf19_shift_bit17 0)) ; native 56
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf18_shift_bit16 0)) ; native 58
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf17_shift_bit15 0)) ; native 60
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 62
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let380) ; native 64
(assert let377) ; native 65
(assert let341) ; native 66
(assert let339) ; native 67
(assert let337) ; native 68
(assert let335) ; native 69
(assert let333) ; native 70
(assert let331) ; native 71
(assert let329) ; native 72
(assert let327) ; native 73
(assert let325) ; native 74
(assert let323) ; native 75
(assert let321) ; native 76
(assert let319) ; native 77
(assert let317) ; native 78
(assert let315) ; native 79
(assert let313) ; native 80
(assert let311) ; native 81
(assert let309) ; native 82
(assert let307) ; native 83
(assert let305) ; native 84
(assert let303) ; native 85
(assert let301) ; native 86
(assert let299) ; native 87
(assert let297) ; native 88
(assert let295) ; native 89
(assert let293) ; native 90
(assert let291) ; native 91
(assert let289) ; native 92
(assert let287) ; native 93
(assert let285) ; native 94
(assert let283) ; native 95
(assert let281) ; native 96
(assert (not let81)) ; native 97
; selector definitions
(assert (= sel_1 (ite let373 1 0))) ; def sel_1
(assert (= sel_2 (ite let370 1 0))) ; def sel_2
(assert (= sel_3 (ite let367 1 0))) ; def sel_3
(assert (= sel_4 (ite let364 1 0))) ; def sel_4
(assert (= sel_5 (ite let361 1 0))) ; def sel_5
(assert (= sel_6 (ite let358 1 0))) ; def sel_6
(assert (= sel_7 (ite let355 1 0))) ; def sel_7
(assert (= sel_8 (ite let352 1 0))) ; def sel_8
(assert (= sel_9 (ite let349 1 0))) ; def sel_9
(assert (= sel_10 (ite let346 1 0))) ; def sel_10
(assert (= sel_11 (ite let343 1 0))) ; def sel_11
(assert (= sel_12 (ite let84 1 0))) ; def sel_12
(assert (= sel_13 (ite let118 1 0))) ; def sel_13
(assert (= sel_14 (ite let109 1 0))) ; def sel_14
(assert (= sel_15 (ite let100 1 0))) ; def sel_15
(assert (= sel_16 (ite let91 1 0))) ; def sel_16
(assert (= sel_17 (ite let187 1 0))) ; def sel_17
(assert (= sel_18 (ite let183 1 0))) ; def sel_18
(assert (= sel_19 (ite let179 1 0))) ; def sel_19
(assert (= sel_20 (ite let174 1 0))) ; def sel_20
(assert (= sel_21 (ite let170 1 0))) ; def sel_21
(assert (= sel_22 (ite let165 1 0))) ; def sel_22
(assert (= sel_23 (ite let160 1 0))) ; def sel_23
(assert (= sel_24 (ite let155 1 0))) ; def sel_24
(assert (= sel_25 (ite let151 1 0))) ; def sel_25
(assert (= sel_26 (ite let146 1 0))) ; def sel_26
(assert (= sel_27 (ite let141 1 0))) ; def sel_27
(assert (= sel_28 (ite let136 1 0))) ; def sel_28
(assert (= sel_29 (ite let131 1 0))) ; def sel_29
(assert (= sel_30 (ite let126 1 0))) ; def sel_30
; algebraic part
(assert (eqmodP1 let379!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let376!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let340!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let338!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let336!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let334!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let332!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let330!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let328!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let326!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let324!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let322!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let320!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let318!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let316!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let314!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let312!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let310!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let308!p let261!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let306!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let304!p let255!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let302!p let252!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let300!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let298!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let296!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let294!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let292!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let290!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let288!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let286!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let284!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let282!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let280!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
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
(check-sat)
(exit)
