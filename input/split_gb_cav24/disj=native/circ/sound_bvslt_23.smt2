; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_23.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 25/25/25/25 disj 0/0/0/0 neg 1/0/1/0 other 48/0/48/0; selectors 46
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
(declare-fun b () (_ BitVec 23))
(declare-fun a () (_ BitVec 23))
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
(declare-fun sel_33 () Int)
(declare-fun sel_34 () Int)
(declare-fun sel_35 () Int)
(declare-fun sel_36 () Int)
(declare-fun sel_37 () Int)
(declare-fun sel_38 () Int)
(declare-fun sel_39 () Int)
(declare-fun sel_40 () Int)
(declare-fun sel_41 () Int)
(declare-fun sel_42 () Int)
(declare-fun sel_43 () Int)
(declare-fun sel_44 () Int)
(declare-fun sel_45 () Int)
(declare-fun sel_46 () Int)
(define-fun let0 () (_ BitVec 23) b)
(define-fun let1 () (_ BitVec 23) a)
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf23_cmp_bit23)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 8388607)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938576990209)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 22 22) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 2097152)
(define-fun let19 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 1048576)
(define-fun let24 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 524288)
(define-fun let29 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 262144)
(define-fun let34 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 131072)
(define-fun let39 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 65536)
(define-fun let44 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 32768)
(define-fun let49 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 16384)
(define-fun let54 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 8192)
(define-fun let59 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int 4096)
(define-fun let64 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let4 let12))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Int 2048)
(define-fun let69 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let12))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Int 1024)
(define-fun let74 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let12))
(define-fun let77 () Int (* let76 let73))
(define-fun let78 () Int 512)
(define-fun let79 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let4 let12))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int 256)
(define-fun let84 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let85 () Bool (= let84 let13))
(define-fun let86 () Int (ite let85 let4 let12))
(define-fun let87 () Int (* let86 let83))
(define-fun let88 () Int 128)
(define-fun let89 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let12))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int 64)
(define-fun let94 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let4 let12))
(define-fun let97 () Int (* let96 let93))
(define-fun let98 () Int 32)
(define-fun let99 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let100 () Bool (= let99 let13))
(define-fun let101 () Int (ite let100 let4 let12))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Int 16)
(define-fun let104 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let4 let12))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int 8)
(define-fun let109 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let4 let12))
(define-fun let112 () Int (* let111 let108))
(define-fun let113 () Int 4)
(define-fun let114 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let4 let12))
(define-fun let117 () Int (* let116 let113))
(define-fun let118 () Int 2)
(define-fun let119 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let120 () Bool (= let119 let13))
(define-fun let121 () Int (ite let120 let4 let12))
(define-fun let122 () Int (* let121 let118))
(define-fun let123 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let124 () Bool (= let123 let13))
(define-fun let125 () Int (ite let124 let4 let12))
(define-fun let126 () Int (+ let125 let122 let117 let112 let107 let102 let97 let92 let87 let82 let77 let72 let67 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let127 () Int (- let126))
(define-fun let128 () (_ BitVec 1) ((_ extract 22 22) let0))
(define-fun let129 () Bool (= let128 let13))
(define-fun let130 () Int (ite let129 let4 let12))
(define-fun let131 () Int (* let130 let11))
(define-fun let132 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let133 () Bool (= let132 let13))
(define-fun let134 () Int (ite let133 let4 let12))
(define-fun let135 () Int (* let134 let18))
(define-fun let136 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let137 () Bool (= let136 let13))
(define-fun let138 () Int (ite let137 let4 let12))
(define-fun let139 () Int (* let138 let23))
(define-fun let140 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let141 () Bool (= let140 let13))
(define-fun let142 () Int (ite let141 let4 let12))
(define-fun let143 () Int (* let142 let28))
(define-fun let144 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let145 () Bool (= let144 let13))
(define-fun let146 () Int (ite let145 let4 let12))
(define-fun let147 () Int (* let146 let33))
(define-fun let148 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let149 () Bool (= let148 let13))
(define-fun let150 () Int (ite let149 let4 let12))
(define-fun let151 () Int (* let150 let38))
(define-fun let152 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let153 () Bool (= let152 let13))
(define-fun let154 () Int (ite let153 let4 let12))
(define-fun let155 () Int (* let154 let43))
(define-fun let156 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let157 () Bool (= let156 let13))
(define-fun let158 () Int (ite let157 let4 let12))
(define-fun let159 () Int (* let158 let48))
(define-fun let160 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let161 () Bool (= let160 let13))
(define-fun let162 () Int (ite let161 let4 let12))
(define-fun let163 () Int (* let162 let53))
(define-fun let164 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let165 () Bool (= let164 let13))
(define-fun let166 () Int (ite let165 let4 let12))
(define-fun let167 () Int (* let166 let58))
(define-fun let168 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let169 () Bool (= let168 let13))
(define-fun let170 () Int (ite let169 let4 let12))
(define-fun let171 () Int (* let170 let63))
(define-fun let172 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let173 () Bool (= let172 let13))
(define-fun let174 () Int (ite let173 let4 let12))
(define-fun let175 () Int (* let174 let68))
(define-fun let176 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let177 () Bool (= let176 let13))
(define-fun let178 () Int (ite let177 let4 let12))
(define-fun let179 () Int (* let178 let73))
(define-fun let180 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let181 () Bool (= let180 let13))
(define-fun let182 () Int (ite let181 let4 let12))
(define-fun let183 () Int (* let182 let78))
(define-fun let184 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let185 () Bool (= let184 let13))
(define-fun let186 () Int (ite let185 let4 let12))
(define-fun let187 () Int (* let186 let83))
(define-fun let188 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let189 () Bool (= let188 let13))
(define-fun let190 () Int (ite let189 let4 let12))
(define-fun let191 () Int (* let190 let88))
(define-fun let192 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let193 () Bool (= let192 let13))
(define-fun let194 () Int (ite let193 let4 let12))
(define-fun let195 () Int (* let194 let93))
(define-fun let196 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let197 () Bool (= let196 let13))
(define-fun let198 () Int (ite let197 let4 let12))
(define-fun let199 () Int (* let198 let98))
(define-fun let200 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let201 () Bool (= let200 let13))
(define-fun let202 () Int (ite let201 let4 let12))
(define-fun let203 () Int (* let202 let103))
(define-fun let204 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let205 () Bool (= let204 let13))
(define-fun let206 () Int (ite let205 let4 let12))
(define-fun let207 () Int (* let206 let108))
(define-fun let208 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let209 () Bool (= let208 let13))
(define-fun let210 () Int (ite let209 let4 let12))
(define-fun let211 () Int (* let210 let113))
(define-fun let212 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let213 () Bool (= let212 let13))
(define-fun let214 () Int (ite let213 let4 let12))
(define-fun let215 () Int (* let214 let118))
(define-fun let216 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let217 () Bool (= let216 let13))
(define-fun let218 () Int (ite let217 let4 let12))
(define-fun let219 () Int (+ let218 let215 let211 let207 let203 let199 let195 let191 let187 let183 let179 let175 let171 let167 let163 let159 let155 let151 let147 let143 let139 let135 let131))
(define-fun let220 () Int (+ let219 let127 let10))
(define-fun let221 () Int 8388608)
(define-fun let222 () Int (* let3 let221))
(define-fun let223 () Int 4194304)
(define-fun let224 () Int fresh_pf22_cmp_bit22)
(define-fun let225 () Int (* let224 let223))
(define-fun let226 () Int fresh_pf21_cmp_bit21)
(define-fun let227 () Int (* let226 let18))
(define-fun let228 () Int fresh_pf20_cmp_bit20)
(define-fun let229 () Int (* let228 let23))
(define-fun let230 () Int fresh_pf19_cmp_bit19)
(define-fun let231 () Int (* let230 let28))
(define-fun let232 () Int fresh_pf18_cmp_bit18)
(define-fun let233 () Int (* let232 let33))
(define-fun let234 () Int fresh_pf17_cmp_bit17)
(define-fun let235 () Int (* let234 let38))
(define-fun let236 () Int fresh_pf16_cmp_bit16)
(define-fun let237 () Int (* let236 let43))
(define-fun let238 () Int fresh_pf15_cmp_bit15)
(define-fun let239 () Int (* let238 let48))
(define-fun let240 () Int fresh_pf14_cmp_bit14)
(define-fun let241 () Int (* let240 let53))
(define-fun let242 () Int fresh_pf13_cmp_bit13)
(define-fun let243 () Int (* let242 let58))
(define-fun let244 () Int fresh_pf12_cmp_bit12)
(define-fun let245 () Int (* let244 let63))
(define-fun let246 () Int fresh_pf11_cmp_bit11)
(define-fun let247 () Int (* let246 let68))
(define-fun let248 () Int fresh_pf10_cmp_bit10)
(define-fun let249 () Int (* let248 let73))
(define-fun let250 () Int fresh_pf9_cmp_bit9)
(define-fun let251 () Int (* let250 let78))
(define-fun let252 () Int fresh_pf8_cmp_bit8)
(define-fun let253 () Int (* let252 let83))
(define-fun let254 () Int fresh_pf7_cmp_bit7)
(define-fun let255 () Int (* let254 let88))
(define-fun let256 () Int fresh_pf6_cmp_bit6)
(define-fun let257 () Int (* let256 let93))
(define-fun let258 () Int fresh_pf5_cmp_bit5)
(define-fun let259 () Int (* let258 let98))
(define-fun let260 () Int fresh_pf4_cmp_bit4)
(define-fun let261 () Int (* let260 let103))
(define-fun let262 () Int fresh_pf3_cmp_bit3)
(define-fun let263 () Int (* let262 let108))
(define-fun let264 () Int fresh_pf2_cmp_bit2)
(define-fun let265 () Int (* let264 let113))
(define-fun let266 () Int fresh_pf1_cmp_bit1)
(define-fun let267 () Int (* let266 let118))
(define-fun let268 () Int fresh_pf0_cmp_bit0)
(define-fun let269 () Int (+ let268 let267 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227 let225 let222))
(define-fun let270 () Bool (= (mod (- let269 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let224 let224))
(define-fun let272 () Bool (= (mod (- let271 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let226 let226))
(define-fun let274 () Bool (= (mod (- let273 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let228 let228))
(define-fun let276 () Bool (= (mod (- let275 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let230 let230))
(define-fun let278 () Bool (= (mod (- let277 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let232 let232))
(define-fun let280 () Bool (= (mod (- let279 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let234 let234))
(define-fun let282 () Bool (= (mod (- let281 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let236 let236))
(define-fun let284 () Bool (= (mod (- let283 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let238 let238))
(define-fun let286 () Bool (= (mod (- let285 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let240 let240))
(define-fun let288 () Bool (= (mod (- let287 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let242 let242))
(define-fun let290 () Bool (= (mod (- let289 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let244 let244))
(define-fun let292 () Bool (= (mod (- let291 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let246 let246))
(define-fun let294 () Bool (= (mod (- let293 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let248 let248))
(define-fun let296 () Bool (= (mod (- let295 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let250 let250))
(define-fun let298 () Bool (= (mod (- let297 let250) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let252 let252))
(define-fun let300 () Bool (= (mod (- let299 let252) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let254 let254))
(define-fun let302 () Bool (= (mod (- let301 let254) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let256 let256))
(define-fun let304 () Bool (= (mod (- let303 let256) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let258 let258))
(define-fun let306 () Bool (= (mod (- let305 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let260 let260))
(define-fun let308 () Bool (= (mod (- let307 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let262 let262))
(define-fun let310 () Bool (= (mod (- let309 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let264 let264))
(define-fun let312 () Bool (= (mod (- let311 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let266 let266))
(define-fun let314 () Bool (= (mod (- let313 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Int (* let268 let268))
(define-fun let316 () Bool (= (mod (- let315 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Bool (and let316 let314 let312 let310 let308 let306 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let8 let270))
(define-fun let318 () Bool (=> let317 let9))
(define-fun let319 () Bool (not let318))
(define-fun let268!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let315!p () (Poly Int) (PMul let268!p let268!p))
(define-fun let266!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let313!p () (Poly Int) (PMul let266!p let266!p))
(define-fun let264!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let311!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let309!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let307!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let258!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let305!p () (Poly Int) (PMul let258!p let258!p))
(define-fun let256!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let303!p () (Poly Int) (PMul let256!p let256!p))
(define-fun let254!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let301!p () (Poly Int) (PMul let254!p let254!p))
(define-fun let252!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let299!p () (Poly Int) (PMul let252!p let252!p))
(define-fun let250!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let297!p () (Poly Int) (PMul let250!p let250!p))
(define-fun let248!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let295!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let246!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let293!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let291!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let289!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let240!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let287!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let285!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let283!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let281!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let279!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let277!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let275!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let273!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let271!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let118!p () (Poly Int) (PConst 2))
(define-fun let267!p () (Poly Int) (PMul let266!p let118!p))
(define-fun let113!p () (Poly Int) (PConst 4))
(define-fun let265!p () (Poly Int) (PMul let264!p let113!p))
(define-fun let108!p () (Poly Int) (PConst 8))
(define-fun let263!p () (Poly Int) (PMul let262!p let108!p))
(define-fun let103!p () (Poly Int) (PConst 16))
(define-fun let261!p () (Poly Int) (PMul let260!p let103!p))
(define-fun let98!p () (Poly Int) (PConst 32))
(define-fun let259!p () (Poly Int) (PMul let258!p let98!p))
(define-fun let93!p () (Poly Int) (PConst 64))
(define-fun let257!p () (Poly Int) (PMul let256!p let93!p))
(define-fun let88!p () (Poly Int) (PConst 128))
(define-fun let255!p () (Poly Int) (PMul let254!p let88!p))
(define-fun let83!p () (Poly Int) (PConst 256))
(define-fun let253!p () (Poly Int) (PMul let252!p let83!p))
(define-fun let78!p () (Poly Int) (PConst 512))
(define-fun let251!p () (Poly Int) (PMul let250!p let78!p))
(define-fun let73!p () (Poly Int) (PConst 1024))
(define-fun let249!p () (Poly Int) (PMul let248!p let73!p))
(define-fun let68!p () (Poly Int) (PConst 2048))
(define-fun let247!p () (Poly Int) (PMul let246!p let68!p))
(define-fun let63!p () (Poly Int) (PConst 4096))
(define-fun let245!p () (Poly Int) (PMul let244!p let63!p))
(define-fun let58!p () (Poly Int) (PConst 8192))
(define-fun let243!p () (Poly Int) (PMul let242!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 16384))
(define-fun let241!p () (Poly Int) (PMul let240!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 32768))
(define-fun let239!p () (Poly Int) (PMul let238!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 65536))
(define-fun let237!p () (Poly Int) (PMul let236!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 131072))
(define-fun let235!p () (Poly Int) (PMul let234!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 262144))
(define-fun let233!p () (Poly Int) (PMul let232!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 524288))
(define-fun let231!p () (Poly Int) (PMul let230!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 1048576))
(define-fun let229!p () (Poly Int) (PMul let228!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 2097152))
(define-fun let227!p () (Poly Int) (PMul let226!p let18!p))
(define-fun let223!p () (Poly Int) (PConst 4194304))
(define-fun let225!p () (Poly Int) (PMul let224!p let223!p))
(define-fun let221!p () (Poly Int) (PConst 8388608))
(define-fun let222!p () (Poly Int) (PMul let3!p let221!p))
(define-fun let269!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let268!p let267!p) let265!p) let263!p) let261!p) let259!p) let257!p) let255!p) let253!p) let251!p) let249!p) let247!p) let245!p) let243!p) let241!p) let239!p) let237!p) let235!p) let233!p) let231!p) let229!p) let227!p) let225!p) let222!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let218!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let214!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let215!p () (Poly Int) (PMul let214!p let118!p))
(define-fun let210!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let211!p () (Poly Int) (PMul let210!p let113!p))
(define-fun let206!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let207!p () (Poly Int) (PMul let206!p let108!p))
(define-fun let202!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let203!p () (Poly Int) (PMul let202!p let103!p))
(define-fun let198!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let199!p () (Poly Int) (PMul let198!p let98!p))
(define-fun let194!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let195!p () (Poly Int) (PMul let194!p let93!p))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let191!p () (Poly Int) (PMul let190!p let88!p))
(define-fun let186!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let187!p () (Poly Int) (PMul let186!p let83!p))
(define-fun let182!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let183!p () (Poly Int) (PMul let182!p let78!p))
(define-fun let178!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let179!p () (Poly Int) (PMul let178!p let73!p))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let175!p () (Poly Int) (PMul let174!p let68!p))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let171!p () (Poly Int) (PMul let170!p let63!p))
(define-fun let166!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let167!p () (Poly Int) (PMul let166!p let58!p))
(define-fun let162!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let163!p () (Poly Int) (PMul let162!p let53!p))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let159!p () (Poly Int) (PMul let158!p let48!p))
(define-fun let154!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let155!p () (Poly Int) (PMul let154!p let43!p))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let151!p () (Poly Int) (PMul let150!p let38!p))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let147!p () (Poly Int) (PMul let146!p let33!p))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let143!p () (Poly Int) (PMul let142!p let28!p))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let139!p () (Poly Int) (PMul let138!p let23!p))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let135!p () (Poly Int) (PMul let134!p let18!p))
(define-fun let130!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938576990209))
(define-fun let131!p () (Poly Int) (PMul let130!p let11!p))
(define-fun let219!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let218!p let215!p) let211!p) let207!p) let203!p) let199!p) let195!p) let191!p) let187!p) let183!p) let179!p) let175!p) let171!p) let167!p) let163!p) let159!p) let155!p) let151!p) let147!p) let143!p) let139!p) let135!p) let131!p))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let12!p)))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_25) let4!p) (PMul (PSub (PConst 1) (PConst sel_25)) let12!p)))
(define-fun let122!p () (Poly Int) (PMul let121!p let118!p))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_26) let4!p) (PMul (PSub (PConst 1) (PConst sel_26)) let12!p)))
(define-fun let117!p () (Poly Int) (PMul let116!p let113!p))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_27) let4!p) (PMul (PSub (PConst 1) (PConst sel_27)) let12!p)))
(define-fun let112!p () (Poly Int) (PMul let111!p let108!p))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_28) let4!p) (PMul (PSub (PConst 1) (PConst sel_28)) let12!p)))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_29) let4!p) (PMul (PSub (PConst 1) (PConst sel_29)) let12!p)))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_30) let4!p) (PMul (PSub (PConst 1) (PConst sel_30)) let12!p)))
(define-fun let97!p () (Poly Int) (PMul let96!p let93!p))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_31) let4!p) (PMul (PSub (PConst 1) (PConst sel_31)) let12!p)))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_32) let4!p) (PMul (PSub (PConst 1) (PConst sel_32)) let12!p)))
(define-fun let87!p () (Poly Int) (PMul let86!p let83!p))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_33) let4!p) (PMul (PSub (PConst 1) (PConst sel_33)) let12!p)))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_34) let4!p) (PMul (PSub (PConst 1) (PConst sel_34)) let12!p)))
(define-fun let77!p () (Poly Int) (PMul let76!p let73!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_35) let4!p) (PMul (PSub (PConst 1) (PConst sel_35)) let12!p)))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_36) let4!p) (PMul (PSub (PConst 1) (PConst sel_36)) let12!p)))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_37) let4!p) (PMul (PSub (PConst 1) (PConst sel_37)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_38) let4!p) (PMul (PSub (PConst 1) (PConst sel_38)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_39) let4!p) (PMul (PSub (PConst 1) (PConst sel_39)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_40) let4!p) (PMul (PSub (PConst 1) (PConst sel_40)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_41) let4!p) (PMul (PSub (PConst 1) (PConst sel_41)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_42) let4!p) (PMul (PSub (PConst 1) (PConst sel_42)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_43) let4!p) (PMul (PSub (PConst 1) (PConst sel_43)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_44) let4!p) (PMul (PSub (PConst 1) (PConst sel_44)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_45) let4!p) (PMul (PSub (PConst 1) (PConst sel_45)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_46) let4!p) (PMul (PSub (PConst 1) (PConst sel_46)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let126!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let125!p let122!p) let117!p) let112!p) let107!p) let102!p) let97!p) let92!p) let87!p) let82!p) let77!p) let72!p) let67!p) let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let127!p () (Poly Int) (PNeg let126!p))
(define-fun let10!p () (Poly Int) (PConst 8388607))
(define-fun let220!p () (Poly Int) (PAdd (PAdd let219!p let127!p) let10!p))
; native part
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 0
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 2
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 4
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 6
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 8
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 10
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 12
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 14
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 16
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 18
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 20
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 22
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 24
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 26
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 28
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 30
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 32
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 34
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 36
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 38
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 40
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 42
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 44
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 46
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let316) ; native 48
(assert let314) ; native 49
(assert let312) ; native 50
(assert let310) ; native 51
(assert let308) ; native 52
(assert let306) ; native 53
(assert let304) ; native 54
(assert let302) ; native 55
(assert let300) ; native 56
(assert let298) ; native 57
(assert let296) ; native 58
(assert let294) ; native 59
(assert let292) ; native 60
(assert let290) ; native 61
(assert let288) ; native 62
(assert let286) ; native 63
(assert let284) ; native 64
(assert let282) ; native 65
(assert let280) ; native 66
(assert let278) ; native 67
(assert let276) ; native 68
(assert let274) ; native 69
(assert let272) ; native 70
(assert let8) ; native 71
(assert let270) ; native 72
(assert (not let9)) ; native 73
; selector definitions
(assert (= sel_1 (ite let217 1 0))) ; def sel_1
(assert (= sel_2 (ite let213 1 0))) ; def sel_2
(assert (= sel_3 (ite let209 1 0))) ; def sel_3
(assert (= sel_4 (ite let205 1 0))) ; def sel_4
(assert (= sel_5 (ite let201 1 0))) ; def sel_5
(assert (= sel_6 (ite let197 1 0))) ; def sel_6
(assert (= sel_7 (ite let193 1 0))) ; def sel_7
(assert (= sel_8 (ite let189 1 0))) ; def sel_8
(assert (= sel_9 (ite let185 1 0))) ; def sel_9
(assert (= sel_10 (ite let181 1 0))) ; def sel_10
(assert (= sel_11 (ite let177 1 0))) ; def sel_11
(assert (= sel_12 (ite let173 1 0))) ; def sel_12
(assert (= sel_13 (ite let169 1 0))) ; def sel_13
(assert (= sel_14 (ite let165 1 0))) ; def sel_14
(assert (= sel_15 (ite let161 1 0))) ; def sel_15
(assert (= sel_16 (ite let157 1 0))) ; def sel_16
(assert (= sel_17 (ite let153 1 0))) ; def sel_17
(assert (= sel_18 (ite let149 1 0))) ; def sel_18
(assert (= sel_19 (ite let145 1 0))) ; def sel_19
(assert (= sel_20 (ite let141 1 0))) ; def sel_20
(assert (= sel_21 (ite let137 1 0))) ; def sel_21
(assert (= sel_22 (ite let133 1 0))) ; def sel_22
(assert (= sel_23 (ite let129 1 0))) ; def sel_23
(assert (= sel_24 (ite let124 1 0))) ; def sel_24
(assert (= sel_25 (ite let120 1 0))) ; def sel_25
(assert (= sel_26 (ite let115 1 0))) ; def sel_26
(assert (= sel_27 (ite let110 1 0))) ; def sel_27
(assert (= sel_28 (ite let105 1 0))) ; def sel_28
(assert (= sel_29 (ite let100 1 0))) ; def sel_29
(assert (= sel_30 (ite let95 1 0))) ; def sel_30
(assert (= sel_31 (ite let90 1 0))) ; def sel_31
(assert (= sel_32 (ite let85 1 0))) ; def sel_32
(assert (= sel_33 (ite let80 1 0))) ; def sel_33
(assert (= sel_34 (ite let75 1 0))) ; def sel_34
(assert (= sel_35 (ite let70 1 0))) ; def sel_35
(assert (= sel_36 (ite let65 1 0))) ; def sel_36
(assert (= sel_37 (ite let60 1 0))) ; def sel_37
(assert (= sel_38 (ite let55 1 0))) ; def sel_38
(assert (= sel_39 (ite let50 1 0))) ; def sel_39
(assert (= sel_40 (ite let45 1 0))) ; def sel_40
(assert (= sel_41 (ite let40 1 0))) ; def sel_41
(assert (= sel_42 (ite let35 1 0))) ; def sel_42
(assert (= sel_43 (ite let30 1 0))) ; def sel_43
(assert (= sel_44 (ite let25 1 0))) ; def sel_44
(assert (= sel_45 (ite let20 1 0))) ; def sel_45
(assert (= sel_46 (ite let15 1 0))) ; def sel_46
; algebraic part
(assert (eqmodP1 let315!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let313!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let311!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let309!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let307!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let305!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let303!p let256!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let301!p let254!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let299!p let252!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let297!p let250!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let295!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let293!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let291!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let289!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let287!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let285!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let283!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let281!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let279!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let277!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let275!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let273!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let271!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let269!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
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
(assert (eqP (PMul (PConst sel_33) (PSub (PConst sel_33) (PConst 1))) (PConst 0))) ; selfact sel_33
(assert (eqP (PMul (PConst sel_34) (PSub (PConst sel_34) (PConst 1))) (PConst 0))) ; selfact sel_34
(assert (eqP (PMul (PConst sel_35) (PSub (PConst sel_35) (PConst 1))) (PConst 0))) ; selfact sel_35
(assert (eqP (PMul (PConst sel_36) (PSub (PConst sel_36) (PConst 1))) (PConst 0))) ; selfact sel_36
(assert (eqP (PMul (PConst sel_37) (PSub (PConst sel_37) (PConst 1))) (PConst 0))) ; selfact sel_37
(assert (eqP (PMul (PConst sel_38) (PSub (PConst sel_38) (PConst 1))) (PConst 0))) ; selfact sel_38
(assert (eqP (PMul (PConst sel_39) (PSub (PConst sel_39) (PConst 1))) (PConst 0))) ; selfact sel_39
(assert (eqP (PMul (PConst sel_40) (PSub (PConst sel_40) (PConst 1))) (PConst 0))) ; selfact sel_40
(assert (eqP (PMul (PConst sel_41) (PSub (PConst sel_41) (PConst 1))) (PConst 0))) ; selfact sel_41
(assert (eqP (PMul (PConst sel_42) (PSub (PConst sel_42) (PConst 1))) (PConst 0))) ; selfact sel_42
(assert (eqP (PMul (PConst sel_43) (PSub (PConst sel_43) (PConst 1))) (PConst 0))) ; selfact sel_43
(assert (eqP (PMul (PConst sel_44) (PSub (PConst sel_44) (PConst 1))) (PConst 0))) ; selfact sel_44
(assert (eqP (PMul (PConst sel_45) (PSub (PConst sel_45) (PConst 1))) (PConst 0))) ; selfact sel_45
(assert (eqP (PMul (PConst sel_46) (PSub (PConst sel_46) (PConst 1))) (PConst 0))) ; selfact sel_46
(check-sat)
(exit)
