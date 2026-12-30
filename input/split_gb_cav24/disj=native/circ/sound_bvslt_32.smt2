; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_32.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 34/34/34/34 disj 0/0/0/0 neg 1/0/1/0 other 66/0/66/0; selectors 64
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
(declare-fun b () (_ BitVec 32))
(declare-fun a () (_ BitVec 32))
(declare-fun fresh_pf32_cmp_bit32 () Int)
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
(declare-fun sel_47 () Int)
(declare-fun sel_48 () Int)
(declare-fun sel_49 () Int)
(declare-fun sel_50 () Int)
(declare-fun sel_51 () Int)
(declare-fun sel_52 () Int)
(declare-fun sel_53 () Int)
(declare-fun sel_54 () Int)
(declare-fun sel_55 () Int)
(declare-fun sel_56 () Int)
(declare-fun sel_57 () Int)
(declare-fun sel_58 () Int)
(declare-fun sel_59 () Int)
(declare-fun sel_60 () Int)
(declare-fun sel_61 () Int)
(declare-fun sel_62 () Int)
(declare-fun sel_63 () Int)
(declare-fun sel_64 () Int)
(define-fun let0 () (_ BitVec 32) b)
(define-fun let1 () (_ BitVec 32) a)
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf32_cmp_bit32)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 4294967295)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699936433700865)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 31 31) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 1073741824)
(define-fun let19 () (_ BitVec 1) ((_ extract 30 30) let1))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 536870912)
(define-fun let24 () (_ BitVec 1) ((_ extract 29 29) let1))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 268435456)
(define-fun let29 () (_ BitVec 1) ((_ extract 28 28) let1))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 134217728)
(define-fun let34 () (_ BitVec 1) ((_ extract 27 27) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 67108864)
(define-fun let39 () (_ BitVec 1) ((_ extract 26 26) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 33554432)
(define-fun let44 () (_ BitVec 1) ((_ extract 25 25) let1))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 16777216)
(define-fun let49 () (_ BitVec 1) ((_ extract 24 24) let1))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 8388608)
(define-fun let54 () (_ BitVec 1) ((_ extract 23 23) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 4194304)
(define-fun let59 () (_ BitVec 1) ((_ extract 22 22) let1))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int 2097152)
(define-fun let64 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let4 let12))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Int 1048576)
(define-fun let69 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let12))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Int 524288)
(define-fun let74 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let12))
(define-fun let77 () Int (* let76 let73))
(define-fun let78 () Int 262144)
(define-fun let79 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let4 let12))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int 131072)
(define-fun let84 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let85 () Bool (= let84 let13))
(define-fun let86 () Int (ite let85 let4 let12))
(define-fun let87 () Int (* let86 let83))
(define-fun let88 () Int 65536)
(define-fun let89 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let12))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int 32768)
(define-fun let94 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let4 let12))
(define-fun let97 () Int (* let96 let93))
(define-fun let98 () Int 16384)
(define-fun let99 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let100 () Bool (= let99 let13))
(define-fun let101 () Int (ite let100 let4 let12))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Int 8192)
(define-fun let104 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let4 let12))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int 4096)
(define-fun let109 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let4 let12))
(define-fun let112 () Int (* let111 let108))
(define-fun let113 () Int 2048)
(define-fun let114 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let4 let12))
(define-fun let117 () Int (* let116 let113))
(define-fun let118 () Int 1024)
(define-fun let119 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let120 () Bool (= let119 let13))
(define-fun let121 () Int (ite let120 let4 let12))
(define-fun let122 () Int (* let121 let118))
(define-fun let123 () Int 512)
(define-fun let124 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let125 () Bool (= let124 let13))
(define-fun let126 () Int (ite let125 let4 let12))
(define-fun let127 () Int (* let126 let123))
(define-fun let128 () Int 256)
(define-fun let129 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let130 () Bool (= let129 let13))
(define-fun let131 () Int (ite let130 let4 let12))
(define-fun let132 () Int (* let131 let128))
(define-fun let133 () Int 128)
(define-fun let134 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let135 () Bool (= let134 let13))
(define-fun let136 () Int (ite let135 let4 let12))
(define-fun let137 () Int (* let136 let133))
(define-fun let138 () Int 64)
(define-fun let139 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let140 () Bool (= let139 let13))
(define-fun let141 () Int (ite let140 let4 let12))
(define-fun let142 () Int (* let141 let138))
(define-fun let143 () Int 32)
(define-fun let144 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let145 () Bool (= let144 let13))
(define-fun let146 () Int (ite let145 let4 let12))
(define-fun let147 () Int (* let146 let143))
(define-fun let148 () Int 16)
(define-fun let149 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let150 () Bool (= let149 let13))
(define-fun let151 () Int (ite let150 let4 let12))
(define-fun let152 () Int (* let151 let148))
(define-fun let153 () Int 8)
(define-fun let154 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let155 () Bool (= let154 let13))
(define-fun let156 () Int (ite let155 let4 let12))
(define-fun let157 () Int (* let156 let153))
(define-fun let158 () Int 4)
(define-fun let159 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let160 () Bool (= let159 let13))
(define-fun let161 () Int (ite let160 let4 let12))
(define-fun let162 () Int (* let161 let158))
(define-fun let163 () Int 2)
(define-fun let164 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let165 () Bool (= let164 let13))
(define-fun let166 () Int (ite let165 let4 let12))
(define-fun let167 () Int (* let166 let163))
(define-fun let168 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let169 () Bool (= let168 let13))
(define-fun let170 () Int (ite let169 let4 let12))
(define-fun let171 () Int (+ let170 let167 let162 let157 let152 let147 let142 let137 let132 let127 let122 let117 let112 let107 let102 let97 let92 let87 let82 let77 let72 let67 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let172 () Int (- let171))
(define-fun let173 () (_ BitVec 1) ((_ extract 31 31) let0))
(define-fun let174 () Bool (= let173 let13))
(define-fun let175 () Int (ite let174 let4 let12))
(define-fun let176 () Int (* let175 let11))
(define-fun let177 () (_ BitVec 1) ((_ extract 30 30) let0))
(define-fun let178 () Bool (= let177 let13))
(define-fun let179 () Int (ite let178 let4 let12))
(define-fun let180 () Int (* let179 let18))
(define-fun let181 () (_ BitVec 1) ((_ extract 29 29) let0))
(define-fun let182 () Bool (= let181 let13))
(define-fun let183 () Int (ite let182 let4 let12))
(define-fun let184 () Int (* let183 let23))
(define-fun let185 () (_ BitVec 1) ((_ extract 28 28) let0))
(define-fun let186 () Bool (= let185 let13))
(define-fun let187 () Int (ite let186 let4 let12))
(define-fun let188 () Int (* let187 let28))
(define-fun let189 () (_ BitVec 1) ((_ extract 27 27) let0))
(define-fun let190 () Bool (= let189 let13))
(define-fun let191 () Int (ite let190 let4 let12))
(define-fun let192 () Int (* let191 let33))
(define-fun let193 () (_ BitVec 1) ((_ extract 26 26) let0))
(define-fun let194 () Bool (= let193 let13))
(define-fun let195 () Int (ite let194 let4 let12))
(define-fun let196 () Int (* let195 let38))
(define-fun let197 () (_ BitVec 1) ((_ extract 25 25) let0))
(define-fun let198 () Bool (= let197 let13))
(define-fun let199 () Int (ite let198 let4 let12))
(define-fun let200 () Int (* let199 let43))
(define-fun let201 () (_ BitVec 1) ((_ extract 24 24) let0))
(define-fun let202 () Bool (= let201 let13))
(define-fun let203 () Int (ite let202 let4 let12))
(define-fun let204 () Int (* let203 let48))
(define-fun let205 () (_ BitVec 1) ((_ extract 23 23) let0))
(define-fun let206 () Bool (= let205 let13))
(define-fun let207 () Int (ite let206 let4 let12))
(define-fun let208 () Int (* let207 let53))
(define-fun let209 () (_ BitVec 1) ((_ extract 22 22) let0))
(define-fun let210 () Bool (= let209 let13))
(define-fun let211 () Int (ite let210 let4 let12))
(define-fun let212 () Int (* let211 let58))
(define-fun let213 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let214 () Bool (= let213 let13))
(define-fun let215 () Int (ite let214 let4 let12))
(define-fun let216 () Int (* let215 let63))
(define-fun let217 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let218 () Bool (= let217 let13))
(define-fun let219 () Int (ite let218 let4 let12))
(define-fun let220 () Int (* let219 let68))
(define-fun let221 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let222 () Bool (= let221 let13))
(define-fun let223 () Int (ite let222 let4 let12))
(define-fun let224 () Int (* let223 let73))
(define-fun let225 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let226 () Bool (= let225 let13))
(define-fun let227 () Int (ite let226 let4 let12))
(define-fun let228 () Int (* let227 let78))
(define-fun let229 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let230 () Bool (= let229 let13))
(define-fun let231 () Int (ite let230 let4 let12))
(define-fun let232 () Int (* let231 let83))
(define-fun let233 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let234 () Bool (= let233 let13))
(define-fun let235 () Int (ite let234 let4 let12))
(define-fun let236 () Int (* let235 let88))
(define-fun let237 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let238 () Bool (= let237 let13))
(define-fun let239 () Int (ite let238 let4 let12))
(define-fun let240 () Int (* let239 let93))
(define-fun let241 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let242 () Bool (= let241 let13))
(define-fun let243 () Int (ite let242 let4 let12))
(define-fun let244 () Int (* let243 let98))
(define-fun let245 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let246 () Bool (= let245 let13))
(define-fun let247 () Int (ite let246 let4 let12))
(define-fun let248 () Int (* let247 let103))
(define-fun let249 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let250 () Bool (= let249 let13))
(define-fun let251 () Int (ite let250 let4 let12))
(define-fun let252 () Int (* let251 let108))
(define-fun let253 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let254 () Bool (= let253 let13))
(define-fun let255 () Int (ite let254 let4 let12))
(define-fun let256 () Int (* let255 let113))
(define-fun let257 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let258 () Bool (= let257 let13))
(define-fun let259 () Int (ite let258 let4 let12))
(define-fun let260 () Int (* let259 let118))
(define-fun let261 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let262 () Bool (= let261 let13))
(define-fun let263 () Int (ite let262 let4 let12))
(define-fun let264 () Int (* let263 let123))
(define-fun let265 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let266 () Bool (= let265 let13))
(define-fun let267 () Int (ite let266 let4 let12))
(define-fun let268 () Int (* let267 let128))
(define-fun let269 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let270 () Bool (= let269 let13))
(define-fun let271 () Int (ite let270 let4 let12))
(define-fun let272 () Int (* let271 let133))
(define-fun let273 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let274 () Bool (= let273 let13))
(define-fun let275 () Int (ite let274 let4 let12))
(define-fun let276 () Int (* let275 let138))
(define-fun let277 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let278 () Bool (= let277 let13))
(define-fun let279 () Int (ite let278 let4 let12))
(define-fun let280 () Int (* let279 let143))
(define-fun let281 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let282 () Bool (= let281 let13))
(define-fun let283 () Int (ite let282 let4 let12))
(define-fun let284 () Int (* let283 let148))
(define-fun let285 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let286 () Bool (= let285 let13))
(define-fun let287 () Int (ite let286 let4 let12))
(define-fun let288 () Int (* let287 let153))
(define-fun let289 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let290 () Bool (= let289 let13))
(define-fun let291 () Int (ite let290 let4 let12))
(define-fun let292 () Int (* let291 let158))
(define-fun let293 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let294 () Bool (= let293 let13))
(define-fun let295 () Int (ite let294 let4 let12))
(define-fun let296 () Int (* let295 let163))
(define-fun let297 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let298 () Bool (= let297 let13))
(define-fun let299 () Int (ite let298 let4 let12))
(define-fun let300 () Int (+ let299 let296 let292 let288 let284 let280 let276 let272 let268 let264 let260 let256 let252 let248 let244 let240 let236 let232 let228 let224 let220 let216 let212 let208 let204 let200 let196 let192 let188 let184 let180 let176))
(define-fun let301 () Int (+ let300 let172 let10))
(define-fun let302 () Int 4294967296)
(define-fun let303 () Int (* let3 let302))
(define-fun let304 () Int 2147483648)
(define-fun let305 () Int fresh_pf31_cmp_bit31)
(define-fun let306 () Int (* let305 let304))
(define-fun let307 () Int fresh_pf30_cmp_bit30)
(define-fun let308 () Int (* let307 let18))
(define-fun let309 () Int fresh_pf29_cmp_bit29)
(define-fun let310 () Int (* let309 let23))
(define-fun let311 () Int fresh_pf28_cmp_bit28)
(define-fun let312 () Int (* let311 let28))
(define-fun let313 () Int fresh_pf27_cmp_bit27)
(define-fun let314 () Int (* let313 let33))
(define-fun let315 () Int fresh_pf26_cmp_bit26)
(define-fun let316 () Int (* let315 let38))
(define-fun let317 () Int fresh_pf25_cmp_bit25)
(define-fun let318 () Int (* let317 let43))
(define-fun let319 () Int fresh_pf24_cmp_bit24)
(define-fun let320 () Int (* let319 let48))
(define-fun let321 () Int fresh_pf23_cmp_bit23)
(define-fun let322 () Int (* let321 let53))
(define-fun let323 () Int fresh_pf22_cmp_bit22)
(define-fun let324 () Int (* let323 let58))
(define-fun let325 () Int fresh_pf21_cmp_bit21)
(define-fun let326 () Int (* let325 let63))
(define-fun let327 () Int fresh_pf20_cmp_bit20)
(define-fun let328 () Int (* let327 let68))
(define-fun let329 () Int fresh_pf19_cmp_bit19)
(define-fun let330 () Int (* let329 let73))
(define-fun let331 () Int fresh_pf18_cmp_bit18)
(define-fun let332 () Int (* let331 let78))
(define-fun let333 () Int fresh_pf17_cmp_bit17)
(define-fun let334 () Int (* let333 let83))
(define-fun let335 () Int fresh_pf16_cmp_bit16)
(define-fun let336 () Int (* let335 let88))
(define-fun let337 () Int fresh_pf15_cmp_bit15)
(define-fun let338 () Int (* let337 let93))
(define-fun let339 () Int fresh_pf14_cmp_bit14)
(define-fun let340 () Int (* let339 let98))
(define-fun let341 () Int fresh_pf13_cmp_bit13)
(define-fun let342 () Int (* let341 let103))
(define-fun let343 () Int fresh_pf12_cmp_bit12)
(define-fun let344 () Int (* let343 let108))
(define-fun let345 () Int fresh_pf11_cmp_bit11)
(define-fun let346 () Int (* let345 let113))
(define-fun let347 () Int fresh_pf10_cmp_bit10)
(define-fun let348 () Int (* let347 let118))
(define-fun let349 () Int fresh_pf9_cmp_bit9)
(define-fun let350 () Int (* let349 let123))
(define-fun let351 () Int fresh_pf8_cmp_bit8)
(define-fun let352 () Int (* let351 let128))
(define-fun let353 () Int fresh_pf7_cmp_bit7)
(define-fun let354 () Int (* let353 let133))
(define-fun let355 () Int fresh_pf6_cmp_bit6)
(define-fun let356 () Int (* let355 let138))
(define-fun let357 () Int fresh_pf5_cmp_bit5)
(define-fun let358 () Int (* let357 let143))
(define-fun let359 () Int fresh_pf4_cmp_bit4)
(define-fun let360 () Int (* let359 let148))
(define-fun let361 () Int fresh_pf3_cmp_bit3)
(define-fun let362 () Int (* let361 let153))
(define-fun let363 () Int fresh_pf2_cmp_bit2)
(define-fun let364 () Int (* let363 let158))
(define-fun let365 () Int fresh_pf1_cmp_bit1)
(define-fun let366 () Int (* let365 let163))
(define-fun let367 () Int fresh_pf0_cmp_bit0)
(define-fun let368 () Int (+ let367 let366 let364 let362 let360 let358 let356 let354 let352 let350 let348 let346 let344 let342 let340 let338 let336 let334 let332 let330 let328 let326 let324 let322 let320 let318 let316 let314 let312 let310 let308 let306 let303))
(define-fun let369 () Bool (= (mod (- let368 let301) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let370 () Int (* let305 let305))
(define-fun let371 () Bool (= (mod (- let370 let305) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let372 () Int (* let307 let307))
(define-fun let373 () Bool (= (mod (- let372 let307) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let374 () Int (* let309 let309))
(define-fun let375 () Bool (= (mod (- let374 let309) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let376 () Int (* let311 let311))
(define-fun let377 () Bool (= (mod (- let376 let311) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let378 () Int (* let313 let313))
(define-fun let379 () Bool (= (mod (- let378 let313) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let380 () Int (* let315 let315))
(define-fun let381 () Bool (= (mod (- let380 let315) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let382 () Int (* let317 let317))
(define-fun let383 () Bool (= (mod (- let382 let317) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let384 () Int (* let319 let319))
(define-fun let385 () Bool (= (mod (- let384 let319) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let386 () Int (* let321 let321))
(define-fun let387 () Bool (= (mod (- let386 let321) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let388 () Int (* let323 let323))
(define-fun let389 () Bool (= (mod (- let388 let323) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let390 () Int (* let325 let325))
(define-fun let391 () Bool (= (mod (- let390 let325) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let392 () Int (* let327 let327))
(define-fun let393 () Bool (= (mod (- let392 let327) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let394 () Int (* let329 let329))
(define-fun let395 () Bool (= (mod (- let394 let329) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let396 () Int (* let331 let331))
(define-fun let397 () Bool (= (mod (- let396 let331) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let398 () Int (* let333 let333))
(define-fun let399 () Bool (= (mod (- let398 let333) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let400 () Int (* let335 let335))
(define-fun let401 () Bool (= (mod (- let400 let335) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let402 () Int (* let337 let337))
(define-fun let403 () Bool (= (mod (- let402 let337) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let404 () Int (* let339 let339))
(define-fun let405 () Bool (= (mod (- let404 let339) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let406 () Int (* let341 let341))
(define-fun let407 () Bool (= (mod (- let406 let341) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let408 () Int (* let343 let343))
(define-fun let409 () Bool (= (mod (- let408 let343) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let410 () Int (* let345 let345))
(define-fun let411 () Bool (= (mod (- let410 let345) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let412 () Int (* let347 let347))
(define-fun let413 () Bool (= (mod (- let412 let347) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let414 () Int (* let349 let349))
(define-fun let415 () Bool (= (mod (- let414 let349) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let416 () Int (* let351 let351))
(define-fun let417 () Bool (= (mod (- let416 let351) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let418 () Int (* let353 let353))
(define-fun let419 () Bool (= (mod (- let418 let353) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let420 () Int (* let355 let355))
(define-fun let421 () Bool (= (mod (- let420 let355) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let422 () Int (* let357 let357))
(define-fun let423 () Bool (= (mod (- let422 let357) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let424 () Int (* let359 let359))
(define-fun let425 () Bool (= (mod (- let424 let359) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let426 () Int (* let361 let361))
(define-fun let427 () Bool (= (mod (- let426 let361) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let428 () Int (* let363 let363))
(define-fun let429 () Bool (= (mod (- let428 let363) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let430 () Int (* let365 let365))
(define-fun let431 () Bool (= (mod (- let430 let365) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let432 () Int (* let367 let367))
(define-fun let433 () Bool (= (mod (- let432 let367) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let434 () Bool (and let433 let431 let429 let427 let425 let423 let421 let419 let417 let415 let413 let411 let409 let407 let405 let403 let401 let399 let397 let395 let393 let391 let389 let387 let385 let383 let381 let379 let377 let375 let373 let371 let8 let369))
(define-fun let435 () Bool (=> let434 let9))
(define-fun let436 () Bool (not let435))
(define-fun let367!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let432!p () (Poly Int) (PMul let367!p let367!p))
(define-fun let365!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let430!p () (Poly Int) (PMul let365!p let365!p))
(define-fun let363!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let428!p () (Poly Int) (PMul let363!p let363!p))
(define-fun let361!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let426!p () (Poly Int) (PMul let361!p let361!p))
(define-fun let359!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let424!p () (Poly Int) (PMul let359!p let359!p))
(define-fun let357!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let422!p () (Poly Int) (PMul let357!p let357!p))
(define-fun let355!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let420!p () (Poly Int) (PMul let355!p let355!p))
(define-fun let353!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let418!p () (Poly Int) (PMul let353!p let353!p))
(define-fun let351!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let416!p () (Poly Int) (PMul let351!p let351!p))
(define-fun let349!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let414!p () (Poly Int) (PMul let349!p let349!p))
(define-fun let347!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let412!p () (Poly Int) (PMul let347!p let347!p))
(define-fun let345!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let410!p () (Poly Int) (PMul let345!p let345!p))
(define-fun let343!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let408!p () (Poly Int) (PMul let343!p let343!p))
(define-fun let341!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let406!p () (Poly Int) (PMul let341!p let341!p))
(define-fun let339!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let404!p () (Poly Int) (PMul let339!p let339!p))
(define-fun let337!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let402!p () (Poly Int) (PMul let337!p let337!p))
(define-fun let335!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let400!p () (Poly Int) (PMul let335!p let335!p))
(define-fun let333!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let398!p () (Poly Int) (PMul let333!p let333!p))
(define-fun let331!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let396!p () (Poly Int) (PMul let331!p let331!p))
(define-fun let329!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let394!p () (Poly Int) (PMul let329!p let329!p))
(define-fun let327!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let392!p () (Poly Int) (PMul let327!p let327!p))
(define-fun let325!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let390!p () (Poly Int) (PMul let325!p let325!p))
(define-fun let323!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let388!p () (Poly Int) (PMul let323!p let323!p))
(define-fun let321!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let386!p () (Poly Int) (PMul let321!p let321!p))
(define-fun let319!p () (Poly Int) (PConst fresh_pf24_cmp_bit24))
(define-fun let384!p () (Poly Int) (PMul let319!p let319!p))
(define-fun let317!p () (Poly Int) (PConst fresh_pf25_cmp_bit25))
(define-fun let382!p () (Poly Int) (PMul let317!p let317!p))
(define-fun let315!p () (Poly Int) (PConst fresh_pf26_cmp_bit26))
(define-fun let380!p () (Poly Int) (PMul let315!p let315!p))
(define-fun let313!p () (Poly Int) (PConst fresh_pf27_cmp_bit27))
(define-fun let378!p () (Poly Int) (PMul let313!p let313!p))
(define-fun let311!p () (Poly Int) (PConst fresh_pf28_cmp_bit28))
(define-fun let376!p () (Poly Int) (PMul let311!p let311!p))
(define-fun let309!p () (Poly Int) (PConst fresh_pf29_cmp_bit29))
(define-fun let374!p () (Poly Int) (PMul let309!p let309!p))
(define-fun let307!p () (Poly Int) (PConst fresh_pf30_cmp_bit30))
(define-fun let372!p () (Poly Int) (PMul let307!p let307!p))
(define-fun let305!p () (Poly Int) (PConst fresh_pf31_cmp_bit31))
(define-fun let370!p () (Poly Int) (PMul let305!p let305!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf32_cmp_bit32))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let163!p () (Poly Int) (PConst 2))
(define-fun let366!p () (Poly Int) (PMul let365!p let163!p))
(define-fun let158!p () (Poly Int) (PConst 4))
(define-fun let364!p () (Poly Int) (PMul let363!p let158!p))
(define-fun let153!p () (Poly Int) (PConst 8))
(define-fun let362!p () (Poly Int) (PMul let361!p let153!p))
(define-fun let148!p () (Poly Int) (PConst 16))
(define-fun let360!p () (Poly Int) (PMul let359!p let148!p))
(define-fun let143!p () (Poly Int) (PConst 32))
(define-fun let358!p () (Poly Int) (PMul let357!p let143!p))
(define-fun let138!p () (Poly Int) (PConst 64))
(define-fun let356!p () (Poly Int) (PMul let355!p let138!p))
(define-fun let133!p () (Poly Int) (PConst 128))
(define-fun let354!p () (Poly Int) (PMul let353!p let133!p))
(define-fun let128!p () (Poly Int) (PConst 256))
(define-fun let352!p () (Poly Int) (PMul let351!p let128!p))
(define-fun let123!p () (Poly Int) (PConst 512))
(define-fun let350!p () (Poly Int) (PMul let349!p let123!p))
(define-fun let118!p () (Poly Int) (PConst 1024))
(define-fun let348!p () (Poly Int) (PMul let347!p let118!p))
(define-fun let113!p () (Poly Int) (PConst 2048))
(define-fun let346!p () (Poly Int) (PMul let345!p let113!p))
(define-fun let108!p () (Poly Int) (PConst 4096))
(define-fun let344!p () (Poly Int) (PMul let343!p let108!p))
(define-fun let103!p () (Poly Int) (PConst 8192))
(define-fun let342!p () (Poly Int) (PMul let341!p let103!p))
(define-fun let98!p () (Poly Int) (PConst 16384))
(define-fun let340!p () (Poly Int) (PMul let339!p let98!p))
(define-fun let93!p () (Poly Int) (PConst 32768))
(define-fun let338!p () (Poly Int) (PMul let337!p let93!p))
(define-fun let88!p () (Poly Int) (PConst 65536))
(define-fun let336!p () (Poly Int) (PMul let335!p let88!p))
(define-fun let83!p () (Poly Int) (PConst 131072))
(define-fun let334!p () (Poly Int) (PMul let333!p let83!p))
(define-fun let78!p () (Poly Int) (PConst 262144))
(define-fun let332!p () (Poly Int) (PMul let331!p let78!p))
(define-fun let73!p () (Poly Int) (PConst 524288))
(define-fun let330!p () (Poly Int) (PMul let329!p let73!p))
(define-fun let68!p () (Poly Int) (PConst 1048576))
(define-fun let328!p () (Poly Int) (PMul let327!p let68!p))
(define-fun let63!p () (Poly Int) (PConst 2097152))
(define-fun let326!p () (Poly Int) (PMul let325!p let63!p))
(define-fun let58!p () (Poly Int) (PConst 4194304))
(define-fun let324!p () (Poly Int) (PMul let323!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 8388608))
(define-fun let322!p () (Poly Int) (PMul let321!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 16777216))
(define-fun let320!p () (Poly Int) (PMul let319!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 33554432))
(define-fun let318!p () (Poly Int) (PMul let317!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 67108864))
(define-fun let316!p () (Poly Int) (PMul let315!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 134217728))
(define-fun let314!p () (Poly Int) (PMul let313!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 268435456))
(define-fun let312!p () (Poly Int) (PMul let311!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 536870912))
(define-fun let310!p () (Poly Int) (PMul let309!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 1073741824))
(define-fun let308!p () (Poly Int) (PMul let307!p let18!p))
(define-fun let304!p () (Poly Int) (PConst 2147483648))
(define-fun let306!p () (Poly Int) (PMul let305!p let304!p))
(define-fun let302!p () (Poly Int) (PConst 4294967296))
(define-fun let303!p () (Poly Int) (PMul let3!p let302!p))
(define-fun let368!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let367!p let366!p) let364!p) let362!p) let360!p) let358!p) let356!p) let354!p) let352!p) let350!p) let348!p) let346!p) let344!p) let342!p) let340!p) let338!p) let336!p) let334!p) let332!p) let330!p) let328!p) let326!p) let324!p) let322!p) let320!p) let318!p) let316!p) let314!p) let312!p) let310!p) let308!p) let306!p) let303!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let299!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let295!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let296!p () (Poly Int) (PMul let295!p let163!p))
(define-fun let291!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let292!p () (Poly Int) (PMul let291!p let158!p))
(define-fun let287!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let288!p () (Poly Int) (PMul let287!p let153!p))
(define-fun let283!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let284!p () (Poly Int) (PMul let283!p let148!p))
(define-fun let279!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let280!p () (Poly Int) (PMul let279!p let143!p))
(define-fun let275!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let276!p () (Poly Int) (PMul let275!p let138!p))
(define-fun let271!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let272!p () (Poly Int) (PMul let271!p let133!p))
(define-fun let267!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let268!p () (Poly Int) (PMul let267!p let128!p))
(define-fun let263!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let264!p () (Poly Int) (PMul let263!p let123!p))
(define-fun let259!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let260!p () (Poly Int) (PMul let259!p let118!p))
(define-fun let255!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let256!p () (Poly Int) (PMul let255!p let113!p))
(define-fun let251!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let252!p () (Poly Int) (PMul let251!p let108!p))
(define-fun let247!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let248!p () (Poly Int) (PMul let247!p let103!p))
(define-fun let243!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let244!p () (Poly Int) (PMul let243!p let98!p))
(define-fun let239!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let240!p () (Poly Int) (PMul let239!p let93!p))
(define-fun let235!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let236!p () (Poly Int) (PMul let235!p let88!p))
(define-fun let231!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let232!p () (Poly Int) (PMul let231!p let83!p))
(define-fun let227!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let228!p () (Poly Int) (PMul let227!p let78!p))
(define-fun let223!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let224!p () (Poly Int) (PMul let223!p let73!p))
(define-fun let219!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let220!p () (Poly Int) (PMul let219!p let68!p))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let216!p () (Poly Int) (PMul let215!p let63!p))
(define-fun let211!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let12!p)))
(define-fun let212!p () (Poly Int) (PMul let211!p let58!p))
(define-fun let207!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let12!p)))
(define-fun let208!p () (Poly Int) (PMul let207!p let53!p))
(define-fun let203!p () (Poly Int) (PAdd (PMul (PConst sel_25) let4!p) (PMul (PSub (PConst 1) (PConst sel_25)) let12!p)))
(define-fun let204!p () (Poly Int) (PMul let203!p let48!p))
(define-fun let199!p () (Poly Int) (PAdd (PMul (PConst sel_26) let4!p) (PMul (PSub (PConst 1) (PConst sel_26)) let12!p)))
(define-fun let200!p () (Poly Int) (PMul let199!p let43!p))
(define-fun let195!p () (Poly Int) (PAdd (PMul (PConst sel_27) let4!p) (PMul (PSub (PConst 1) (PConst sel_27)) let12!p)))
(define-fun let196!p () (Poly Int) (PMul let195!p let38!p))
(define-fun let191!p () (Poly Int) (PAdd (PMul (PConst sel_28) let4!p) (PMul (PSub (PConst 1) (PConst sel_28)) let12!p)))
(define-fun let192!p () (Poly Int) (PMul let191!p let33!p))
(define-fun let187!p () (Poly Int) (PAdd (PMul (PConst sel_29) let4!p) (PMul (PSub (PConst 1) (PConst sel_29)) let12!p)))
(define-fun let188!p () (Poly Int) (PMul let187!p let28!p))
(define-fun let183!p () (Poly Int) (PAdd (PMul (PConst sel_30) let4!p) (PMul (PSub (PConst 1) (PConst sel_30)) let12!p)))
(define-fun let184!p () (Poly Int) (PMul let183!p let23!p))
(define-fun let179!p () (Poly Int) (PAdd (PMul (PConst sel_31) let4!p) (PMul (PSub (PConst 1) (PConst sel_31)) let12!p)))
(define-fun let180!p () (Poly Int) (PMul let179!p let18!p))
(define-fun let175!p () (Poly Int) (PAdd (PMul (PConst sel_32) let4!p) (PMul (PSub (PConst 1) (PConst sel_32)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699936433700865))
(define-fun let176!p () (Poly Int) (PMul let175!p let11!p))
(define-fun let300!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let299!p let296!p) let292!p) let288!p) let284!p) let280!p) let276!p) let272!p) let268!p) let264!p) let260!p) let256!p) let252!p) let248!p) let244!p) let240!p) let236!p) let232!p) let228!p) let224!p) let220!p) let216!p) let212!p) let208!p) let204!p) let200!p) let196!p) let192!p) let188!p) let184!p) let180!p) let176!p))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_33) let4!p) (PMul (PSub (PConst 1) (PConst sel_33)) let12!p)))
(define-fun let166!p () (Poly Int) (PAdd (PMul (PConst sel_34) let4!p) (PMul (PSub (PConst 1) (PConst sel_34)) let12!p)))
(define-fun let167!p () (Poly Int) (PMul let166!p let163!p))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_35) let4!p) (PMul (PSub (PConst 1) (PConst sel_35)) let12!p)))
(define-fun let162!p () (Poly Int) (PMul let161!p let158!p))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_36) let4!p) (PMul (PSub (PConst 1) (PConst sel_36)) let12!p)))
(define-fun let157!p () (Poly Int) (PMul let156!p let153!p))
(define-fun let151!p () (Poly Int) (PAdd (PMul (PConst sel_37) let4!p) (PMul (PSub (PConst 1) (PConst sel_37)) let12!p)))
(define-fun let152!p () (Poly Int) (PMul let151!p let148!p))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_38) let4!p) (PMul (PSub (PConst 1) (PConst sel_38)) let12!p)))
(define-fun let147!p () (Poly Int) (PMul let146!p let143!p))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_39) let4!p) (PMul (PSub (PConst 1) (PConst sel_39)) let12!p)))
(define-fun let142!p () (Poly Int) (PMul let141!p let138!p))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_40) let4!p) (PMul (PSub (PConst 1) (PConst sel_40)) let12!p)))
(define-fun let137!p () (Poly Int) (PMul let136!p let133!p))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_41) let4!p) (PMul (PSub (PConst 1) (PConst sel_41)) let12!p)))
(define-fun let132!p () (Poly Int) (PMul let131!p let128!p))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_42) let4!p) (PMul (PSub (PConst 1) (PConst sel_42)) let12!p)))
(define-fun let127!p () (Poly Int) (PMul let126!p let123!p))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_43) let4!p) (PMul (PSub (PConst 1) (PConst sel_43)) let12!p)))
(define-fun let122!p () (Poly Int) (PMul let121!p let118!p))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_44) let4!p) (PMul (PSub (PConst 1) (PConst sel_44)) let12!p)))
(define-fun let117!p () (Poly Int) (PMul let116!p let113!p))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_45) let4!p) (PMul (PSub (PConst 1) (PConst sel_45)) let12!p)))
(define-fun let112!p () (Poly Int) (PMul let111!p let108!p))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_46) let4!p) (PMul (PSub (PConst 1) (PConst sel_46)) let12!p)))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_47) let4!p) (PMul (PSub (PConst 1) (PConst sel_47)) let12!p)))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_48) let4!p) (PMul (PSub (PConst 1) (PConst sel_48)) let12!p)))
(define-fun let97!p () (Poly Int) (PMul let96!p let93!p))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_49) let4!p) (PMul (PSub (PConst 1) (PConst sel_49)) let12!p)))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_50) let4!p) (PMul (PSub (PConst 1) (PConst sel_50)) let12!p)))
(define-fun let87!p () (Poly Int) (PMul let86!p let83!p))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_51) let4!p) (PMul (PSub (PConst 1) (PConst sel_51)) let12!p)))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_52) let4!p) (PMul (PSub (PConst 1) (PConst sel_52)) let12!p)))
(define-fun let77!p () (Poly Int) (PMul let76!p let73!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_53) let4!p) (PMul (PSub (PConst 1) (PConst sel_53)) let12!p)))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_54) let4!p) (PMul (PSub (PConst 1) (PConst sel_54)) let12!p)))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_55) let4!p) (PMul (PSub (PConst 1) (PConst sel_55)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_56) let4!p) (PMul (PSub (PConst 1) (PConst sel_56)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_57) let4!p) (PMul (PSub (PConst 1) (PConst sel_57)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_58) let4!p) (PMul (PSub (PConst 1) (PConst sel_58)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_59) let4!p) (PMul (PSub (PConst 1) (PConst sel_59)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_60) let4!p) (PMul (PSub (PConst 1) (PConst sel_60)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_61) let4!p) (PMul (PSub (PConst 1) (PConst sel_61)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_62) let4!p) (PMul (PSub (PConst 1) (PConst sel_62)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_63) let4!p) (PMul (PSub (PConst 1) (PConst sel_63)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_64) let4!p) (PMul (PSub (PConst 1) (PConst sel_64)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let171!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let170!p let167!p) let162!p) let157!p) let152!p) let147!p) let142!p) let137!p) let132!p) let127!p) let122!p) let117!p) let112!p) let107!p) let102!p) let97!p) let92!p) let87!p) let82!p) let77!p) let72!p) let67!p) let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let172!p () (Poly Int) (PNeg let171!p))
(define-fun let10!p () (Poly Int) (PConst 4294967295))
(define-fun let301!p () (Poly Int) (PAdd (PAdd let300!p let172!p) let10!p))
; native part
(assert (>= fresh_pf32_cmp_bit32 0)) ; native 0
(assert (< fresh_pf32_cmp_bit32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf31_cmp_bit31 0)) ; native 2
(assert (< fresh_pf31_cmp_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf30_cmp_bit30 0)) ; native 4
(assert (< fresh_pf30_cmp_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf29_cmp_bit29 0)) ; native 6
(assert (< fresh_pf29_cmp_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf28_cmp_bit28 0)) ; native 8
(assert (< fresh_pf28_cmp_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf27_cmp_bit27 0)) ; native 10
(assert (< fresh_pf27_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf26_cmp_bit26 0)) ; native 12
(assert (< fresh_pf26_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf25_cmp_bit25 0)) ; native 14
(assert (< fresh_pf25_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf24_cmp_bit24 0)) ; native 16
(assert (< fresh_pf24_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 18
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 20
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 22
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 24
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 26
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 28
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 30
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 32
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 34
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 36
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 38
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 40
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 42
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 44
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 46
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 48
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 50
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 52
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 54
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 56
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 58
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 60
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 62
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 64
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert let433) ; native 66
(assert let431) ; native 67
(assert let429) ; native 68
(assert let427) ; native 69
(assert let425) ; native 70
(assert let423) ; native 71
(assert let421) ; native 72
(assert let419) ; native 73
(assert let417) ; native 74
(assert let415) ; native 75
(assert let413) ; native 76
(assert let411) ; native 77
(assert let409) ; native 78
(assert let407) ; native 79
(assert let405) ; native 80
(assert let403) ; native 81
(assert let401) ; native 82
(assert let399) ; native 83
(assert let397) ; native 84
(assert let395) ; native 85
(assert let393) ; native 86
(assert let391) ; native 87
(assert let389) ; native 88
(assert let387) ; native 89
(assert let385) ; native 90
(assert let383) ; native 91
(assert let381) ; native 92
(assert let379) ; native 93
(assert let377) ; native 94
(assert let375) ; native 95
(assert let373) ; native 96
(assert let371) ; native 97
(assert let8) ; native 98
(assert let369) ; native 99
(assert (not let9)) ; native 100
; selector definitions
(assert (= sel_1 (ite let298 1 0))) ; def sel_1
(assert (= sel_2 (ite let294 1 0))) ; def sel_2
(assert (= sel_3 (ite let290 1 0))) ; def sel_3
(assert (= sel_4 (ite let286 1 0))) ; def sel_4
(assert (= sel_5 (ite let282 1 0))) ; def sel_5
(assert (= sel_6 (ite let278 1 0))) ; def sel_6
(assert (= sel_7 (ite let274 1 0))) ; def sel_7
(assert (= sel_8 (ite let270 1 0))) ; def sel_8
(assert (= sel_9 (ite let266 1 0))) ; def sel_9
(assert (= sel_10 (ite let262 1 0))) ; def sel_10
(assert (= sel_11 (ite let258 1 0))) ; def sel_11
(assert (= sel_12 (ite let254 1 0))) ; def sel_12
(assert (= sel_13 (ite let250 1 0))) ; def sel_13
(assert (= sel_14 (ite let246 1 0))) ; def sel_14
(assert (= sel_15 (ite let242 1 0))) ; def sel_15
(assert (= sel_16 (ite let238 1 0))) ; def sel_16
(assert (= sel_17 (ite let234 1 0))) ; def sel_17
(assert (= sel_18 (ite let230 1 0))) ; def sel_18
(assert (= sel_19 (ite let226 1 0))) ; def sel_19
(assert (= sel_20 (ite let222 1 0))) ; def sel_20
(assert (= sel_21 (ite let218 1 0))) ; def sel_21
(assert (= sel_22 (ite let214 1 0))) ; def sel_22
(assert (= sel_23 (ite let210 1 0))) ; def sel_23
(assert (= sel_24 (ite let206 1 0))) ; def sel_24
(assert (= sel_25 (ite let202 1 0))) ; def sel_25
(assert (= sel_26 (ite let198 1 0))) ; def sel_26
(assert (= sel_27 (ite let194 1 0))) ; def sel_27
(assert (= sel_28 (ite let190 1 0))) ; def sel_28
(assert (= sel_29 (ite let186 1 0))) ; def sel_29
(assert (= sel_30 (ite let182 1 0))) ; def sel_30
(assert (= sel_31 (ite let178 1 0))) ; def sel_31
(assert (= sel_32 (ite let174 1 0))) ; def sel_32
(assert (= sel_33 (ite let169 1 0))) ; def sel_33
(assert (= sel_34 (ite let165 1 0))) ; def sel_34
(assert (= sel_35 (ite let160 1 0))) ; def sel_35
(assert (= sel_36 (ite let155 1 0))) ; def sel_36
(assert (= sel_37 (ite let150 1 0))) ; def sel_37
(assert (= sel_38 (ite let145 1 0))) ; def sel_38
(assert (= sel_39 (ite let140 1 0))) ; def sel_39
(assert (= sel_40 (ite let135 1 0))) ; def sel_40
(assert (= sel_41 (ite let130 1 0))) ; def sel_41
(assert (= sel_42 (ite let125 1 0))) ; def sel_42
(assert (= sel_43 (ite let120 1 0))) ; def sel_43
(assert (= sel_44 (ite let115 1 0))) ; def sel_44
(assert (= sel_45 (ite let110 1 0))) ; def sel_45
(assert (= sel_46 (ite let105 1 0))) ; def sel_46
(assert (= sel_47 (ite let100 1 0))) ; def sel_47
(assert (= sel_48 (ite let95 1 0))) ; def sel_48
(assert (= sel_49 (ite let90 1 0))) ; def sel_49
(assert (= sel_50 (ite let85 1 0))) ; def sel_50
(assert (= sel_51 (ite let80 1 0))) ; def sel_51
(assert (= sel_52 (ite let75 1 0))) ; def sel_52
(assert (= sel_53 (ite let70 1 0))) ; def sel_53
(assert (= sel_54 (ite let65 1 0))) ; def sel_54
(assert (= sel_55 (ite let60 1 0))) ; def sel_55
(assert (= sel_56 (ite let55 1 0))) ; def sel_56
(assert (= sel_57 (ite let50 1 0))) ; def sel_57
(assert (= sel_58 (ite let45 1 0))) ; def sel_58
(assert (= sel_59 (ite let40 1 0))) ; def sel_59
(assert (= sel_60 (ite let35 1 0))) ; def sel_60
(assert (= sel_61 (ite let30 1 0))) ; def sel_61
(assert (= sel_62 (ite let25 1 0))) ; def sel_62
(assert (= sel_63 (ite let20 1 0))) ; def sel_63
(assert (= sel_64 (ite let15 1 0))) ; def sel_64
; algebraic part
(assert (eqmodP1 let432!p let367!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let430!p let365!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let428!p let363!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let426!p let361!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let424!p let359!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let422!p let357!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let420!p let355!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let418!p let353!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let416!p let351!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let414!p let349!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let412!p let347!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let410!p let345!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let408!p let343!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let406!p let341!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let404!p let339!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let402!p let337!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let400!p let335!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let398!p let333!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let396!p let331!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let394!p let329!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let392!p let327!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let390!p let325!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let388!p let323!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let386!p let321!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let384!p let319!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let382!p let317!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let380!p let315!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let378!p let313!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let376!p let311!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let374!p let309!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let372!p let307!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let370!p let305!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let368!p let301!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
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
(assert (eqP (PMul (PConst sel_47) (PSub (PConst sel_47) (PConst 1))) (PConst 0))) ; selfact sel_47
(assert (eqP (PMul (PConst sel_48) (PSub (PConst sel_48) (PConst 1))) (PConst 0))) ; selfact sel_48
(assert (eqP (PMul (PConst sel_49) (PSub (PConst sel_49) (PConst 1))) (PConst 0))) ; selfact sel_49
(assert (eqP (PMul (PConst sel_50) (PSub (PConst sel_50) (PConst 1))) (PConst 0))) ; selfact sel_50
(assert (eqP (PMul (PConst sel_51) (PSub (PConst sel_51) (PConst 1))) (PConst 0))) ; selfact sel_51
(assert (eqP (PMul (PConst sel_52) (PSub (PConst sel_52) (PConst 1))) (PConst 0))) ; selfact sel_52
(assert (eqP (PMul (PConst sel_53) (PSub (PConst sel_53) (PConst 1))) (PConst 0))) ; selfact sel_53
(assert (eqP (PMul (PConst sel_54) (PSub (PConst sel_54) (PConst 1))) (PConst 0))) ; selfact sel_54
(assert (eqP (PMul (PConst sel_55) (PSub (PConst sel_55) (PConst 1))) (PConst 0))) ; selfact sel_55
(assert (eqP (PMul (PConst sel_56) (PSub (PConst sel_56) (PConst 1))) (PConst 0))) ; selfact sel_56
(assert (eqP (PMul (PConst sel_57) (PSub (PConst sel_57) (PConst 1))) (PConst 0))) ; selfact sel_57
(assert (eqP (PMul (PConst sel_58) (PSub (PConst sel_58) (PConst 1))) (PConst 0))) ; selfact sel_58
(assert (eqP (PMul (PConst sel_59) (PSub (PConst sel_59) (PConst 1))) (PConst 0))) ; selfact sel_59
(assert (eqP (PMul (PConst sel_60) (PSub (PConst sel_60) (PConst 1))) (PConst 0))) ; selfact sel_60
(assert (eqP (PMul (PConst sel_61) (PSub (PConst sel_61) (PConst 1))) (PConst 0))) ; selfact sel_61
(assert (eqP (PMul (PConst sel_62) (PSub (PConst sel_62) (PConst 1))) (PConst 0))) ; selfact sel_62
(assert (eqP (PMul (PConst sel_63) (PSub (PConst sel_63) (PConst 1))) (PConst 0))) ; selfact sel_63
(assert (eqP (PMul (PConst sel_64) (PSub (PConst sel_64) (PConst 1))) (PConst 0))) ; selfact sel_64
(check-sat)
(exit)
