; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_31.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 33/33/33/33 disj 0/0/0/0 neg 1/0/1/0 other 64/0/64/0; selectors 62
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
(declare-fun b () (_ BitVec 31))
(declare-fun a () (_ BitVec 31))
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
(define-fun let0 () (_ BitVec 31) b)
(define-fun let1 () (_ BitVec 31) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf31_cmp_bit31)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 2147483647)
(define-fun let11 () Int 0)
(define-fun let12 () Int 1073741824)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 30 30) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 536870912)
(define-fun let18 () (_ BitVec 1) ((_ extract 29 29) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 268435456)
(define-fun let22 () (_ BitVec 1) ((_ extract 28 28) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 134217728)
(define-fun let26 () (_ BitVec 1) ((_ extract 27 27) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 67108864)
(define-fun let30 () (_ BitVec 1) ((_ extract 26 26) let0))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 33554432)
(define-fun let34 () (_ BitVec 1) ((_ extract 25 25) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 16777216)
(define-fun let38 () (_ BitVec 1) ((_ extract 24 24) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 8388608)
(define-fun let42 () (_ BitVec 1) ((_ extract 23 23) let0))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 4194304)
(define-fun let46 () (_ BitVec 1) ((_ extract 22 22) let0))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 2097152)
(define-fun let50 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () Int 1048576)
(define-fun let54 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let53 let11))
(define-fun let57 () Int 524288)
(define-fun let58 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let57 let11))
(define-fun let61 () Int 262144)
(define-fun let62 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let61 let11))
(define-fun let65 () Int 131072)
(define-fun let66 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let65 let11))
(define-fun let69 () Int 65536)
(define-fun let70 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let69 let11))
(define-fun let73 () Int 32768)
(define-fun let74 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let73 let11))
(define-fun let77 () Int 16384)
(define-fun let78 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let79 () Bool (= let78 let13))
(define-fun let80 () Int (ite let79 let77 let11))
(define-fun let81 () Int 8192)
(define-fun let82 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let81 let11))
(define-fun let85 () Int 4096)
(define-fun let86 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let85 let11))
(define-fun let89 () Int 2048)
(define-fun let90 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let91 () Bool (= let90 let13))
(define-fun let92 () Int (ite let91 let89 let11))
(define-fun let93 () Int 1024)
(define-fun let94 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let93 let11))
(define-fun let97 () Int 512)
(define-fun let98 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let99 () Bool (= let98 let13))
(define-fun let100 () Int (ite let99 let97 let11))
(define-fun let101 () Int 256)
(define-fun let102 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let103 () Bool (= let102 let13))
(define-fun let104 () Int (ite let103 let101 let11))
(define-fun let105 () Int 128)
(define-fun let106 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let107 () Bool (= let106 let13))
(define-fun let108 () Int (ite let107 let105 let11))
(define-fun let109 () Int 64)
(define-fun let110 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let111 () Bool (= let110 let13))
(define-fun let112 () Int (ite let111 let109 let11))
(define-fun let113 () Int 32)
(define-fun let114 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let113 let11))
(define-fun let117 () Int 16)
(define-fun let118 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let119 () Bool (= let118 let13))
(define-fun let120 () Int (ite let119 let117 let11))
(define-fun let121 () Int 8)
(define-fun let122 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let123 () Bool (= let122 let13))
(define-fun let124 () Int (ite let123 let121 let11))
(define-fun let125 () Int 4)
(define-fun let126 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let127 () Bool (= let126 let13))
(define-fun let128 () Int (ite let127 let125 let11))
(define-fun let129 () Int 2)
(define-fun let130 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let131 () Bool (= let130 let13))
(define-fun let132 () Int (ite let131 let129 let11))
(define-fun let133 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let134 () Bool (= let133 let13))
(define-fun let135 () Int (ite let134 let4 let11))
(define-fun let136 () Int (+ let135 let132 let128 let124 let120 let116 let112 let108 let104 let100 let96 let92 let88 let84 let80 let76 let72 let68 let64 let60 let56 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let137 () Int (- let136))
(define-fun let138 () (_ BitVec 1) ((_ extract 30 30) let1))
(define-fun let139 () Bool (= let138 let13))
(define-fun let140 () Int (ite let139 let12 let11))
(define-fun let141 () (_ BitVec 1) ((_ extract 29 29) let1))
(define-fun let142 () Bool (= let141 let13))
(define-fun let143 () Int (ite let142 let17 let11))
(define-fun let144 () (_ BitVec 1) ((_ extract 28 28) let1))
(define-fun let145 () Bool (= let144 let13))
(define-fun let146 () Int (ite let145 let21 let11))
(define-fun let147 () (_ BitVec 1) ((_ extract 27 27) let1))
(define-fun let148 () Bool (= let147 let13))
(define-fun let149 () Int (ite let148 let25 let11))
(define-fun let150 () (_ BitVec 1) ((_ extract 26 26) let1))
(define-fun let151 () Bool (= let150 let13))
(define-fun let152 () Int (ite let151 let29 let11))
(define-fun let153 () (_ BitVec 1) ((_ extract 25 25) let1))
(define-fun let154 () Bool (= let153 let13))
(define-fun let155 () Int (ite let154 let33 let11))
(define-fun let156 () (_ BitVec 1) ((_ extract 24 24) let1))
(define-fun let157 () Bool (= let156 let13))
(define-fun let158 () Int (ite let157 let37 let11))
(define-fun let159 () (_ BitVec 1) ((_ extract 23 23) let1))
(define-fun let160 () Bool (= let159 let13))
(define-fun let161 () Int (ite let160 let41 let11))
(define-fun let162 () (_ BitVec 1) ((_ extract 22 22) let1))
(define-fun let163 () Bool (= let162 let13))
(define-fun let164 () Int (ite let163 let45 let11))
(define-fun let165 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let166 () Bool (= let165 let13))
(define-fun let167 () Int (ite let166 let49 let11))
(define-fun let168 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let169 () Bool (= let168 let13))
(define-fun let170 () Int (ite let169 let53 let11))
(define-fun let171 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let172 () Bool (= let171 let13))
(define-fun let173 () Int (ite let172 let57 let11))
(define-fun let174 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let175 () Bool (= let174 let13))
(define-fun let176 () Int (ite let175 let61 let11))
(define-fun let177 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let178 () Bool (= let177 let13))
(define-fun let179 () Int (ite let178 let65 let11))
(define-fun let180 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let181 () Bool (= let180 let13))
(define-fun let182 () Int (ite let181 let69 let11))
(define-fun let183 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let184 () Bool (= let183 let13))
(define-fun let185 () Int (ite let184 let73 let11))
(define-fun let186 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let187 () Bool (= let186 let13))
(define-fun let188 () Int (ite let187 let77 let11))
(define-fun let189 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let190 () Bool (= let189 let13))
(define-fun let191 () Int (ite let190 let81 let11))
(define-fun let192 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let193 () Bool (= let192 let13))
(define-fun let194 () Int (ite let193 let85 let11))
(define-fun let195 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let196 () Bool (= let195 let13))
(define-fun let197 () Int (ite let196 let89 let11))
(define-fun let198 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let199 () Bool (= let198 let13))
(define-fun let200 () Int (ite let199 let93 let11))
(define-fun let201 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let202 () Bool (= let201 let13))
(define-fun let203 () Int (ite let202 let97 let11))
(define-fun let204 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let205 () Bool (= let204 let13))
(define-fun let206 () Int (ite let205 let101 let11))
(define-fun let207 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let208 () Bool (= let207 let13))
(define-fun let209 () Int (ite let208 let105 let11))
(define-fun let210 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let211 () Bool (= let210 let13))
(define-fun let212 () Int (ite let211 let109 let11))
(define-fun let213 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let214 () Bool (= let213 let13))
(define-fun let215 () Int (ite let214 let113 let11))
(define-fun let216 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let217 () Bool (= let216 let13))
(define-fun let218 () Int (ite let217 let117 let11))
(define-fun let219 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let220 () Bool (= let219 let13))
(define-fun let221 () Int (ite let220 let121 let11))
(define-fun let222 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let223 () Bool (= let222 let13))
(define-fun let224 () Int (ite let223 let125 let11))
(define-fun let225 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let226 () Bool (= let225 let13))
(define-fun let227 () Int (ite let226 let129 let11))
(define-fun let228 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let229 () Bool (= let228 let13))
(define-fun let230 () Int (ite let229 let4 let11))
(define-fun let231 () Int (+ let230 let227 let224 let221 let218 let215 let212 let209 let206 let203 let200 let197 let194 let191 let188 let185 let182 let179 let176 let173 let170 let167 let164 let161 let158 let155 let152 let149 let146 let143 let140))
(define-fun let232 () Int (+ let231 let137 let10))
(define-fun let233 () Int 2147483648)
(define-fun let234 () Int (* let3 let233))
(define-fun let235 () Int fresh_pf30_cmp_bit30)
(define-fun let236 () Int (* let235 let12))
(define-fun let237 () Int fresh_pf29_cmp_bit29)
(define-fun let238 () Int (* let237 let17))
(define-fun let239 () Int fresh_pf28_cmp_bit28)
(define-fun let240 () Int (* let239 let21))
(define-fun let241 () Int fresh_pf27_cmp_bit27)
(define-fun let242 () Int (* let241 let25))
(define-fun let243 () Int fresh_pf26_cmp_bit26)
(define-fun let244 () Int (* let243 let29))
(define-fun let245 () Int fresh_pf25_cmp_bit25)
(define-fun let246 () Int (* let245 let33))
(define-fun let247 () Int fresh_pf24_cmp_bit24)
(define-fun let248 () Int (* let247 let37))
(define-fun let249 () Int fresh_pf23_cmp_bit23)
(define-fun let250 () Int (* let249 let41))
(define-fun let251 () Int fresh_pf22_cmp_bit22)
(define-fun let252 () Int (* let251 let45))
(define-fun let253 () Int fresh_pf21_cmp_bit21)
(define-fun let254 () Int (* let253 let49))
(define-fun let255 () Int fresh_pf20_cmp_bit20)
(define-fun let256 () Int (* let255 let53))
(define-fun let257 () Int fresh_pf19_cmp_bit19)
(define-fun let258 () Int (* let257 let57))
(define-fun let259 () Int fresh_pf18_cmp_bit18)
(define-fun let260 () Int (* let259 let61))
(define-fun let261 () Int fresh_pf17_cmp_bit17)
(define-fun let262 () Int (* let261 let65))
(define-fun let263 () Int fresh_pf16_cmp_bit16)
(define-fun let264 () Int (* let263 let69))
(define-fun let265 () Int fresh_pf15_cmp_bit15)
(define-fun let266 () Int (* let265 let73))
(define-fun let267 () Int fresh_pf14_cmp_bit14)
(define-fun let268 () Int (* let267 let77))
(define-fun let269 () Int fresh_pf13_cmp_bit13)
(define-fun let270 () Int (* let269 let81))
(define-fun let271 () Int fresh_pf12_cmp_bit12)
(define-fun let272 () Int (* let271 let85))
(define-fun let273 () Int fresh_pf11_cmp_bit11)
(define-fun let274 () Int (* let273 let89))
(define-fun let275 () Int fresh_pf10_cmp_bit10)
(define-fun let276 () Int (* let275 let93))
(define-fun let277 () Int fresh_pf9_cmp_bit9)
(define-fun let278 () Int (* let277 let97))
(define-fun let279 () Int fresh_pf8_cmp_bit8)
(define-fun let280 () Int (* let279 let101))
(define-fun let281 () Int fresh_pf7_cmp_bit7)
(define-fun let282 () Int (* let281 let105))
(define-fun let283 () Int fresh_pf6_cmp_bit6)
(define-fun let284 () Int (* let283 let109))
(define-fun let285 () Int fresh_pf5_cmp_bit5)
(define-fun let286 () Int (* let285 let113))
(define-fun let287 () Int fresh_pf4_cmp_bit4)
(define-fun let288 () Int (* let287 let117))
(define-fun let289 () Int fresh_pf3_cmp_bit3)
(define-fun let290 () Int (* let289 let121))
(define-fun let291 () Int fresh_pf2_cmp_bit2)
(define-fun let292 () Int (* let291 let125))
(define-fun let293 () Int fresh_pf1_cmp_bit1)
(define-fun let294 () Int (* let293 let129))
(define-fun let295 () Int fresh_pf0_cmp_bit0)
(define-fun let296 () Int (+ let295 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244 let242 let240 let238 let236 let234))
(define-fun let297 () Bool (= (mod (- let296 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let235 let235))
(define-fun let299 () Bool (= (mod (- let298 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let237 let237))
(define-fun let301 () Bool (= (mod (- let300 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let239 let239))
(define-fun let303 () Bool (= (mod (- let302 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let241 let241))
(define-fun let305 () Bool (= (mod (- let304 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let243 let243))
(define-fun let307 () Bool (= (mod (- let306 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let245 let245))
(define-fun let309 () Bool (= (mod (- let308 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let247 let247))
(define-fun let311 () Bool (= (mod (- let310 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let249 let249))
(define-fun let313 () Bool (= (mod (- let312 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let251 let251))
(define-fun let315 () Bool (= (mod (- let314 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Int (* let253 let253))
(define-fun let317 () Bool (= (mod (- let316 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Int (* let255 let255))
(define-fun let319 () Bool (= (mod (- let318 let255) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Int (* let257 let257))
(define-fun let321 () Bool (= (mod (- let320 let257) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Int (* let259 let259))
(define-fun let323 () Bool (= (mod (- let322 let259) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Int (* let261 let261))
(define-fun let325 () Bool (= (mod (- let324 let261) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Int (* let263 let263))
(define-fun let327 () Bool (= (mod (- let326 let263) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let328 () Int (* let265 let265))
(define-fun let329 () Bool (= (mod (- let328 let265) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Int (* let267 let267))
(define-fun let331 () Bool (= (mod (- let330 let267) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let269 let269))
(define-fun let333 () Bool (= (mod (- let332 let269) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Int (* let271 let271))
(define-fun let335 () Bool (= (mod (- let334 let271) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int (* let273 let273))
(define-fun let337 () Bool (= (mod (- let336 let273) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int (* let275 let275))
(define-fun let339 () Bool (= (mod (- let338 let275) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Int (* let277 let277))
(define-fun let341 () Bool (= (mod (- let340 let277) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Int (* let279 let279))
(define-fun let343 () Bool (= (mod (- let342 let279) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Int (* let281 let281))
(define-fun let345 () Bool (= (mod (- let344 let281) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Int (* let283 let283))
(define-fun let347 () Bool (= (mod (- let346 let283) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let348 () Int (* let285 let285))
(define-fun let349 () Bool (= (mod (- let348 let285) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let350 () Int (* let287 let287))
(define-fun let351 () Bool (= (mod (- let350 let287) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let352 () Int (* let289 let289))
(define-fun let353 () Bool (= (mod (- let352 let289) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let354 () Int (* let291 let291))
(define-fun let355 () Bool (= (mod (- let354 let291) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let356 () Int (* let293 let293))
(define-fun let357 () Bool (= (mod (- let356 let293) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let358 () Int (* let295 let295))
(define-fun let359 () Bool (= (mod (- let358 let295) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let360 () Bool (and let359 let357 let355 let353 let351 let349 let347 let345 let343 let341 let339 let337 let335 let333 let331 let329 let327 let325 let323 let321 let319 let317 let315 let313 let311 let309 let307 let305 let303 let301 let299 let8 let297))
(define-fun let361 () Bool (=> let360 let9))
(define-fun let362 () Bool (not let361))
(define-fun let295!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let358!p () (Poly Int) (PMul let295!p let295!p))
(define-fun let293!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let356!p () (Poly Int) (PMul let293!p let293!p))
(define-fun let291!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let354!p () (Poly Int) (PMul let291!p let291!p))
(define-fun let289!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let352!p () (Poly Int) (PMul let289!p let289!p))
(define-fun let287!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let350!p () (Poly Int) (PMul let287!p let287!p))
(define-fun let285!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let348!p () (Poly Int) (PMul let285!p let285!p))
(define-fun let283!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let346!p () (Poly Int) (PMul let283!p let283!p))
(define-fun let281!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let344!p () (Poly Int) (PMul let281!p let281!p))
(define-fun let279!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let342!p () (Poly Int) (PMul let279!p let279!p))
(define-fun let277!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let340!p () (Poly Int) (PMul let277!p let277!p))
(define-fun let275!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let338!p () (Poly Int) (PMul let275!p let275!p))
(define-fun let273!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let336!p () (Poly Int) (PMul let273!p let273!p))
(define-fun let271!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let334!p () (Poly Int) (PMul let271!p let271!p))
(define-fun let269!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let332!p () (Poly Int) (PMul let269!p let269!p))
(define-fun let267!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let330!p () (Poly Int) (PMul let267!p let267!p))
(define-fun let265!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let328!p () (Poly Int) (PMul let265!p let265!p))
(define-fun let263!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let326!p () (Poly Int) (PMul let263!p let263!p))
(define-fun let261!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let324!p () (Poly Int) (PMul let261!p let261!p))
(define-fun let259!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let322!p () (Poly Int) (PMul let259!p let259!p))
(define-fun let257!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let320!p () (Poly Int) (PMul let257!p let257!p))
(define-fun let255!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let318!p () (Poly Int) (PMul let255!p let255!p))
(define-fun let253!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let316!p () (Poly Int) (PMul let253!p let253!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let314!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let249!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let312!p () (Poly Int) (PMul let249!p let249!p))
(define-fun let247!p () (Poly Int) (PConst fresh_pf24_cmp_bit24))
(define-fun let310!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf25_cmp_bit25))
(define-fun let308!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf26_cmp_bit26))
(define-fun let306!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf27_cmp_bit27))
(define-fun let304!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf28_cmp_bit28))
(define-fun let302!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf29_cmp_bit29))
(define-fun let300!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf30_cmp_bit30))
(define-fun let298!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf31_cmp_bit31))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let129!p () (Poly Int) (PConst 2))
(define-fun let294!p () (Poly Int) (PMul let293!p let129!p))
(define-fun let125!p () (Poly Int) (PConst 4))
(define-fun let292!p () (Poly Int) (PMul let291!p let125!p))
(define-fun let121!p () (Poly Int) (PConst 8))
(define-fun let290!p () (Poly Int) (PMul let289!p let121!p))
(define-fun let117!p () (Poly Int) (PConst 16))
(define-fun let288!p () (Poly Int) (PMul let287!p let117!p))
(define-fun let113!p () (Poly Int) (PConst 32))
(define-fun let286!p () (Poly Int) (PMul let285!p let113!p))
(define-fun let109!p () (Poly Int) (PConst 64))
(define-fun let284!p () (Poly Int) (PMul let283!p let109!p))
(define-fun let105!p () (Poly Int) (PConst 128))
(define-fun let282!p () (Poly Int) (PMul let281!p let105!p))
(define-fun let101!p () (Poly Int) (PConst 256))
(define-fun let280!p () (Poly Int) (PMul let279!p let101!p))
(define-fun let97!p () (Poly Int) (PConst 512))
(define-fun let278!p () (Poly Int) (PMul let277!p let97!p))
(define-fun let93!p () (Poly Int) (PConst 1024))
(define-fun let276!p () (Poly Int) (PMul let275!p let93!p))
(define-fun let89!p () (Poly Int) (PConst 2048))
(define-fun let274!p () (Poly Int) (PMul let273!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 4096))
(define-fun let272!p () (Poly Int) (PMul let271!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 8192))
(define-fun let270!p () (Poly Int) (PMul let269!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 16384))
(define-fun let268!p () (Poly Int) (PMul let267!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 32768))
(define-fun let266!p () (Poly Int) (PMul let265!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 65536))
(define-fun let264!p () (Poly Int) (PMul let263!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 131072))
(define-fun let262!p () (Poly Int) (PMul let261!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 262144))
(define-fun let260!p () (Poly Int) (PMul let259!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 524288))
(define-fun let258!p () (Poly Int) (PMul let257!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 1048576))
(define-fun let256!p () (Poly Int) (PMul let255!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 2097152))
(define-fun let254!p () (Poly Int) (PMul let253!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 4194304))
(define-fun let252!p () (Poly Int) (PMul let251!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 8388608))
(define-fun let250!p () (Poly Int) (PMul let249!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 16777216))
(define-fun let248!p () (Poly Int) (PMul let247!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 33554432))
(define-fun let246!p () (Poly Int) (PMul let245!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 67108864))
(define-fun let244!p () (Poly Int) (PMul let243!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 134217728))
(define-fun let242!p () (Poly Int) (PMul let241!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 268435456))
(define-fun let240!p () (Poly Int) (PMul let239!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 536870912))
(define-fun let238!p () (Poly Int) (PMul let237!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 1073741824))
(define-fun let236!p () (Poly Int) (PMul let235!p let12!p))
(define-fun let233!p () (Poly Int) (PConst 2147483648))
(define-fun let234!p () (Poly Int) (PMul let3!p let233!p))
(define-fun let296!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let295!p let294!p) let292!p) let290!p) let288!p) let286!p) let284!p) let282!p) let280!p) let278!p) let276!p) let274!p) let272!p) let270!p) let268!p) let266!p) let264!p) let262!p) let260!p) let258!p) let256!p) let254!p) let252!p) let250!p) let248!p) let246!p) let244!p) let242!p) let240!p) let238!p) let236!p) let234!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let230!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let227!p () (Poly Int) (PAdd (PMul (PConst sel_2) let129!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let224!p () (Poly Int) (PAdd (PMul (PConst sel_3) let125!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let221!p () (Poly Int) (PAdd (PMul (PConst sel_4) let121!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let218!p () (Poly Int) (PAdd (PMul (PConst sel_5) let117!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_6) let113!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let212!p () (Poly Int) (PAdd (PMul (PConst sel_7) let109!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_8) let105!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let206!p () (Poly Int) (PAdd (PMul (PConst sel_9) let101!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let203!p () (Poly Int) (PAdd (PMul (PConst sel_10) let97!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let200!p () (Poly Int) (PAdd (PMul (PConst sel_11) let93!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let197!p () (Poly Int) (PAdd (PMul (PConst sel_12) let89!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let194!p () (Poly Int) (PAdd (PMul (PConst sel_13) let85!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let191!p () (Poly Int) (PAdd (PMul (PConst sel_14) let81!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let188!p () (Poly Int) (PAdd (PMul (PConst sel_15) let77!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_16) let73!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let182!p () (Poly Int) (PAdd (PMul (PConst sel_17) let69!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let179!p () (Poly Int) (PAdd (PMul (PConst sel_18) let65!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_19) let61!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_20) let57!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_21) let53!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_22) let49!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_23) let45!p) (PMul (PSub (PConst 1) (PConst sel_23)) let11!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_24) let41!p) (PMul (PSub (PConst 1) (PConst sel_24)) let11!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_25) let37!p) (PMul (PSub (PConst 1) (PConst sel_25)) let11!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_26) let33!p) (PMul (PSub (PConst 1) (PConst sel_26)) let11!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_27) let29!p) (PMul (PSub (PConst 1) (PConst sel_27)) let11!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_28) let25!p) (PMul (PSub (PConst 1) (PConst sel_28)) let11!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_29) let21!p) (PMul (PSub (PConst 1) (PConst sel_29)) let11!p)))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_30) let17!p) (PMul (PSub (PConst 1) (PConst sel_30)) let11!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_31) let12!p) (PMul (PSub (PConst 1) (PConst sel_31)) let11!p)))
(define-fun let231!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let230!p let227!p) let224!p) let221!p) let218!p) let215!p) let212!p) let209!p) let206!p) let203!p) let200!p) let197!p) let194!p) let191!p) let188!p) let185!p) let182!p) let179!p) let176!p) let173!p) let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_32) let4!p) (PMul (PSub (PConst 1) (PConst sel_32)) let11!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_33) let129!p) (PMul (PSub (PConst 1) (PConst sel_33)) let11!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_34) let125!p) (PMul (PSub (PConst 1) (PConst sel_34)) let11!p)))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_35) let121!p) (PMul (PSub (PConst 1) (PConst sel_35)) let11!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_36) let117!p) (PMul (PSub (PConst 1) (PConst sel_36)) let11!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_37) let113!p) (PMul (PSub (PConst 1) (PConst sel_37)) let11!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_38) let109!p) (PMul (PSub (PConst 1) (PConst sel_38)) let11!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_39) let105!p) (PMul (PSub (PConst 1) (PConst sel_39)) let11!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_40) let101!p) (PMul (PSub (PConst 1) (PConst sel_40)) let11!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_41) let97!p) (PMul (PSub (PConst 1) (PConst sel_41)) let11!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_42) let93!p) (PMul (PSub (PConst 1) (PConst sel_42)) let11!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_43) let89!p) (PMul (PSub (PConst 1) (PConst sel_43)) let11!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_44) let85!p) (PMul (PSub (PConst 1) (PConst sel_44)) let11!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_45) let81!p) (PMul (PSub (PConst 1) (PConst sel_45)) let11!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_46) let77!p) (PMul (PSub (PConst 1) (PConst sel_46)) let11!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_47) let73!p) (PMul (PSub (PConst 1) (PConst sel_47)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_48) let69!p) (PMul (PSub (PConst 1) (PConst sel_48)) let11!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_49) let65!p) (PMul (PSub (PConst 1) (PConst sel_49)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_50) let61!p) (PMul (PSub (PConst 1) (PConst sel_50)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_51) let57!p) (PMul (PSub (PConst 1) (PConst sel_51)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_52) let53!p) (PMul (PSub (PConst 1) (PConst sel_52)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_53) let49!p) (PMul (PSub (PConst 1) (PConst sel_53)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_54) let45!p) (PMul (PSub (PConst 1) (PConst sel_54)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_55) let41!p) (PMul (PSub (PConst 1) (PConst sel_55)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_56) let37!p) (PMul (PSub (PConst 1) (PConst sel_56)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_57) let33!p) (PMul (PSub (PConst 1) (PConst sel_57)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_58) let29!p) (PMul (PSub (PConst 1) (PConst sel_58)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_59) let25!p) (PMul (PSub (PConst 1) (PConst sel_59)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_60) let21!p) (PMul (PSub (PConst 1) (PConst sel_60)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_61) let17!p) (PMul (PSub (PConst 1) (PConst sel_61)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_62) let12!p) (PMul (PSub (PConst 1) (PConst sel_62)) let11!p)))
(define-fun let136!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let135!p let132!p) let128!p) let124!p) let120!p) let116!p) let112!p) let108!p) let104!p) let100!p) let96!p) let92!p) let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p) let56!p) let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let137!p () (Poly Int) (PNeg let136!p))
(define-fun let10!p () (Poly Int) (PConst 2147483647))
(define-fun let232!p () (Poly Int) (PAdd (PAdd let231!p let137!p) let10!p))
; native part
(assert (>= fresh_pf31_cmp_bit31 0)) ; native 0
(assert (< fresh_pf31_cmp_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf30_cmp_bit30 0)) ; native 2
(assert (< fresh_pf30_cmp_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf29_cmp_bit29 0)) ; native 4
(assert (< fresh_pf29_cmp_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf28_cmp_bit28 0)) ; native 6
(assert (< fresh_pf28_cmp_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf27_cmp_bit27 0)) ; native 8
(assert (< fresh_pf27_cmp_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf26_cmp_bit26 0)) ; native 10
(assert (< fresh_pf26_cmp_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf25_cmp_bit25 0)) ; native 12
(assert (< fresh_pf25_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf24_cmp_bit24 0)) ; native 14
(assert (< fresh_pf24_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 16
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 18
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 20
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 22
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 24
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 26
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 28
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 30
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 32
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 34
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 36
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 38
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 40
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 42
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 44
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 46
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 48
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 50
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 52
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 54
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 56
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 58
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 60
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 62
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let359) ; native 64
(assert let357) ; native 65
(assert let355) ; native 66
(assert let353) ; native 67
(assert let351) ; native 68
(assert let349) ; native 69
(assert let347) ; native 70
(assert let345) ; native 71
(assert let343) ; native 72
(assert let341) ; native 73
(assert let339) ; native 74
(assert let337) ; native 75
(assert let335) ; native 76
(assert let333) ; native 77
(assert let331) ; native 78
(assert let329) ; native 79
(assert let327) ; native 80
(assert let325) ; native 81
(assert let323) ; native 82
(assert let321) ; native 83
(assert let319) ; native 84
(assert let317) ; native 85
(assert let315) ; native 86
(assert let313) ; native 87
(assert let311) ; native 88
(assert let309) ; native 89
(assert let307) ; native 90
(assert let305) ; native 91
(assert let303) ; native 92
(assert let301) ; native 93
(assert let299) ; native 94
(assert let8) ; native 95
(assert let297) ; native 96
(assert (not let9)) ; native 97
; selector definitions
(assert (= sel_1 (ite let229 1 0))) ; def sel_1
(assert (= sel_2 (ite let226 1 0))) ; def sel_2
(assert (= sel_3 (ite let223 1 0))) ; def sel_3
(assert (= sel_4 (ite let220 1 0))) ; def sel_4
(assert (= sel_5 (ite let217 1 0))) ; def sel_5
(assert (= sel_6 (ite let214 1 0))) ; def sel_6
(assert (= sel_7 (ite let211 1 0))) ; def sel_7
(assert (= sel_8 (ite let208 1 0))) ; def sel_8
(assert (= sel_9 (ite let205 1 0))) ; def sel_9
(assert (= sel_10 (ite let202 1 0))) ; def sel_10
(assert (= sel_11 (ite let199 1 0))) ; def sel_11
(assert (= sel_12 (ite let196 1 0))) ; def sel_12
(assert (= sel_13 (ite let193 1 0))) ; def sel_13
(assert (= sel_14 (ite let190 1 0))) ; def sel_14
(assert (= sel_15 (ite let187 1 0))) ; def sel_15
(assert (= sel_16 (ite let184 1 0))) ; def sel_16
(assert (= sel_17 (ite let181 1 0))) ; def sel_17
(assert (= sel_18 (ite let178 1 0))) ; def sel_18
(assert (= sel_19 (ite let175 1 0))) ; def sel_19
(assert (= sel_20 (ite let172 1 0))) ; def sel_20
(assert (= sel_21 (ite let169 1 0))) ; def sel_21
(assert (= sel_22 (ite let166 1 0))) ; def sel_22
(assert (= sel_23 (ite let163 1 0))) ; def sel_23
(assert (= sel_24 (ite let160 1 0))) ; def sel_24
(assert (= sel_25 (ite let157 1 0))) ; def sel_25
(assert (= sel_26 (ite let154 1 0))) ; def sel_26
(assert (= sel_27 (ite let151 1 0))) ; def sel_27
(assert (= sel_28 (ite let148 1 0))) ; def sel_28
(assert (= sel_29 (ite let145 1 0))) ; def sel_29
(assert (= sel_30 (ite let142 1 0))) ; def sel_30
(assert (= sel_31 (ite let139 1 0))) ; def sel_31
(assert (= sel_32 (ite let134 1 0))) ; def sel_32
(assert (= sel_33 (ite let131 1 0))) ; def sel_33
(assert (= sel_34 (ite let127 1 0))) ; def sel_34
(assert (= sel_35 (ite let123 1 0))) ; def sel_35
(assert (= sel_36 (ite let119 1 0))) ; def sel_36
(assert (= sel_37 (ite let115 1 0))) ; def sel_37
(assert (= sel_38 (ite let111 1 0))) ; def sel_38
(assert (= sel_39 (ite let107 1 0))) ; def sel_39
(assert (= sel_40 (ite let103 1 0))) ; def sel_40
(assert (= sel_41 (ite let99 1 0))) ; def sel_41
(assert (= sel_42 (ite let95 1 0))) ; def sel_42
(assert (= sel_43 (ite let91 1 0))) ; def sel_43
(assert (= sel_44 (ite let87 1 0))) ; def sel_44
(assert (= sel_45 (ite let83 1 0))) ; def sel_45
(assert (= sel_46 (ite let79 1 0))) ; def sel_46
(assert (= sel_47 (ite let75 1 0))) ; def sel_47
(assert (= sel_48 (ite let71 1 0))) ; def sel_48
(assert (= sel_49 (ite let67 1 0))) ; def sel_49
(assert (= sel_50 (ite let63 1 0))) ; def sel_50
(assert (= sel_51 (ite let59 1 0))) ; def sel_51
(assert (= sel_52 (ite let55 1 0))) ; def sel_52
(assert (= sel_53 (ite let51 1 0))) ; def sel_53
(assert (= sel_54 (ite let47 1 0))) ; def sel_54
(assert (= sel_55 (ite let43 1 0))) ; def sel_55
(assert (= sel_56 (ite let39 1 0))) ; def sel_56
(assert (= sel_57 (ite let35 1 0))) ; def sel_57
(assert (= sel_58 (ite let31 1 0))) ; def sel_58
(assert (= sel_59 (ite let27 1 0))) ; def sel_59
(assert (= sel_60 (ite let23 1 0))) ; def sel_60
(assert (= sel_61 (ite let19 1 0))) ; def sel_61
(assert (= sel_62 (ite let15 1 0))) ; def sel_62
; algebraic part
(assert (eqmodP1 let358!p let295!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let356!p let293!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let354!p let291!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let352!p let289!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let350!p let287!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let348!p let285!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let346!p let283!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let344!p let281!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let342!p let279!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let340!p let277!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let338!p let275!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let336!p let273!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let334!p let271!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let332!p let269!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let330!p let267!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let328!p let265!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let326!p let263!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let324!p let261!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let322!p let259!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let320!p let257!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let318!p let255!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let316!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let314!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let312!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let310!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let308!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let306!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let304!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let302!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let300!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let298!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let296!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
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
(check-sat)
(exit)
