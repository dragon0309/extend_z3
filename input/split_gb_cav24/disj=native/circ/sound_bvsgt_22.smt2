; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_22.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/0/1/0 other 46/0/46/0; selectors 44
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
(declare-fun b () (_ BitVec 22))
(declare-fun a () (_ BitVec 22))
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
(define-fun let0 () (_ BitVec 22) b)
(define-fun let1 () (_ BitVec 22) a)
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf22_cmp_bit22)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 4194303)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938579087361)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 1048576)
(define-fun let19 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 524288)
(define-fun let24 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 262144)
(define-fun let29 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 131072)
(define-fun let34 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 65536)
(define-fun let39 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 32768)
(define-fun let44 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 16384)
(define-fun let49 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 8192)
(define-fun let54 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 4096)
(define-fun let59 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int 2048)
(define-fun let64 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let4 let12))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Int 1024)
(define-fun let69 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let12))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Int 512)
(define-fun let74 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let12))
(define-fun let77 () Int (* let76 let73))
(define-fun let78 () Int 256)
(define-fun let79 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let4 let12))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int 128)
(define-fun let84 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let85 () Bool (= let84 let13))
(define-fun let86 () Int (ite let85 let4 let12))
(define-fun let87 () Int (* let86 let83))
(define-fun let88 () Int 64)
(define-fun let89 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let12))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int 32)
(define-fun let94 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let4 let12))
(define-fun let97 () Int (* let96 let93))
(define-fun let98 () Int 16)
(define-fun let99 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let100 () Bool (= let99 let13))
(define-fun let101 () Int (ite let100 let4 let12))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Int 8)
(define-fun let104 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let4 let12))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int 4)
(define-fun let109 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let4 let12))
(define-fun let112 () Int (* let111 let108))
(define-fun let113 () Int 2)
(define-fun let114 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let4 let12))
(define-fun let117 () Int (* let116 let113))
(define-fun let118 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let119 () Bool (= let118 let13))
(define-fun let120 () Int (ite let119 let4 let12))
(define-fun let121 () Int (+ let120 let117 let112 let107 let102 let97 let92 let87 let82 let77 let72 let67 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let122 () Int (- let121))
(define-fun let123 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let124 () Bool (= let123 let13))
(define-fun let125 () Int (ite let124 let4 let12))
(define-fun let126 () Int (* let125 let11))
(define-fun let127 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let128 () Bool (= let127 let13))
(define-fun let129 () Int (ite let128 let4 let12))
(define-fun let130 () Int (* let129 let18))
(define-fun let131 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let132 () Bool (= let131 let13))
(define-fun let133 () Int (ite let132 let4 let12))
(define-fun let134 () Int (* let133 let23))
(define-fun let135 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let136 () Bool (= let135 let13))
(define-fun let137 () Int (ite let136 let4 let12))
(define-fun let138 () Int (* let137 let28))
(define-fun let139 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let140 () Bool (= let139 let13))
(define-fun let141 () Int (ite let140 let4 let12))
(define-fun let142 () Int (* let141 let33))
(define-fun let143 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let144 () Bool (= let143 let13))
(define-fun let145 () Int (ite let144 let4 let12))
(define-fun let146 () Int (* let145 let38))
(define-fun let147 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let148 () Bool (= let147 let13))
(define-fun let149 () Int (ite let148 let4 let12))
(define-fun let150 () Int (* let149 let43))
(define-fun let151 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let152 () Bool (= let151 let13))
(define-fun let153 () Int (ite let152 let4 let12))
(define-fun let154 () Int (* let153 let48))
(define-fun let155 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let156 () Bool (= let155 let13))
(define-fun let157 () Int (ite let156 let4 let12))
(define-fun let158 () Int (* let157 let53))
(define-fun let159 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let160 () Bool (= let159 let13))
(define-fun let161 () Int (ite let160 let4 let12))
(define-fun let162 () Int (* let161 let58))
(define-fun let163 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let164 () Bool (= let163 let13))
(define-fun let165 () Int (ite let164 let4 let12))
(define-fun let166 () Int (* let165 let63))
(define-fun let167 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let168 () Bool (= let167 let13))
(define-fun let169 () Int (ite let168 let4 let12))
(define-fun let170 () Int (* let169 let68))
(define-fun let171 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let172 () Bool (= let171 let13))
(define-fun let173 () Int (ite let172 let4 let12))
(define-fun let174 () Int (* let173 let73))
(define-fun let175 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let176 () Bool (= let175 let13))
(define-fun let177 () Int (ite let176 let4 let12))
(define-fun let178 () Int (* let177 let78))
(define-fun let179 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let180 () Bool (= let179 let13))
(define-fun let181 () Int (ite let180 let4 let12))
(define-fun let182 () Int (* let181 let83))
(define-fun let183 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let184 () Bool (= let183 let13))
(define-fun let185 () Int (ite let184 let4 let12))
(define-fun let186 () Int (* let185 let88))
(define-fun let187 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let188 () Bool (= let187 let13))
(define-fun let189 () Int (ite let188 let4 let12))
(define-fun let190 () Int (* let189 let93))
(define-fun let191 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let192 () Bool (= let191 let13))
(define-fun let193 () Int (ite let192 let4 let12))
(define-fun let194 () Int (* let193 let98))
(define-fun let195 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let196 () Bool (= let195 let13))
(define-fun let197 () Int (ite let196 let4 let12))
(define-fun let198 () Int (* let197 let103))
(define-fun let199 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let200 () Bool (= let199 let13))
(define-fun let201 () Int (ite let200 let4 let12))
(define-fun let202 () Int (* let201 let108))
(define-fun let203 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let204 () Bool (= let203 let13))
(define-fun let205 () Int (ite let204 let4 let12))
(define-fun let206 () Int (* let205 let113))
(define-fun let207 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let208 () Bool (= let207 let13))
(define-fun let209 () Int (ite let208 let4 let12))
(define-fun let210 () Int (+ let209 let206 let202 let198 let194 let190 let186 let182 let178 let174 let170 let166 let162 let158 let154 let150 let146 let142 let138 let134 let130 let126))
(define-fun let211 () Int (+ let210 let122 let10))
(define-fun let212 () Int 4194304)
(define-fun let213 () Int (* let3 let212))
(define-fun let214 () Int 2097152)
(define-fun let215 () Int fresh_pf21_cmp_bit21)
(define-fun let216 () Int (* let215 let214))
(define-fun let217 () Int fresh_pf20_cmp_bit20)
(define-fun let218 () Int (* let217 let18))
(define-fun let219 () Int fresh_pf19_cmp_bit19)
(define-fun let220 () Int (* let219 let23))
(define-fun let221 () Int fresh_pf18_cmp_bit18)
(define-fun let222 () Int (* let221 let28))
(define-fun let223 () Int fresh_pf17_cmp_bit17)
(define-fun let224 () Int (* let223 let33))
(define-fun let225 () Int fresh_pf16_cmp_bit16)
(define-fun let226 () Int (* let225 let38))
(define-fun let227 () Int fresh_pf15_cmp_bit15)
(define-fun let228 () Int (* let227 let43))
(define-fun let229 () Int fresh_pf14_cmp_bit14)
(define-fun let230 () Int (* let229 let48))
(define-fun let231 () Int fresh_pf13_cmp_bit13)
(define-fun let232 () Int (* let231 let53))
(define-fun let233 () Int fresh_pf12_cmp_bit12)
(define-fun let234 () Int (* let233 let58))
(define-fun let235 () Int fresh_pf11_cmp_bit11)
(define-fun let236 () Int (* let235 let63))
(define-fun let237 () Int fresh_pf10_cmp_bit10)
(define-fun let238 () Int (* let237 let68))
(define-fun let239 () Int fresh_pf9_cmp_bit9)
(define-fun let240 () Int (* let239 let73))
(define-fun let241 () Int fresh_pf8_cmp_bit8)
(define-fun let242 () Int (* let241 let78))
(define-fun let243 () Int fresh_pf7_cmp_bit7)
(define-fun let244 () Int (* let243 let83))
(define-fun let245 () Int fresh_pf6_cmp_bit6)
(define-fun let246 () Int (* let245 let88))
(define-fun let247 () Int fresh_pf5_cmp_bit5)
(define-fun let248 () Int (* let247 let93))
(define-fun let249 () Int fresh_pf4_cmp_bit4)
(define-fun let250 () Int (* let249 let98))
(define-fun let251 () Int fresh_pf3_cmp_bit3)
(define-fun let252 () Int (* let251 let103))
(define-fun let253 () Int fresh_pf2_cmp_bit2)
(define-fun let254 () Int (* let253 let108))
(define-fun let255 () Int fresh_pf1_cmp_bit1)
(define-fun let256 () Int (* let255 let113))
(define-fun let257 () Int fresh_pf0_cmp_bit0)
(define-fun let258 () Int (+ let257 let256 let254 let252 let250 let248 let246 let244 let242 let240 let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let213))
(define-fun let259 () Bool (= (mod (- let258 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let215 let215))
(define-fun let261 () Bool (= (mod (- let260 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let217 let217))
(define-fun let263 () Bool (= (mod (- let262 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let219 let219))
(define-fun let265 () Bool (= (mod (- let264 let219) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let221 let221))
(define-fun let267 () Bool (= (mod (- let266 let221) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let223 let223))
(define-fun let269 () Bool (= (mod (- let268 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let225 let225))
(define-fun let271 () Bool (= (mod (- let270 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let227 let227))
(define-fun let273 () Bool (= (mod (- let272 let227) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let229 let229))
(define-fun let275 () Bool (= (mod (- let274 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let231 let231))
(define-fun let277 () Bool (= (mod (- let276 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let233 let233))
(define-fun let279 () Bool (= (mod (- let278 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let235 let235))
(define-fun let281 () Bool (= (mod (- let280 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let237 let237))
(define-fun let283 () Bool (= (mod (- let282 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let239 let239))
(define-fun let285 () Bool (= (mod (- let284 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let241 let241))
(define-fun let287 () Bool (= (mod (- let286 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let243 let243))
(define-fun let289 () Bool (= (mod (- let288 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let245 let245))
(define-fun let291 () Bool (= (mod (- let290 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let247 let247))
(define-fun let293 () Bool (= (mod (- let292 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let249 let249))
(define-fun let295 () Bool (= (mod (- let294 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let251 let251))
(define-fun let297 () Bool (= (mod (- let296 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let253 let253))
(define-fun let299 () Bool (= (mod (- let298 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let255 let255))
(define-fun let301 () Bool (= (mod (- let300 let255) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let257 let257))
(define-fun let303 () Bool (= (mod (- let302 let257) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Bool (and let303 let301 let299 let297 let295 let293 let291 let289 let287 let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let8 let259))
(define-fun let305 () Bool (=> let304 let9))
(define-fun let306 () Bool (not let305))
(define-fun let257!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let302!p () (Poly Int) (PMul let257!p let257!p))
(define-fun let255!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let300!p () (Poly Int) (PMul let255!p let255!p))
(define-fun let253!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let298!p () (Poly Int) (PMul let253!p let253!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let296!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let249!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let294!p () (Poly Int) (PMul let249!p let249!p))
(define-fun let247!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let292!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let290!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let288!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let286!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let284!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let282!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let280!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let278!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let231!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let276!p () (Poly Int) (PMul let231!p let231!p))
(define-fun let229!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let274!p () (Poly Int) (PMul let229!p let229!p))
(define-fun let227!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let272!p () (Poly Int) (PMul let227!p let227!p))
(define-fun let225!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let270!p () (Poly Int) (PMul let225!p let225!p))
(define-fun let223!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let268!p () (Poly Int) (PMul let223!p let223!p))
(define-fun let221!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let266!p () (Poly Int) (PMul let221!p let221!p))
(define-fun let219!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let264!p () (Poly Int) (PMul let219!p let219!p))
(define-fun let217!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let262!p () (Poly Int) (PMul let217!p let217!p))
(define-fun let215!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let260!p () (Poly Int) (PMul let215!p let215!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let113!p () (Poly Int) (PConst 2))
(define-fun let256!p () (Poly Int) (PMul let255!p let113!p))
(define-fun let108!p () (Poly Int) (PConst 4))
(define-fun let254!p () (Poly Int) (PMul let253!p let108!p))
(define-fun let103!p () (Poly Int) (PConst 8))
(define-fun let252!p () (Poly Int) (PMul let251!p let103!p))
(define-fun let98!p () (Poly Int) (PConst 16))
(define-fun let250!p () (Poly Int) (PMul let249!p let98!p))
(define-fun let93!p () (Poly Int) (PConst 32))
(define-fun let248!p () (Poly Int) (PMul let247!p let93!p))
(define-fun let88!p () (Poly Int) (PConst 64))
(define-fun let246!p () (Poly Int) (PMul let245!p let88!p))
(define-fun let83!p () (Poly Int) (PConst 128))
(define-fun let244!p () (Poly Int) (PMul let243!p let83!p))
(define-fun let78!p () (Poly Int) (PConst 256))
(define-fun let242!p () (Poly Int) (PMul let241!p let78!p))
(define-fun let73!p () (Poly Int) (PConst 512))
(define-fun let240!p () (Poly Int) (PMul let239!p let73!p))
(define-fun let68!p () (Poly Int) (PConst 1024))
(define-fun let238!p () (Poly Int) (PMul let237!p let68!p))
(define-fun let63!p () (Poly Int) (PConst 2048))
(define-fun let236!p () (Poly Int) (PMul let235!p let63!p))
(define-fun let58!p () (Poly Int) (PConst 4096))
(define-fun let234!p () (Poly Int) (PMul let233!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 8192))
(define-fun let232!p () (Poly Int) (PMul let231!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 16384))
(define-fun let230!p () (Poly Int) (PMul let229!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 32768))
(define-fun let228!p () (Poly Int) (PMul let227!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 65536))
(define-fun let226!p () (Poly Int) (PMul let225!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 131072))
(define-fun let224!p () (Poly Int) (PMul let223!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 262144))
(define-fun let222!p () (Poly Int) (PMul let221!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 524288))
(define-fun let220!p () (Poly Int) (PMul let219!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 1048576))
(define-fun let218!p () (Poly Int) (PMul let217!p let18!p))
(define-fun let214!p () (Poly Int) (PConst 2097152))
(define-fun let216!p () (Poly Int) (PMul let215!p let214!p))
(define-fun let212!p () (Poly Int) (PConst 4194304))
(define-fun let213!p () (Poly Int) (PMul let3!p let212!p))
(define-fun let258!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let257!p let256!p) let254!p) let252!p) let250!p) let248!p) let246!p) let244!p) let242!p) let240!p) let238!p) let236!p) let234!p) let232!p) let230!p) let228!p) let226!p) let224!p) let222!p) let220!p) let218!p) let216!p) let213!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let205!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let206!p () (Poly Int) (PMul let205!p let113!p))
(define-fun let201!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let202!p () (Poly Int) (PMul let201!p let108!p))
(define-fun let197!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let198!p () (Poly Int) (PMul let197!p let103!p))
(define-fun let193!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let194!p () (Poly Int) (PMul let193!p let98!p))
(define-fun let189!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let190!p () (Poly Int) (PMul let189!p let93!p))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let186!p () (Poly Int) (PMul let185!p let88!p))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let182!p () (Poly Int) (PMul let181!p let83!p))
(define-fun let177!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let178!p () (Poly Int) (PMul let177!p let78!p))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let174!p () (Poly Int) (PMul let173!p let73!p))
(define-fun let169!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let170!p () (Poly Int) (PMul let169!p let68!p))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let166!p () (Poly Int) (PMul let165!p let63!p))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let162!p () (Poly Int) (PMul let161!p let58!p))
(define-fun let157!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let158!p () (Poly Int) (PMul let157!p let53!p))
(define-fun let153!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let154!p () (Poly Int) (PMul let153!p let48!p))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let150!p () (Poly Int) (PMul let149!p let43!p))
(define-fun let145!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let146!p () (Poly Int) (PMul let145!p let38!p))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let142!p () (Poly Int) (PMul let141!p let33!p))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let138!p () (Poly Int) (PMul let137!p let28!p))
(define-fun let133!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let134!p () (Poly Int) (PMul let133!p let23!p))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let130!p () (Poly Int) (PMul let129!p let18!p))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938579087361))
(define-fun let126!p () (Poly Int) (PMul let125!p let11!p))
(define-fun let210!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let209!p let206!p) let202!p) let198!p) let194!p) let190!p) let186!p) let182!p) let178!p) let174!p) let170!p) let166!p) let162!p) let158!p) let154!p) let150!p) let146!p) let142!p) let138!p) let134!p) let130!p) let126!p))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let12!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let12!p)))
(define-fun let117!p () (Poly Int) (PMul let116!p let113!p))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_25) let4!p) (PMul (PSub (PConst 1) (PConst sel_25)) let12!p)))
(define-fun let112!p () (Poly Int) (PMul let111!p let108!p))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_26) let4!p) (PMul (PSub (PConst 1) (PConst sel_26)) let12!p)))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_27) let4!p) (PMul (PSub (PConst 1) (PConst sel_27)) let12!p)))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_28) let4!p) (PMul (PSub (PConst 1) (PConst sel_28)) let12!p)))
(define-fun let97!p () (Poly Int) (PMul let96!p let93!p))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_29) let4!p) (PMul (PSub (PConst 1) (PConst sel_29)) let12!p)))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_30) let4!p) (PMul (PSub (PConst 1) (PConst sel_30)) let12!p)))
(define-fun let87!p () (Poly Int) (PMul let86!p let83!p))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_31) let4!p) (PMul (PSub (PConst 1) (PConst sel_31)) let12!p)))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_32) let4!p) (PMul (PSub (PConst 1) (PConst sel_32)) let12!p)))
(define-fun let77!p () (Poly Int) (PMul let76!p let73!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_33) let4!p) (PMul (PSub (PConst 1) (PConst sel_33)) let12!p)))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_34) let4!p) (PMul (PSub (PConst 1) (PConst sel_34)) let12!p)))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_35) let4!p) (PMul (PSub (PConst 1) (PConst sel_35)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_36) let4!p) (PMul (PSub (PConst 1) (PConst sel_36)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_37) let4!p) (PMul (PSub (PConst 1) (PConst sel_37)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_38) let4!p) (PMul (PSub (PConst 1) (PConst sel_38)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_39) let4!p) (PMul (PSub (PConst 1) (PConst sel_39)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_40) let4!p) (PMul (PSub (PConst 1) (PConst sel_40)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_41) let4!p) (PMul (PSub (PConst 1) (PConst sel_41)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_42) let4!p) (PMul (PSub (PConst 1) (PConst sel_42)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_43) let4!p) (PMul (PSub (PConst 1) (PConst sel_43)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_44) let4!p) (PMul (PSub (PConst 1) (PConst sel_44)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let121!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let120!p let117!p) let112!p) let107!p) let102!p) let97!p) let92!p) let87!p) let82!p) let77!p) let72!p) let67!p) let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let122!p () (Poly Int) (PNeg let121!p))
(define-fun let10!p () (Poly Int) (PConst 4194303))
(define-fun let211!p () (Poly Int) (PAdd (PAdd let210!p let122!p) let10!p))
; native part
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 0
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 2
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 4
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 6
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 8
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 10
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 12
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 14
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 16
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 18
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 20
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 22
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 24
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 26
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 28
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 30
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 32
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 34
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 36
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 38
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 40
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 42
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 44
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert let303) ; native 46
(assert let301) ; native 47
(assert let299) ; native 48
(assert let297) ; native 49
(assert let295) ; native 50
(assert let293) ; native 51
(assert let291) ; native 52
(assert let289) ; native 53
(assert let287) ; native 54
(assert let285) ; native 55
(assert let283) ; native 56
(assert let281) ; native 57
(assert let279) ; native 58
(assert let277) ; native 59
(assert let275) ; native 60
(assert let273) ; native 61
(assert let271) ; native 62
(assert let269) ; native 63
(assert let267) ; native 64
(assert let265) ; native 65
(assert let263) ; native 66
(assert let261) ; native 67
(assert let8) ; native 68
(assert let259) ; native 69
(assert (not let9)) ; native 70
; selector definitions
(assert (= sel_1 (ite let208 1 0))) ; def sel_1
(assert (= sel_2 (ite let204 1 0))) ; def sel_2
(assert (= sel_3 (ite let200 1 0))) ; def sel_3
(assert (= sel_4 (ite let196 1 0))) ; def sel_4
(assert (= sel_5 (ite let192 1 0))) ; def sel_5
(assert (= sel_6 (ite let188 1 0))) ; def sel_6
(assert (= sel_7 (ite let184 1 0))) ; def sel_7
(assert (= sel_8 (ite let180 1 0))) ; def sel_8
(assert (= sel_9 (ite let176 1 0))) ; def sel_9
(assert (= sel_10 (ite let172 1 0))) ; def sel_10
(assert (= sel_11 (ite let168 1 0))) ; def sel_11
(assert (= sel_12 (ite let164 1 0))) ; def sel_12
(assert (= sel_13 (ite let160 1 0))) ; def sel_13
(assert (= sel_14 (ite let156 1 0))) ; def sel_14
(assert (= sel_15 (ite let152 1 0))) ; def sel_15
(assert (= sel_16 (ite let148 1 0))) ; def sel_16
(assert (= sel_17 (ite let144 1 0))) ; def sel_17
(assert (= sel_18 (ite let140 1 0))) ; def sel_18
(assert (= sel_19 (ite let136 1 0))) ; def sel_19
(assert (= sel_20 (ite let132 1 0))) ; def sel_20
(assert (= sel_21 (ite let128 1 0))) ; def sel_21
(assert (= sel_22 (ite let124 1 0))) ; def sel_22
(assert (= sel_23 (ite let119 1 0))) ; def sel_23
(assert (= sel_24 (ite let115 1 0))) ; def sel_24
(assert (= sel_25 (ite let110 1 0))) ; def sel_25
(assert (= sel_26 (ite let105 1 0))) ; def sel_26
(assert (= sel_27 (ite let100 1 0))) ; def sel_27
(assert (= sel_28 (ite let95 1 0))) ; def sel_28
(assert (= sel_29 (ite let90 1 0))) ; def sel_29
(assert (= sel_30 (ite let85 1 0))) ; def sel_30
(assert (= sel_31 (ite let80 1 0))) ; def sel_31
(assert (= sel_32 (ite let75 1 0))) ; def sel_32
(assert (= sel_33 (ite let70 1 0))) ; def sel_33
(assert (= sel_34 (ite let65 1 0))) ; def sel_34
(assert (= sel_35 (ite let60 1 0))) ; def sel_35
(assert (= sel_36 (ite let55 1 0))) ; def sel_36
(assert (= sel_37 (ite let50 1 0))) ; def sel_37
(assert (= sel_38 (ite let45 1 0))) ; def sel_38
(assert (= sel_39 (ite let40 1 0))) ; def sel_39
(assert (= sel_40 (ite let35 1 0))) ; def sel_40
(assert (= sel_41 (ite let30 1 0))) ; def sel_41
(assert (= sel_42 (ite let25 1 0))) ; def sel_42
(assert (= sel_43 (ite let20 1 0))) ; def sel_43
(assert (= sel_44 (ite let15 1 0))) ; def sel_44
; algebraic part
(assert (eqmodP1 let302!p let257!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let300!p let255!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let298!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let296!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let294!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let292!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let290!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let288!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let286!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let284!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let282!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let280!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let278!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let276!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let274!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let272!p let227!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let270!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let268!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let266!p let221!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let264!p let219!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let262!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let260!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let258!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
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
(check-sat)
(exit)
