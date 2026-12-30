; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_21.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 23/23/23/23 disj 0/0/0/0 neg 1/0/1/0 other 44/0/44/0; selectors 42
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
(declare-fun b () (_ BitVec 21))
(declare-fun a () (_ BitVec 21))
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
(define-fun let0 () (_ BitVec 21) b)
(define-fun let1 () (_ BitVec 21) a)
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf21_cmp_bit21)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 2097151)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938580135937)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 524288)
(define-fun let19 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 262144)
(define-fun let24 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 131072)
(define-fun let29 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 65536)
(define-fun let34 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 32768)
(define-fun let39 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 16384)
(define-fun let44 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 8192)
(define-fun let49 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 4096)
(define-fun let54 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 2048)
(define-fun let59 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int 1024)
(define-fun let64 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let4 let12))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Int 512)
(define-fun let69 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let12))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Int 256)
(define-fun let74 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let12))
(define-fun let77 () Int (* let76 let73))
(define-fun let78 () Int 128)
(define-fun let79 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let4 let12))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int 64)
(define-fun let84 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let85 () Bool (= let84 let13))
(define-fun let86 () Int (ite let85 let4 let12))
(define-fun let87 () Int (* let86 let83))
(define-fun let88 () Int 32)
(define-fun let89 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let12))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int 16)
(define-fun let94 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let4 let12))
(define-fun let97 () Int (* let96 let93))
(define-fun let98 () Int 8)
(define-fun let99 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let100 () Bool (= let99 let13))
(define-fun let101 () Int (ite let100 let4 let12))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Int 4)
(define-fun let104 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let4 let12))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int 2)
(define-fun let109 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let4 let12))
(define-fun let112 () Int (* let111 let108))
(define-fun let113 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let114 () Bool (= let113 let13))
(define-fun let115 () Int (ite let114 let4 let12))
(define-fun let116 () Int (+ let115 let112 let107 let102 let97 let92 let87 let82 let77 let72 let67 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let117 () Int (- let116))
(define-fun let118 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let119 () Bool (= let118 let13))
(define-fun let120 () Int (ite let119 let4 let12))
(define-fun let121 () Int (* let120 let11))
(define-fun let122 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let123 () Bool (= let122 let13))
(define-fun let124 () Int (ite let123 let4 let12))
(define-fun let125 () Int (* let124 let18))
(define-fun let126 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let127 () Bool (= let126 let13))
(define-fun let128 () Int (ite let127 let4 let12))
(define-fun let129 () Int (* let128 let23))
(define-fun let130 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let131 () Bool (= let130 let13))
(define-fun let132 () Int (ite let131 let4 let12))
(define-fun let133 () Int (* let132 let28))
(define-fun let134 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let135 () Bool (= let134 let13))
(define-fun let136 () Int (ite let135 let4 let12))
(define-fun let137 () Int (* let136 let33))
(define-fun let138 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let139 () Bool (= let138 let13))
(define-fun let140 () Int (ite let139 let4 let12))
(define-fun let141 () Int (* let140 let38))
(define-fun let142 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let143 () Bool (= let142 let13))
(define-fun let144 () Int (ite let143 let4 let12))
(define-fun let145 () Int (* let144 let43))
(define-fun let146 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let147 () Bool (= let146 let13))
(define-fun let148 () Int (ite let147 let4 let12))
(define-fun let149 () Int (* let148 let48))
(define-fun let150 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let151 () Bool (= let150 let13))
(define-fun let152 () Int (ite let151 let4 let12))
(define-fun let153 () Int (* let152 let53))
(define-fun let154 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let155 () Bool (= let154 let13))
(define-fun let156 () Int (ite let155 let4 let12))
(define-fun let157 () Int (* let156 let58))
(define-fun let158 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let159 () Bool (= let158 let13))
(define-fun let160 () Int (ite let159 let4 let12))
(define-fun let161 () Int (* let160 let63))
(define-fun let162 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let163 () Bool (= let162 let13))
(define-fun let164 () Int (ite let163 let4 let12))
(define-fun let165 () Int (* let164 let68))
(define-fun let166 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let167 () Bool (= let166 let13))
(define-fun let168 () Int (ite let167 let4 let12))
(define-fun let169 () Int (* let168 let73))
(define-fun let170 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let171 () Bool (= let170 let13))
(define-fun let172 () Int (ite let171 let4 let12))
(define-fun let173 () Int (* let172 let78))
(define-fun let174 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let175 () Bool (= let174 let13))
(define-fun let176 () Int (ite let175 let4 let12))
(define-fun let177 () Int (* let176 let83))
(define-fun let178 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let179 () Bool (= let178 let13))
(define-fun let180 () Int (ite let179 let4 let12))
(define-fun let181 () Int (* let180 let88))
(define-fun let182 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let183 () Bool (= let182 let13))
(define-fun let184 () Int (ite let183 let4 let12))
(define-fun let185 () Int (* let184 let93))
(define-fun let186 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let187 () Bool (= let186 let13))
(define-fun let188 () Int (ite let187 let4 let12))
(define-fun let189 () Int (* let188 let98))
(define-fun let190 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let191 () Bool (= let190 let13))
(define-fun let192 () Int (ite let191 let4 let12))
(define-fun let193 () Int (* let192 let103))
(define-fun let194 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let195 () Bool (= let194 let13))
(define-fun let196 () Int (ite let195 let4 let12))
(define-fun let197 () Int (* let196 let108))
(define-fun let198 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let199 () Bool (= let198 let13))
(define-fun let200 () Int (ite let199 let4 let12))
(define-fun let201 () Int (+ let200 let197 let193 let189 let185 let181 let177 let173 let169 let165 let161 let157 let153 let149 let145 let141 let137 let133 let129 let125 let121))
(define-fun let202 () Int (+ let201 let117 let10))
(define-fun let203 () Int 2097152)
(define-fun let204 () Int (* let3 let203))
(define-fun let205 () Int 1048576)
(define-fun let206 () Int fresh_pf20_cmp_bit20)
(define-fun let207 () Int (* let206 let205))
(define-fun let208 () Int fresh_pf19_cmp_bit19)
(define-fun let209 () Int (* let208 let18))
(define-fun let210 () Int fresh_pf18_cmp_bit18)
(define-fun let211 () Int (* let210 let23))
(define-fun let212 () Int fresh_pf17_cmp_bit17)
(define-fun let213 () Int (* let212 let28))
(define-fun let214 () Int fresh_pf16_cmp_bit16)
(define-fun let215 () Int (* let214 let33))
(define-fun let216 () Int fresh_pf15_cmp_bit15)
(define-fun let217 () Int (* let216 let38))
(define-fun let218 () Int fresh_pf14_cmp_bit14)
(define-fun let219 () Int (* let218 let43))
(define-fun let220 () Int fresh_pf13_cmp_bit13)
(define-fun let221 () Int (* let220 let48))
(define-fun let222 () Int fresh_pf12_cmp_bit12)
(define-fun let223 () Int (* let222 let53))
(define-fun let224 () Int fresh_pf11_cmp_bit11)
(define-fun let225 () Int (* let224 let58))
(define-fun let226 () Int fresh_pf10_cmp_bit10)
(define-fun let227 () Int (* let226 let63))
(define-fun let228 () Int fresh_pf9_cmp_bit9)
(define-fun let229 () Int (* let228 let68))
(define-fun let230 () Int fresh_pf8_cmp_bit8)
(define-fun let231 () Int (* let230 let73))
(define-fun let232 () Int fresh_pf7_cmp_bit7)
(define-fun let233 () Int (* let232 let78))
(define-fun let234 () Int fresh_pf6_cmp_bit6)
(define-fun let235 () Int (* let234 let83))
(define-fun let236 () Int fresh_pf5_cmp_bit5)
(define-fun let237 () Int (* let236 let88))
(define-fun let238 () Int fresh_pf4_cmp_bit4)
(define-fun let239 () Int (* let238 let93))
(define-fun let240 () Int fresh_pf3_cmp_bit3)
(define-fun let241 () Int (* let240 let98))
(define-fun let242 () Int fresh_pf2_cmp_bit2)
(define-fun let243 () Int (* let242 let103))
(define-fun let244 () Int fresh_pf1_cmp_bit1)
(define-fun let245 () Int (* let244 let108))
(define-fun let246 () Int fresh_pf0_cmp_bit0)
(define-fun let247 () Int (+ let246 let245 let243 let241 let239 let237 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let204))
(define-fun let248 () Bool (= (mod (- let247 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let206 let206))
(define-fun let250 () Bool (= (mod (- let249 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let208 let208))
(define-fun let252 () Bool (= (mod (- let251 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let210 let210))
(define-fun let254 () Bool (= (mod (- let253 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let212 let212))
(define-fun let256 () Bool (= (mod (- let255 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let214 let214))
(define-fun let258 () Bool (= (mod (- let257 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let216 let216))
(define-fun let260 () Bool (= (mod (- let259 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let218 let218))
(define-fun let262 () Bool (= (mod (- let261 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let220 let220))
(define-fun let264 () Bool (= (mod (- let263 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let222 let222))
(define-fun let266 () Bool (= (mod (- let265 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let224 let224))
(define-fun let268 () Bool (= (mod (- let267 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let226 let226))
(define-fun let270 () Bool (= (mod (- let269 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let228 let228))
(define-fun let272 () Bool (= (mod (- let271 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let230 let230))
(define-fun let274 () Bool (= (mod (- let273 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let232 let232))
(define-fun let276 () Bool (= (mod (- let275 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let234 let234))
(define-fun let278 () Bool (= (mod (- let277 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let236 let236))
(define-fun let280 () Bool (= (mod (- let279 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let238 let238))
(define-fun let282 () Bool (= (mod (- let281 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let240 let240))
(define-fun let284 () Bool (= (mod (- let283 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let242 let242))
(define-fun let286 () Bool (= (mod (- let285 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let244 let244))
(define-fun let288 () Bool (= (mod (- let287 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let246 let246))
(define-fun let290 () Bool (= (mod (- let289 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Bool (and let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let8 let248))
(define-fun let292 () Bool (=> let291 let9))
(define-fun let293 () Bool (not let292))
(define-fun let246!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let289!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let287!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let285!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let240!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let283!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let281!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let279!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let277!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let275!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let273!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let271!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let269!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let267!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let265!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let263!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let261!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let259!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let257!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let255!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let253!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let251!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let249!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let108!p () (Poly Int) (PConst 2))
(define-fun let245!p () (Poly Int) (PMul let244!p let108!p))
(define-fun let103!p () (Poly Int) (PConst 4))
(define-fun let243!p () (Poly Int) (PMul let242!p let103!p))
(define-fun let98!p () (Poly Int) (PConst 8))
(define-fun let241!p () (Poly Int) (PMul let240!p let98!p))
(define-fun let93!p () (Poly Int) (PConst 16))
(define-fun let239!p () (Poly Int) (PMul let238!p let93!p))
(define-fun let88!p () (Poly Int) (PConst 32))
(define-fun let237!p () (Poly Int) (PMul let236!p let88!p))
(define-fun let83!p () (Poly Int) (PConst 64))
(define-fun let235!p () (Poly Int) (PMul let234!p let83!p))
(define-fun let78!p () (Poly Int) (PConst 128))
(define-fun let233!p () (Poly Int) (PMul let232!p let78!p))
(define-fun let73!p () (Poly Int) (PConst 256))
(define-fun let231!p () (Poly Int) (PMul let230!p let73!p))
(define-fun let68!p () (Poly Int) (PConst 512))
(define-fun let229!p () (Poly Int) (PMul let228!p let68!p))
(define-fun let63!p () (Poly Int) (PConst 1024))
(define-fun let227!p () (Poly Int) (PMul let226!p let63!p))
(define-fun let58!p () (Poly Int) (PConst 2048))
(define-fun let225!p () (Poly Int) (PMul let224!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 4096))
(define-fun let223!p () (Poly Int) (PMul let222!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 8192))
(define-fun let221!p () (Poly Int) (PMul let220!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 16384))
(define-fun let219!p () (Poly Int) (PMul let218!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 32768))
(define-fun let217!p () (Poly Int) (PMul let216!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 65536))
(define-fun let215!p () (Poly Int) (PMul let214!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 131072))
(define-fun let213!p () (Poly Int) (PMul let212!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 262144))
(define-fun let211!p () (Poly Int) (PMul let210!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 524288))
(define-fun let209!p () (Poly Int) (PMul let208!p let18!p))
(define-fun let205!p () (Poly Int) (PConst 1048576))
(define-fun let207!p () (Poly Int) (PMul let206!p let205!p))
(define-fun let203!p () (Poly Int) (PConst 2097152))
(define-fun let204!p () (Poly Int) (PMul let3!p let203!p))
(define-fun let247!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let246!p let245!p) let243!p) let241!p) let239!p) let237!p) let235!p) let233!p) let231!p) let229!p) let227!p) let225!p) let223!p) let221!p) let219!p) let217!p) let215!p) let213!p) let211!p) let209!p) let207!p) let204!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let200!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let196!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let197!p () (Poly Int) (PMul let196!p let108!p))
(define-fun let192!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let193!p () (Poly Int) (PMul let192!p let103!p))
(define-fun let188!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let189!p () (Poly Int) (PMul let188!p let98!p))
(define-fun let184!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let185!p () (Poly Int) (PMul let184!p let93!p))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let181!p () (Poly Int) (PMul let180!p let88!p))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let177!p () (Poly Int) (PMul let176!p let83!p))
(define-fun let172!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let173!p () (Poly Int) (PMul let172!p let78!p))
(define-fun let168!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let169!p () (Poly Int) (PMul let168!p let73!p))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let165!p () (Poly Int) (PMul let164!p let68!p))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let161!p () (Poly Int) (PMul let160!p let63!p))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let157!p () (Poly Int) (PMul let156!p let58!p))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let153!p () (Poly Int) (PMul let152!p let53!p))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let149!p () (Poly Int) (PMul let148!p let48!p))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let145!p () (Poly Int) (PMul let144!p let43!p))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let141!p () (Poly Int) (PMul let140!p let38!p))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let137!p () (Poly Int) (PMul let136!p let33!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let133!p () (Poly Int) (PMul let132!p let28!p))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let129!p () (Poly Int) (PMul let128!p let23!p))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let125!p () (Poly Int) (PMul let124!p let18!p))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938580135937))
(define-fun let121!p () (Poly Int) (PMul let120!p let11!p))
(define-fun let201!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let200!p let197!p) let193!p) let189!p) let185!p) let181!p) let177!p) let173!p) let169!p) let165!p) let161!p) let157!p) let153!p) let149!p) let145!p) let141!p) let137!p) let133!p) let129!p) let125!p) let121!p))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let12!p)))
(define-fun let112!p () (Poly Int) (PMul let111!p let108!p))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let12!p)))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_25) let4!p) (PMul (PSub (PConst 1) (PConst sel_25)) let12!p)))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_26) let4!p) (PMul (PSub (PConst 1) (PConst sel_26)) let12!p)))
(define-fun let97!p () (Poly Int) (PMul let96!p let93!p))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_27) let4!p) (PMul (PSub (PConst 1) (PConst sel_27)) let12!p)))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_28) let4!p) (PMul (PSub (PConst 1) (PConst sel_28)) let12!p)))
(define-fun let87!p () (Poly Int) (PMul let86!p let83!p))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_29) let4!p) (PMul (PSub (PConst 1) (PConst sel_29)) let12!p)))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_30) let4!p) (PMul (PSub (PConst 1) (PConst sel_30)) let12!p)))
(define-fun let77!p () (Poly Int) (PMul let76!p let73!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_31) let4!p) (PMul (PSub (PConst 1) (PConst sel_31)) let12!p)))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_32) let4!p) (PMul (PSub (PConst 1) (PConst sel_32)) let12!p)))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_33) let4!p) (PMul (PSub (PConst 1) (PConst sel_33)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_34) let4!p) (PMul (PSub (PConst 1) (PConst sel_34)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_35) let4!p) (PMul (PSub (PConst 1) (PConst sel_35)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_36) let4!p) (PMul (PSub (PConst 1) (PConst sel_36)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_37) let4!p) (PMul (PSub (PConst 1) (PConst sel_37)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_38) let4!p) (PMul (PSub (PConst 1) (PConst sel_38)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_39) let4!p) (PMul (PSub (PConst 1) (PConst sel_39)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_40) let4!p) (PMul (PSub (PConst 1) (PConst sel_40)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_41) let4!p) (PMul (PSub (PConst 1) (PConst sel_41)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_42) let4!p) (PMul (PSub (PConst 1) (PConst sel_42)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let115!p let112!p) let107!p) let102!p) let97!p) let92!p) let87!p) let82!p) let77!p) let72!p) let67!p) let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let117!p () (Poly Int) (PNeg let116!p))
(define-fun let10!p () (Poly Int) (PConst 2097151))
(define-fun let202!p () (Poly Int) (PAdd (PAdd let201!p let117!p) let10!p))
; native part
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 0
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 2
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 4
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 6
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 8
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 10
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 12
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 14
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 16
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 18
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 20
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 22
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 24
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 26
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 28
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 30
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 32
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 34
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 36
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 38
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 40
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 42
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert let290) ; native 44
(assert let288) ; native 45
(assert let286) ; native 46
(assert let284) ; native 47
(assert let282) ; native 48
(assert let280) ; native 49
(assert let278) ; native 50
(assert let276) ; native 51
(assert let274) ; native 52
(assert let272) ; native 53
(assert let270) ; native 54
(assert let268) ; native 55
(assert let266) ; native 56
(assert let264) ; native 57
(assert let262) ; native 58
(assert let260) ; native 59
(assert let258) ; native 60
(assert let256) ; native 61
(assert let254) ; native 62
(assert let252) ; native 63
(assert let250) ; native 64
(assert let8) ; native 65
(assert let248) ; native 66
(assert (not let9)) ; native 67
; selector definitions
(assert (= sel_1 (ite let199 1 0))) ; def sel_1
(assert (= sel_2 (ite let195 1 0))) ; def sel_2
(assert (= sel_3 (ite let191 1 0))) ; def sel_3
(assert (= sel_4 (ite let187 1 0))) ; def sel_4
(assert (= sel_5 (ite let183 1 0))) ; def sel_5
(assert (= sel_6 (ite let179 1 0))) ; def sel_6
(assert (= sel_7 (ite let175 1 0))) ; def sel_7
(assert (= sel_8 (ite let171 1 0))) ; def sel_8
(assert (= sel_9 (ite let167 1 0))) ; def sel_9
(assert (= sel_10 (ite let163 1 0))) ; def sel_10
(assert (= sel_11 (ite let159 1 0))) ; def sel_11
(assert (= sel_12 (ite let155 1 0))) ; def sel_12
(assert (= sel_13 (ite let151 1 0))) ; def sel_13
(assert (= sel_14 (ite let147 1 0))) ; def sel_14
(assert (= sel_15 (ite let143 1 0))) ; def sel_15
(assert (= sel_16 (ite let139 1 0))) ; def sel_16
(assert (= sel_17 (ite let135 1 0))) ; def sel_17
(assert (= sel_18 (ite let131 1 0))) ; def sel_18
(assert (= sel_19 (ite let127 1 0))) ; def sel_19
(assert (= sel_20 (ite let123 1 0))) ; def sel_20
(assert (= sel_21 (ite let119 1 0))) ; def sel_21
(assert (= sel_22 (ite let114 1 0))) ; def sel_22
(assert (= sel_23 (ite let110 1 0))) ; def sel_23
(assert (= sel_24 (ite let105 1 0))) ; def sel_24
(assert (= sel_25 (ite let100 1 0))) ; def sel_25
(assert (= sel_26 (ite let95 1 0))) ; def sel_26
(assert (= sel_27 (ite let90 1 0))) ; def sel_27
(assert (= sel_28 (ite let85 1 0))) ; def sel_28
(assert (= sel_29 (ite let80 1 0))) ; def sel_29
(assert (= sel_30 (ite let75 1 0))) ; def sel_30
(assert (= sel_31 (ite let70 1 0))) ; def sel_31
(assert (= sel_32 (ite let65 1 0))) ; def sel_32
(assert (= sel_33 (ite let60 1 0))) ; def sel_33
(assert (= sel_34 (ite let55 1 0))) ; def sel_34
(assert (= sel_35 (ite let50 1 0))) ; def sel_35
(assert (= sel_36 (ite let45 1 0))) ; def sel_36
(assert (= sel_37 (ite let40 1 0))) ; def sel_37
(assert (= sel_38 (ite let35 1 0))) ; def sel_38
(assert (= sel_39 (ite let30 1 0))) ; def sel_39
(assert (= sel_40 (ite let25 1 0))) ; def sel_40
(assert (= sel_41 (ite let20 1 0))) ; def sel_41
(assert (= sel_42 (ite let15 1 0))) ; def sel_42
; algebraic part
(assert (eqmodP1 let289!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let287!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let285!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let283!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let281!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let279!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let277!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let275!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let273!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let271!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let269!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let267!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let265!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let263!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let261!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let259!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let257!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let255!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let253!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let251!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let249!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let247!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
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
(check-sat)
(exit)
