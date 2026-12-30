; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvule_25.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 27/27/27/27 disj 0/0/0/0 neg 1/0/1/0 other 52/0/52/0; selectors 50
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
(declare-fun b () (_ BitVec 25))
(declare-fun a () (_ BitVec 25))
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
(define-fun let0 () (_ BitVec 25) b)
(define-fun let1 () (_ BitVec 25) a)
(define-fun let2 () Bool (bvule let1 let0))
(define-fun let3 () Int fresh_pf25_cmp_bit25)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 33554432)
(define-fun let11 () Int 0)
(define-fun let12 () Int 16777216)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 24 24) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 8388608)
(define-fun let18 () (_ BitVec 1) ((_ extract 23 23) let1))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 4194304)
(define-fun let22 () (_ BitVec 1) ((_ extract 22 22) let1))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 2097152)
(define-fun let26 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 1048576)
(define-fun let30 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 524288)
(define-fun let34 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 262144)
(define-fun let38 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 131072)
(define-fun let42 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 65536)
(define-fun let46 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 32768)
(define-fun let50 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () Int 16384)
(define-fun let54 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let53 let11))
(define-fun let57 () Int 8192)
(define-fun let58 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let57 let11))
(define-fun let61 () Int 4096)
(define-fun let62 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let61 let11))
(define-fun let65 () Int 2048)
(define-fun let66 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let65 let11))
(define-fun let69 () Int 1024)
(define-fun let70 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let69 let11))
(define-fun let73 () Int 512)
(define-fun let74 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let73 let11))
(define-fun let77 () Int 256)
(define-fun let78 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let79 () Bool (= let78 let13))
(define-fun let80 () Int (ite let79 let77 let11))
(define-fun let81 () Int 128)
(define-fun let82 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let81 let11))
(define-fun let85 () Int 64)
(define-fun let86 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let85 let11))
(define-fun let89 () Int 32)
(define-fun let90 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let91 () Bool (= let90 let13))
(define-fun let92 () Int (ite let91 let89 let11))
(define-fun let93 () Int 16)
(define-fun let94 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let93 let11))
(define-fun let97 () Int 8)
(define-fun let98 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let99 () Bool (= let98 let13))
(define-fun let100 () Int (ite let99 let97 let11))
(define-fun let101 () Int 4)
(define-fun let102 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let103 () Bool (= let102 let13))
(define-fun let104 () Int (ite let103 let101 let11))
(define-fun let105 () Int 2)
(define-fun let106 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let107 () Bool (= let106 let13))
(define-fun let108 () Int (ite let107 let105 let11))
(define-fun let109 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let4 let11))
(define-fun let112 () Int (+ let111 let108 let104 let100 let96 let92 let88 let84 let80 let76 let72 let68 let64 let60 let56 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let113 () Int (- let112))
(define-fun let114 () (_ BitVec 1) ((_ extract 24 24) let0))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let12 let11))
(define-fun let117 () (_ BitVec 1) ((_ extract 23 23) let0))
(define-fun let118 () Bool (= let117 let13))
(define-fun let119 () Int (ite let118 let17 let11))
(define-fun let120 () (_ BitVec 1) ((_ extract 22 22) let0))
(define-fun let121 () Bool (= let120 let13))
(define-fun let122 () Int (ite let121 let21 let11))
(define-fun let123 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let124 () Bool (= let123 let13))
(define-fun let125 () Int (ite let124 let25 let11))
(define-fun let126 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let127 () Bool (= let126 let13))
(define-fun let128 () Int (ite let127 let29 let11))
(define-fun let129 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let130 () Bool (= let129 let13))
(define-fun let131 () Int (ite let130 let33 let11))
(define-fun let132 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let133 () Bool (= let132 let13))
(define-fun let134 () Int (ite let133 let37 let11))
(define-fun let135 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let136 () Bool (= let135 let13))
(define-fun let137 () Int (ite let136 let41 let11))
(define-fun let138 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let139 () Bool (= let138 let13))
(define-fun let140 () Int (ite let139 let45 let11))
(define-fun let141 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let142 () Bool (= let141 let13))
(define-fun let143 () Int (ite let142 let49 let11))
(define-fun let144 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let145 () Bool (= let144 let13))
(define-fun let146 () Int (ite let145 let53 let11))
(define-fun let147 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let148 () Bool (= let147 let13))
(define-fun let149 () Int (ite let148 let57 let11))
(define-fun let150 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let151 () Bool (= let150 let13))
(define-fun let152 () Int (ite let151 let61 let11))
(define-fun let153 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let154 () Bool (= let153 let13))
(define-fun let155 () Int (ite let154 let65 let11))
(define-fun let156 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let157 () Bool (= let156 let13))
(define-fun let158 () Int (ite let157 let69 let11))
(define-fun let159 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let160 () Bool (= let159 let13))
(define-fun let161 () Int (ite let160 let73 let11))
(define-fun let162 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let163 () Bool (= let162 let13))
(define-fun let164 () Int (ite let163 let77 let11))
(define-fun let165 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let166 () Bool (= let165 let13))
(define-fun let167 () Int (ite let166 let81 let11))
(define-fun let168 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let169 () Bool (= let168 let13))
(define-fun let170 () Int (ite let169 let85 let11))
(define-fun let171 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let172 () Bool (= let171 let13))
(define-fun let173 () Int (ite let172 let89 let11))
(define-fun let174 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let175 () Bool (= let174 let13))
(define-fun let176 () Int (ite let175 let93 let11))
(define-fun let177 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let178 () Bool (= let177 let13))
(define-fun let179 () Int (ite let178 let97 let11))
(define-fun let180 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let181 () Bool (= let180 let13))
(define-fun let182 () Int (ite let181 let101 let11))
(define-fun let183 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let184 () Bool (= let183 let13))
(define-fun let185 () Int (ite let184 let105 let11))
(define-fun let186 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let187 () Bool (= let186 let13))
(define-fun let188 () Int (ite let187 let4 let11))
(define-fun let189 () Int (+ let188 let185 let182 let179 let176 let173 let170 let167 let164 let161 let158 let155 let152 let149 let146 let143 let140 let137 let134 let131 let128 let125 let122 let119 let116))
(define-fun let190 () Int (+ let189 let113 let10))
(define-fun let191 () Int (* let3 let10))
(define-fun let192 () Int fresh_pf24_cmp_bit24)
(define-fun let193 () Int (* let192 let12))
(define-fun let194 () Int fresh_pf23_cmp_bit23)
(define-fun let195 () Int (* let194 let17))
(define-fun let196 () Int fresh_pf22_cmp_bit22)
(define-fun let197 () Int (* let196 let21))
(define-fun let198 () Int fresh_pf21_cmp_bit21)
(define-fun let199 () Int (* let198 let25))
(define-fun let200 () Int fresh_pf20_cmp_bit20)
(define-fun let201 () Int (* let200 let29))
(define-fun let202 () Int fresh_pf19_cmp_bit19)
(define-fun let203 () Int (* let202 let33))
(define-fun let204 () Int fresh_pf18_cmp_bit18)
(define-fun let205 () Int (* let204 let37))
(define-fun let206 () Int fresh_pf17_cmp_bit17)
(define-fun let207 () Int (* let206 let41))
(define-fun let208 () Int fresh_pf16_cmp_bit16)
(define-fun let209 () Int (* let208 let45))
(define-fun let210 () Int fresh_pf15_cmp_bit15)
(define-fun let211 () Int (* let210 let49))
(define-fun let212 () Int fresh_pf14_cmp_bit14)
(define-fun let213 () Int (* let212 let53))
(define-fun let214 () Int fresh_pf13_cmp_bit13)
(define-fun let215 () Int (* let214 let57))
(define-fun let216 () Int fresh_pf12_cmp_bit12)
(define-fun let217 () Int (* let216 let61))
(define-fun let218 () Int fresh_pf11_cmp_bit11)
(define-fun let219 () Int (* let218 let65))
(define-fun let220 () Int fresh_pf10_cmp_bit10)
(define-fun let221 () Int (* let220 let69))
(define-fun let222 () Int fresh_pf9_cmp_bit9)
(define-fun let223 () Int (* let222 let73))
(define-fun let224 () Int fresh_pf8_cmp_bit8)
(define-fun let225 () Int (* let224 let77))
(define-fun let226 () Int fresh_pf7_cmp_bit7)
(define-fun let227 () Int (* let226 let81))
(define-fun let228 () Int fresh_pf6_cmp_bit6)
(define-fun let229 () Int (* let228 let85))
(define-fun let230 () Int fresh_pf5_cmp_bit5)
(define-fun let231 () Int (* let230 let89))
(define-fun let232 () Int fresh_pf4_cmp_bit4)
(define-fun let233 () Int (* let232 let93))
(define-fun let234 () Int fresh_pf3_cmp_bit3)
(define-fun let235 () Int (* let234 let97))
(define-fun let236 () Int fresh_pf2_cmp_bit2)
(define-fun let237 () Int (* let236 let101))
(define-fun let238 () Int fresh_pf1_cmp_bit1)
(define-fun let239 () Int (* let238 let105))
(define-fun let240 () Int fresh_pf0_cmp_bit0)
(define-fun let241 () Int (+ let240 let239 let237 let235 let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191))
(define-fun let242 () Bool (= (mod (- let241 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let192 let192))
(define-fun let244 () Bool (= (mod (- let243 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let194 let194))
(define-fun let246 () Bool (= (mod (- let245 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let196 let196))
(define-fun let248 () Bool (= (mod (- let247 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let198 let198))
(define-fun let250 () Bool (= (mod (- let249 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let200 let200))
(define-fun let252 () Bool (= (mod (- let251 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let202 let202))
(define-fun let254 () Bool (= (mod (- let253 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let204 let204))
(define-fun let256 () Bool (= (mod (- let255 let204) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let206 let206))
(define-fun let258 () Bool (= (mod (- let257 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let208 let208))
(define-fun let260 () Bool (= (mod (- let259 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let210 let210))
(define-fun let262 () Bool (= (mod (- let261 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let212 let212))
(define-fun let264 () Bool (= (mod (- let263 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let214 let214))
(define-fun let266 () Bool (= (mod (- let265 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let216 let216))
(define-fun let268 () Bool (= (mod (- let267 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let218 let218))
(define-fun let270 () Bool (= (mod (- let269 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let220 let220))
(define-fun let272 () Bool (= (mod (- let271 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let222 let222))
(define-fun let274 () Bool (= (mod (- let273 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let224 let224))
(define-fun let276 () Bool (= (mod (- let275 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let226 let226))
(define-fun let278 () Bool (= (mod (- let277 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let228 let228))
(define-fun let280 () Bool (= (mod (- let279 let228) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let230 let230))
(define-fun let282 () Bool (= (mod (- let281 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let232 let232))
(define-fun let284 () Bool (= (mod (- let283 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let234 let234))
(define-fun let286 () Bool (= (mod (- let285 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let236 let236))
(define-fun let288 () Bool (= (mod (- let287 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let238 let238))
(define-fun let290 () Bool (= (mod (- let289 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let240 let240))
(define-fun let292 () Bool (= (mod (- let291 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Bool (and let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244 let8 let242))
(define-fun let294 () Bool (=> let293 let9))
(define-fun let295 () Bool (not let294))
(define-fun let240!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let291!p () (Poly Int) (PMul let240!p let240!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let289!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let287!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let234!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let285!p () (Poly Int) (PMul let234!p let234!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let283!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let230!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let281!p () (Poly Int) (PMul let230!p let230!p))
(define-fun let228!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let279!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let277!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let275!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let273!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let271!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let269!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let267!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let265!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let263!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let210!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let261!p () (Poly Int) (PMul let210!p let210!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let259!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let257!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let204!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let255!p () (Poly Int) (PMul let204!p let204!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let253!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let200!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let251!p () (Poly Int) (PMul let200!p let200!p))
(define-fun let198!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let249!p () (Poly Int) (PMul let198!p let198!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf22_cmp_bit22))
(define-fun let247!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf23_cmp_bit23))
(define-fun let245!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf24_cmp_bit24))
(define-fun let243!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf25_cmp_bit25))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let105!p () (Poly Int) (PConst 2))
(define-fun let239!p () (Poly Int) (PMul let238!p let105!p))
(define-fun let101!p () (Poly Int) (PConst 4))
(define-fun let237!p () (Poly Int) (PMul let236!p let101!p))
(define-fun let97!p () (Poly Int) (PConst 8))
(define-fun let235!p () (Poly Int) (PMul let234!p let97!p))
(define-fun let93!p () (Poly Int) (PConst 16))
(define-fun let233!p () (Poly Int) (PMul let232!p let93!p))
(define-fun let89!p () (Poly Int) (PConst 32))
(define-fun let231!p () (Poly Int) (PMul let230!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 64))
(define-fun let229!p () (Poly Int) (PMul let228!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 128))
(define-fun let227!p () (Poly Int) (PMul let226!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 256))
(define-fun let225!p () (Poly Int) (PMul let224!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 512))
(define-fun let223!p () (Poly Int) (PMul let222!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 1024))
(define-fun let221!p () (Poly Int) (PMul let220!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 2048))
(define-fun let219!p () (Poly Int) (PMul let218!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 4096))
(define-fun let217!p () (Poly Int) (PMul let216!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 8192))
(define-fun let215!p () (Poly Int) (PMul let214!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 16384))
(define-fun let213!p () (Poly Int) (PMul let212!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 32768))
(define-fun let211!p () (Poly Int) (PMul let210!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 65536))
(define-fun let209!p () (Poly Int) (PMul let208!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 131072))
(define-fun let207!p () (Poly Int) (PMul let206!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 262144))
(define-fun let205!p () (Poly Int) (PMul let204!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 524288))
(define-fun let203!p () (Poly Int) (PMul let202!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 1048576))
(define-fun let201!p () (Poly Int) (PMul let200!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 2097152))
(define-fun let199!p () (Poly Int) (PMul let198!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 4194304))
(define-fun let197!p () (Poly Int) (PMul let196!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 8388608))
(define-fun let195!p () (Poly Int) (PMul let194!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 16777216))
(define-fun let193!p () (Poly Int) (PMul let192!p let12!p))
(define-fun let10!p () (Poly Int) (PConst 33554432))
(define-fun let191!p () (Poly Int) (PMul let3!p let10!p))
(define-fun let241!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let240!p let239!p) let237!p) let235!p) let233!p) let231!p) let229!p) let227!p) let225!p) let223!p) let221!p) let219!p) let217!p) let215!p) let213!p) let211!p) let209!p) let207!p) let205!p) let203!p) let201!p) let199!p) let197!p) let195!p) let193!p) let191!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let188!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_2) let105!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let182!p () (Poly Int) (PAdd (PMul (PConst sel_3) let101!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let179!p () (Poly Int) (PAdd (PMul (PConst sel_4) let97!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_5) let93!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_6) let89!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_7) let85!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_8) let81!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_9) let77!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_10) let73!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_11) let69!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_12) let65!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_13) let61!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_14) let57!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_15) let53!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_16) let49!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_17) let45!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_18) let41!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_19) let37!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_20) let33!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_21) let29!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_22) let25!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_23) let21!p) (PMul (PSub (PConst 1) (PConst sel_23)) let11!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_24) let17!p) (PMul (PSub (PConst 1) (PConst sel_24)) let11!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_25) let12!p) (PMul (PSub (PConst 1) (PConst sel_25)) let11!p)))
(define-fun let189!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let188!p let185!p) let182!p) let179!p) let176!p) let173!p) let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p) let137!p) let134!p) let131!p) let128!p) let125!p) let122!p) let119!p) let116!p))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_26) let4!p) (PMul (PSub (PConst 1) (PConst sel_26)) let11!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_27) let105!p) (PMul (PSub (PConst 1) (PConst sel_27)) let11!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_28) let101!p) (PMul (PSub (PConst 1) (PConst sel_28)) let11!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_29) let97!p) (PMul (PSub (PConst 1) (PConst sel_29)) let11!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_30) let93!p) (PMul (PSub (PConst 1) (PConst sel_30)) let11!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_31) let89!p) (PMul (PSub (PConst 1) (PConst sel_31)) let11!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_32) let85!p) (PMul (PSub (PConst 1) (PConst sel_32)) let11!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_33) let81!p) (PMul (PSub (PConst 1) (PConst sel_33)) let11!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_34) let77!p) (PMul (PSub (PConst 1) (PConst sel_34)) let11!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_35) let73!p) (PMul (PSub (PConst 1) (PConst sel_35)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_36) let69!p) (PMul (PSub (PConst 1) (PConst sel_36)) let11!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_37) let65!p) (PMul (PSub (PConst 1) (PConst sel_37)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_38) let61!p) (PMul (PSub (PConst 1) (PConst sel_38)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_39) let57!p) (PMul (PSub (PConst 1) (PConst sel_39)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_40) let53!p) (PMul (PSub (PConst 1) (PConst sel_40)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_41) let49!p) (PMul (PSub (PConst 1) (PConst sel_41)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_42) let45!p) (PMul (PSub (PConst 1) (PConst sel_42)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_43) let41!p) (PMul (PSub (PConst 1) (PConst sel_43)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_44) let37!p) (PMul (PSub (PConst 1) (PConst sel_44)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_45) let33!p) (PMul (PSub (PConst 1) (PConst sel_45)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_46) let29!p) (PMul (PSub (PConst 1) (PConst sel_46)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_47) let25!p) (PMul (PSub (PConst 1) (PConst sel_47)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_48) let21!p) (PMul (PSub (PConst 1) (PConst sel_48)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_49) let17!p) (PMul (PSub (PConst 1) (PConst sel_49)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_50) let12!p) (PMul (PSub (PConst 1) (PConst sel_50)) let11!p)))
(define-fun let112!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let111!p let108!p) let104!p) let100!p) let96!p) let92!p) let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p) let56!p) let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let190!p () (Poly Int) (PAdd (PAdd let189!p let113!p) let10!p))
; native part
(assert (>= fresh_pf25_cmp_bit25 0)) ; native 0
(assert (< fresh_pf25_cmp_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf24_cmp_bit24 0)) ; native 2
(assert (< fresh_pf24_cmp_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf23_cmp_bit23 0)) ; native 4
(assert (< fresh_pf23_cmp_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf22_cmp_bit22 0)) ; native 6
(assert (< fresh_pf22_cmp_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 8
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 10
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 12
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 14
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 16
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 18
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 20
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 22
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 24
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 26
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 28
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 30
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 32
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 34
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 36
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 38
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 40
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 42
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 44
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 46
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 48
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 50
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert let292) ; native 52
(assert let290) ; native 53
(assert let288) ; native 54
(assert let286) ; native 55
(assert let284) ; native 56
(assert let282) ; native 57
(assert let280) ; native 58
(assert let278) ; native 59
(assert let276) ; native 60
(assert let274) ; native 61
(assert let272) ; native 62
(assert let270) ; native 63
(assert let268) ; native 64
(assert let266) ; native 65
(assert let264) ; native 66
(assert let262) ; native 67
(assert let260) ; native 68
(assert let258) ; native 69
(assert let256) ; native 70
(assert let254) ; native 71
(assert let252) ; native 72
(assert let250) ; native 73
(assert let248) ; native 74
(assert let246) ; native 75
(assert let244) ; native 76
(assert let8) ; native 77
(assert let242) ; native 78
(assert (not let9)) ; native 79
; selector definitions
(assert (= sel_1 (ite let187 1 0))) ; def sel_1
(assert (= sel_2 (ite let184 1 0))) ; def sel_2
(assert (= sel_3 (ite let181 1 0))) ; def sel_3
(assert (= sel_4 (ite let178 1 0))) ; def sel_4
(assert (= sel_5 (ite let175 1 0))) ; def sel_5
(assert (= sel_6 (ite let172 1 0))) ; def sel_6
(assert (= sel_7 (ite let169 1 0))) ; def sel_7
(assert (= sel_8 (ite let166 1 0))) ; def sel_8
(assert (= sel_9 (ite let163 1 0))) ; def sel_9
(assert (= sel_10 (ite let160 1 0))) ; def sel_10
(assert (= sel_11 (ite let157 1 0))) ; def sel_11
(assert (= sel_12 (ite let154 1 0))) ; def sel_12
(assert (= sel_13 (ite let151 1 0))) ; def sel_13
(assert (= sel_14 (ite let148 1 0))) ; def sel_14
(assert (= sel_15 (ite let145 1 0))) ; def sel_15
(assert (= sel_16 (ite let142 1 0))) ; def sel_16
(assert (= sel_17 (ite let139 1 0))) ; def sel_17
(assert (= sel_18 (ite let136 1 0))) ; def sel_18
(assert (= sel_19 (ite let133 1 0))) ; def sel_19
(assert (= sel_20 (ite let130 1 0))) ; def sel_20
(assert (= sel_21 (ite let127 1 0))) ; def sel_21
(assert (= sel_22 (ite let124 1 0))) ; def sel_22
(assert (= sel_23 (ite let121 1 0))) ; def sel_23
(assert (= sel_24 (ite let118 1 0))) ; def sel_24
(assert (= sel_25 (ite let115 1 0))) ; def sel_25
(assert (= sel_26 (ite let110 1 0))) ; def sel_26
(assert (= sel_27 (ite let107 1 0))) ; def sel_27
(assert (= sel_28 (ite let103 1 0))) ; def sel_28
(assert (= sel_29 (ite let99 1 0))) ; def sel_29
(assert (= sel_30 (ite let95 1 0))) ; def sel_30
(assert (= sel_31 (ite let91 1 0))) ; def sel_31
(assert (= sel_32 (ite let87 1 0))) ; def sel_32
(assert (= sel_33 (ite let83 1 0))) ; def sel_33
(assert (= sel_34 (ite let79 1 0))) ; def sel_34
(assert (= sel_35 (ite let75 1 0))) ; def sel_35
(assert (= sel_36 (ite let71 1 0))) ; def sel_36
(assert (= sel_37 (ite let67 1 0))) ; def sel_37
(assert (= sel_38 (ite let63 1 0))) ; def sel_38
(assert (= sel_39 (ite let59 1 0))) ; def sel_39
(assert (= sel_40 (ite let55 1 0))) ; def sel_40
(assert (= sel_41 (ite let51 1 0))) ; def sel_41
(assert (= sel_42 (ite let47 1 0))) ; def sel_42
(assert (= sel_43 (ite let43 1 0))) ; def sel_43
(assert (= sel_44 (ite let39 1 0))) ; def sel_44
(assert (= sel_45 (ite let35 1 0))) ; def sel_45
(assert (= sel_46 (ite let31 1 0))) ; def sel_46
(assert (= sel_47 (ite let27 1 0))) ; def sel_47
(assert (= sel_48 (ite let23 1 0))) ; def sel_48
(assert (= sel_49 (ite let19 1 0))) ; def sel_49
(assert (= sel_50 (ite let15 1 0))) ; def sel_50
; algebraic part
(assert (eqmodP1 let291!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let289!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let287!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let285!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let283!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let281!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let279!p let228!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let277!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let275!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let273!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let271!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let269!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let267!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let265!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let263!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let261!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let259!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let257!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let255!p let204!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let253!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let251!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let249!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let247!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let245!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let243!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let241!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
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
(check-sat)
(exit)
