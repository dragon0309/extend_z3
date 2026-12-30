; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvshl_16.smt2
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
(declare-fun fresh_pf17_shift_bit15 () Int)
(declare-fun b () (_ BitVec 16))
(declare-fun a () (_ BitVec 16))
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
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
(define-fun let0 () Int fresh_pf17_shift_bit15)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 16) b)
(define-fun let5 () (_ BitVec 16) a)
(define-fun let6 () (_ BitVec 16) (bvshl let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf16_shift_bit14)
(define-fun let12 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf15_shift_bit13)
(define-fun let17 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf14_shift_bit12)
(define-fun let22 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf13_shift_bit11)
(define-fun let27 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf12_shift_bit10)
(define-fun let32 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf11_shift_bit9)
(define-fun let37 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf10_shift_bit8)
(define-fun let42 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf9_shift_bit7)
(define-fun let47 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf8_shift_bit6)
(define-fun let52 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf7_shift_bit5)
(define-fun let57 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf6_shift_bit4)
(define-fun let62 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf5_shift_bit3)
(define-fun let67 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf4_shift_bit2)
(define-fun let72 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf3_shift_bit1)
(define-fun let77 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf2_shift_bit0)
(define-fun let82 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (and let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let87 () Int 32768)
(define-fun let88 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let87 let1))
(define-fun let91 () Int 16384)
(define-fun let92 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let91 let1))
(define-fun let95 () Int 8192)
(define-fun let96 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let97 () Bool (= let96 let3))
(define-fun let98 () Int (ite let97 let95 let1))
(define-fun let99 () Int 4096)
(define-fun let100 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let99 let1))
(define-fun let103 () Int 2048)
(define-fun let104 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let105 () Bool (= let104 let3))
(define-fun let106 () Int (ite let105 let103 let1))
(define-fun let107 () Int 1024)
(define-fun let108 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let107 let1))
(define-fun let111 () Int 512)
(define-fun let112 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let111 let1))
(define-fun let115 () Int 256)
(define-fun let116 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let117 () Bool (= let116 let3))
(define-fun let118 () Int (ite let117 let115 let1))
(define-fun let119 () Int 128)
(define-fun let120 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let119 let1))
(define-fun let123 () Int 64)
(define-fun let124 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let123 let1))
(define-fun let127 () Int 32)
(define-fun let128 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let129 () Bool (= let128 let3))
(define-fun let130 () Int (ite let129 let127 let1))
(define-fun let131 () Int 16)
(define-fun let132 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let133 () Bool (= let132 let3))
(define-fun let134 () Int (ite let133 let131 let1))
(define-fun let135 () Int 8)
(define-fun let136 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let137 () Bool (= let136 let3))
(define-fun let138 () Int (ite let137 let135 let1))
(define-fun let139 () Int 4)
(define-fun let140 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let141 () Bool (= let140 let3))
(define-fun let142 () Int (ite let141 let139 let1))
(define-fun let143 () Int 2)
(define-fun let144 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let143 let1))
(define-fun let147 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let2 let1))
(define-fun let150 () Int (+ let149 let146 let142 let138 let134 let130 let126 let122 let118 let114 let110 let106 let102 let98 let94 let90))
(define-fun let151 () Int (- let150))
(define-fun let152 () Int (* let150 let143))
(define-fun let153 () Int (+ let152 let151))
(define-fun let154 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let2 let1))
(define-fun let157 () Int (* let156 let153))
(define-fun let158 () Int (+ let157 let150))
(define-fun let159 () Int (- let158))
(define-fun let160 () Int (* let158 let139))
(define-fun let161 () Int (+ let160 let159))
(define-fun let162 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let2 let1))
(define-fun let165 () Int (* let164 let161))
(define-fun let166 () Int (+ let165 let158))
(define-fun let167 () Int (- let166))
(define-fun let168 () Int (* let166 let131))
(define-fun let169 () Int (+ let168 let167))
(define-fun let170 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let171 () Bool (= let170 let3))
(define-fun let172 () Int (ite let171 let2 let1))
(define-fun let173 () Int (* let172 let169))
(define-fun let174 () Int (+ let173 let166))
(define-fun let175 () Int (- let174))
(define-fun let176 () Int (* let174 let115))
(define-fun let177 () Int (+ let176 let175))
(define-fun let178 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let2 let1))
(define-fun let181 () Int (* let180 let177))
(define-fun let182 () Int (+ let181 let174))
(define-fun let183 () Int (- let182))
(define-fun let184 () Int fresh_pf1_is_zero)
(define-fun let185 () Int (- let184))
(define-fun let186 () Int (+ let185 let2))
(define-fun let187 () Int (* let186 let183))
(define-fun let188 () Int (+ let187 let182))
(define-fun let189 () Int 1073741824)
(define-fun let190 () Int fresh_pf32_shift_bit30)
(define-fun let191 () Int (* let190 let189))
(define-fun let192 () Int 536870912)
(define-fun let193 () Int fresh_pf31_shift_bit29)
(define-fun let194 () Int (* let193 let192))
(define-fun let195 () Int 268435456)
(define-fun let196 () Int fresh_pf30_shift_bit28)
(define-fun let197 () Int (* let196 let195))
(define-fun let198 () Int 134217728)
(define-fun let199 () Int fresh_pf29_shift_bit27)
(define-fun let200 () Int (* let199 let198))
(define-fun let201 () Int 67108864)
(define-fun let202 () Int fresh_pf28_shift_bit26)
(define-fun let203 () Int (* let202 let201))
(define-fun let204 () Int 33554432)
(define-fun let205 () Int fresh_pf27_shift_bit25)
(define-fun let206 () Int (* let205 let204))
(define-fun let207 () Int 16777216)
(define-fun let208 () Int fresh_pf26_shift_bit24)
(define-fun let209 () Int (* let208 let207))
(define-fun let210 () Int 8388608)
(define-fun let211 () Int fresh_pf25_shift_bit23)
(define-fun let212 () Int (* let211 let210))
(define-fun let213 () Int 4194304)
(define-fun let214 () Int fresh_pf24_shift_bit22)
(define-fun let215 () Int (* let214 let213))
(define-fun let216 () Int 2097152)
(define-fun let217 () Int fresh_pf23_shift_bit21)
(define-fun let218 () Int (* let217 let216))
(define-fun let219 () Int 1048576)
(define-fun let220 () Int fresh_pf22_shift_bit20)
(define-fun let221 () Int (* let220 let219))
(define-fun let222 () Int 524288)
(define-fun let223 () Int fresh_pf21_shift_bit19)
(define-fun let224 () Int (* let223 let222))
(define-fun let225 () Int 262144)
(define-fun let226 () Int fresh_pf20_shift_bit18)
(define-fun let227 () Int (* let226 let225))
(define-fun let228 () Int 131072)
(define-fun let229 () Int fresh_pf19_shift_bit17)
(define-fun let230 () Int (* let229 let228))
(define-fun let231 () Int 65536)
(define-fun let232 () Int fresh_pf18_shift_bit16)
(define-fun let233 () Int (* let232 let231))
(define-fun let234 () Int (* let0 let87))
(define-fun let235 () Int (* let11 let91))
(define-fun let236 () Int (* let16 let95))
(define-fun let237 () Int (* let21 let99))
(define-fun let238 () Int (* let26 let103))
(define-fun let239 () Int (* let31 let107))
(define-fun let240 () Int (* let36 let111))
(define-fun let241 () Int (* let41 let115))
(define-fun let242 () Int (* let46 let119))
(define-fun let243 () Int (* let51 let123))
(define-fun let244 () Int (* let56 let127))
(define-fun let245 () Int (* let61 let131))
(define-fun let246 () Int (* let66 let135))
(define-fun let247 () Int (* let71 let139))
(define-fun let248 () Int (* let76 let143))
(define-fun let249 () Int (+ let81 let248 let247 let246 let245 let244 let243 let242 let241 let240 let239 let238 let237 let236 let235 let234 let233 let230 let227 let224 let221 let218 let215 let212 let209 let206 let203 let200 let197 let194 let191))
(define-fun let250 () Bool (= (mod (- let249 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let190 let190))
(define-fun let252 () Bool (= (mod (- let251 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let193 let193))
(define-fun let254 () Bool (= (mod (- let253 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let196 let196))
(define-fun let256 () Bool (= (mod (- let255 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let199 let199))
(define-fun let258 () Bool (= (mod (- let257 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let202 let202))
(define-fun let260 () Bool (= (mod (- let259 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let205 let205))
(define-fun let262 () Bool (= (mod (- let261 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let208 let208))
(define-fun let264 () Bool (= (mod (- let263 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let211 let211))
(define-fun let266 () Bool (= (mod (- let265 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let214 let214))
(define-fun let268 () Bool (= (mod (- let267 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let217 let217))
(define-fun let270 () Bool (= (mod (- let269 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let220 let220))
(define-fun let272 () Bool (= (mod (- let271 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let223 let223))
(define-fun let274 () Bool (= (mod (- let273 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let226 let226))
(define-fun let276 () Bool (= (mod (- let275 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let229 let229))
(define-fun let278 () Bool (= (mod (- let277 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let232 let232))
(define-fun let280 () Bool (= (mod (- let279 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let0 let0))
(define-fun let282 () Bool (= (mod (- let281 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let11 let11))
(define-fun let284 () Bool (= (mod (- let283 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let16 let16))
(define-fun let286 () Bool (= (mod (- let285 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let21 let21))
(define-fun let288 () Bool (= (mod (- let287 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let26 let26))
(define-fun let290 () Bool (= (mod (- let289 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let31 let31))
(define-fun let292 () Bool (= (mod (- let291 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let36 let36))
(define-fun let294 () Bool (= (mod (- let293 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let41 let41))
(define-fun let296 () Bool (= (mod (- let295 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let46 let46))
(define-fun let298 () Bool (= (mod (- let297 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let51 let51))
(define-fun let300 () Bool (= (mod (- let299 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let56 let56))
(define-fun let302 () Bool (= (mod (- let301 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let61 let61))
(define-fun let304 () Bool (= (mod (- let303 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Int (* let66 let66))
(define-fun let306 () Bool (= (mod (- let305 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let71 let71))
(define-fun let308 () Bool (= (mod (- let307 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let76 let76))
(define-fun let310 () Bool (= (mod (- let309 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let81 let81))
(define-fun let312 () Bool (= (mod (- let311 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let314 () Bool (= let313 let3))
(define-fun let315 () Int (ite let314 let2 let1))
(define-fun let316 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let317 () Bool (= let316 let3))
(define-fun let318 () Int (ite let317 let2 let1))
(define-fun let319 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let320 () Bool (= let319 let3))
(define-fun let321 () Int (ite let320 let2 let1))
(define-fun let322 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let323 () Bool (= let322 let3))
(define-fun let324 () Int (ite let323 let2 let1))
(define-fun let325 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let326 () Bool (= let325 let3))
(define-fun let327 () Int (ite let326 let2 let1))
(define-fun let328 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let329 () Bool (= let328 let3))
(define-fun let330 () Int (ite let329 let2 let1))
(define-fun let331 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let332 () Bool (= let331 let3))
(define-fun let333 () Int (ite let332 let2 let1))
(define-fun let334 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let335 () Bool (= let334 let3))
(define-fun let336 () Int (ite let335 let2 let1))
(define-fun let337 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let338 () Bool (= let337 let3))
(define-fun let339 () Int (ite let338 let2 let1))
(define-fun let340 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let341 () Bool (= let340 let3))
(define-fun let342 () Int (ite let341 let2 let1))
(define-fun let343 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let344 () Bool (= let343 let3))
(define-fun let345 () Int (ite let344 let2 let1))
(define-fun let346 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let347 () Bool (= let346 let3))
(define-fun let348 () Int (ite let347 let2 let1))
(define-fun let349 () Int (+ let348 let345 let342 let339 let336 let333 let330 let327 let324 let321 let318 let315))
(define-fun let350 () Int (* let184 let349))
(define-fun let351 () Bool (= (mod (- let350 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let352 () Int fresh_pf0_is_zero_inv)
(define-fun let353 () Int (* let352 let349))
(define-fun let354 () Bool (= (mod (- let353 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () Bool (and let354 let351 let312 let310 let308 let306 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250))
(define-fun let356 () Bool (=> let355 let86))
(define-fun let357 () Bool (not let356))
(define-fun let352!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let348!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let345!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let342!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let339!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let336!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let333!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let330!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let327!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let324!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let321!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let318!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let315!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let349!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let348!p let345!p) let342!p) let339!p) let336!p) let333!p) let330!p) let327!p) let324!p) let321!p) let318!p) let315!p))
(define-fun let353!p () (Poly Int) (PMul let352!p let349!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let185!p () (Poly Int) (PNeg let184!p))
(define-fun let186!p () (Poly Int) (PAdd let185!p let2!p))
(define-fun let350!p () (Poly Int) (PMul let184!p let349!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let311!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let309!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let307!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let305!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let303!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let301!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let299!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let297!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let295!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let293!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let291!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let289!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let287!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let285!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let283!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let281!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let279!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let229!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let277!p () (Poly Int) (PMul let229!p let229!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let275!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let223!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let273!p () (Poly Int) (PMul let223!p let223!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let271!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let217!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let269!p () (Poly Int) (PMul let217!p let217!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let267!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let211!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let265!p () (Poly Int) (PMul let211!p let211!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let263!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let205!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let261!p () (Poly Int) (PMul let205!p let205!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let259!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let257!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let255!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf31_shift_bit29))
(define-fun let253!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf32_shift_bit30))
(define-fun let251!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let143!p () (Poly Int) (PConst 2))
(define-fun let248!p () (Poly Int) (PMul let76!p let143!p))
(define-fun let139!p () (Poly Int) (PConst 4))
(define-fun let247!p () (Poly Int) (PMul let71!p let139!p))
(define-fun let135!p () (Poly Int) (PConst 8))
(define-fun let246!p () (Poly Int) (PMul let66!p let135!p))
(define-fun let131!p () (Poly Int) (PConst 16))
(define-fun let245!p () (Poly Int) (PMul let61!p let131!p))
(define-fun let127!p () (Poly Int) (PConst 32))
(define-fun let244!p () (Poly Int) (PMul let56!p let127!p))
(define-fun let123!p () (Poly Int) (PConst 64))
(define-fun let243!p () (Poly Int) (PMul let51!p let123!p))
(define-fun let119!p () (Poly Int) (PConst 128))
(define-fun let242!p () (Poly Int) (PMul let46!p let119!p))
(define-fun let115!p () (Poly Int) (PConst 256))
(define-fun let241!p () (Poly Int) (PMul let41!p let115!p))
(define-fun let111!p () (Poly Int) (PConst 512))
(define-fun let240!p () (Poly Int) (PMul let36!p let111!p))
(define-fun let107!p () (Poly Int) (PConst 1024))
(define-fun let239!p () (Poly Int) (PMul let31!p let107!p))
(define-fun let103!p () (Poly Int) (PConst 2048))
(define-fun let238!p () (Poly Int) (PMul let26!p let103!p))
(define-fun let99!p () (Poly Int) (PConst 4096))
(define-fun let237!p () (Poly Int) (PMul let21!p let99!p))
(define-fun let95!p () (Poly Int) (PConst 8192))
(define-fun let236!p () (Poly Int) (PMul let16!p let95!p))
(define-fun let91!p () (Poly Int) (PConst 16384))
(define-fun let235!p () (Poly Int) (PMul let11!p let91!p))
(define-fun let87!p () (Poly Int) (PConst 32768))
(define-fun let234!p () (Poly Int) (PMul let0!p let87!p))
(define-fun let231!p () (Poly Int) (PConst 65536))
(define-fun let233!p () (Poly Int) (PMul let232!p let231!p))
(define-fun let228!p () (Poly Int) (PConst 131072))
(define-fun let230!p () (Poly Int) (PMul let229!p let228!p))
(define-fun let225!p () (Poly Int) (PConst 262144))
(define-fun let227!p () (Poly Int) (PMul let226!p let225!p))
(define-fun let222!p () (Poly Int) (PConst 524288))
(define-fun let224!p () (Poly Int) (PMul let223!p let222!p))
(define-fun let219!p () (Poly Int) (PConst 1048576))
(define-fun let221!p () (Poly Int) (PMul let220!p let219!p))
(define-fun let216!p () (Poly Int) (PConst 2097152))
(define-fun let218!p () (Poly Int) (PMul let217!p let216!p))
(define-fun let213!p () (Poly Int) (PConst 4194304))
(define-fun let215!p () (Poly Int) (PMul let214!p let213!p))
(define-fun let210!p () (Poly Int) (PConst 8388608))
(define-fun let212!p () (Poly Int) (PMul let211!p let210!p))
(define-fun let207!p () (Poly Int) (PConst 16777216))
(define-fun let209!p () (Poly Int) (PMul let208!p let207!p))
(define-fun let204!p () (Poly Int) (PConst 33554432))
(define-fun let206!p () (Poly Int) (PMul let205!p let204!p))
(define-fun let201!p () (Poly Int) (PConst 67108864))
(define-fun let203!p () (Poly Int) (PMul let202!p let201!p))
(define-fun let198!p () (Poly Int) (PConst 134217728))
(define-fun let200!p () (Poly Int) (PMul let199!p let198!p))
(define-fun let195!p () (Poly Int) (PConst 268435456))
(define-fun let197!p () (Poly Int) (PMul let196!p let195!p))
(define-fun let192!p () (Poly Int) (PConst 536870912))
(define-fun let194!p () (Poly Int) (PMul let193!p let192!p))
(define-fun let189!p () (Poly Int) (PConst 1073741824))
(define-fun let191!p () (Poly Int) (PMul let190!p let189!p))
(define-fun let249!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let81!p let248!p) let247!p) let246!p) let245!p) let244!p) let243!p) let242!p) let241!p) let240!p) let239!p) let238!p) let237!p) let236!p) let235!p) let234!p) let233!p) let230!p) let227!p) let224!p) let221!p) let218!p) let215!p) let212!p) let209!p) let206!p) let203!p) let200!p) let197!p) let194!p) let191!p))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let172!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_18) let143!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_19) let139!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_20) let135!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_21) let131!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let130!p () (Poly Int) (PAdd (PMul (PConst sel_22) let127!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_23) let123!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_24) let119!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let118!p () (Poly Int) (PAdd (PMul (PConst sel_25) let115!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_26) let111!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_27) let107!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_28) let103!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_29) let99!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_30) let95!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_31) let91!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_32) let87!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let150!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let149!p let146!p) let142!p) let138!p) let134!p) let130!p) let126!p) let122!p) let118!p) let114!p) let110!p) let106!p) let102!p) let98!p) let94!p) let90!p))
(define-fun let152!p () (Poly Int) (PMul let150!p let143!p))
(define-fun let151!p () (Poly Int) (PNeg let150!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let151!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let153!p))
(define-fun let158!p () (Poly Int) (PAdd let157!p let150!p))
(define-fun let160!p () (Poly Int) (PMul let158!p let139!p))
(define-fun let159!p () (Poly Int) (PNeg let158!p))
(define-fun let161!p () (Poly Int) (PAdd let160!p let159!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let161!p))
(define-fun let166!p () (Poly Int) (PAdd let165!p let158!p))
(define-fun let168!p () (Poly Int) (PMul let166!p let131!p))
(define-fun let167!p () (Poly Int) (PNeg let166!p))
(define-fun let169!p () (Poly Int) (PAdd let168!p let167!p))
(define-fun let173!p () (Poly Int) (PMul let172!p let169!p))
(define-fun let174!p () (Poly Int) (PAdd let173!p let166!p))
(define-fun let176!p () (Poly Int) (PMul let174!p let115!p))
(define-fun let175!p () (Poly Int) (PNeg let174!p))
(define-fun let177!p () (Poly Int) (PAdd let176!p let175!p))
(define-fun let181!p () (Poly Int) (PMul let180!p let177!p))
(define-fun let182!p () (Poly Int) (PAdd let181!p let174!p))
(define-fun let183!p () (Poly Int) (PNeg let182!p))
(define-fun let187!p () (Poly Int) (PMul let186!p let183!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let182!p))
; native part
(assert (>= fresh_pf17_shift_bit15 0)) ; native 0
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf16_shift_bit14 0)) ; native 2
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf15_shift_bit13 0)) ; native 4
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf14_shift_bit12 0)) ; native 6
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf13_shift_bit11 0)) ; native 8
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf12_shift_bit10 0)) ; native 10
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf11_shift_bit9 0)) ; native 12
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf10_shift_bit8 0)) ; native 14
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf9_shift_bit7 0)) ; native 16
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf8_shift_bit6 0)) ; native 18
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_shift_bit5 0)) ; native 20
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_shift_bit4 0)) ; native 22
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_shift_bit3 0)) ; native 24
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_shift_bit2 0)) ; native 26
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf3_shift_bit1 0)) ; native 28
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf2_shift_bit0 0)) ; native 30
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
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
(assert let354) ; native 66
(assert let351) ; native 67
(assert let312) ; native 68
(assert let310) ; native 69
(assert let308) ; native 70
(assert let306) ; native 71
(assert let304) ; native 72
(assert let302) ; native 73
(assert let300) ; native 74
(assert let298) ; native 75
(assert let296) ; native 76
(assert let294) ; native 77
(assert let292) ; native 78
(assert let290) ; native 79
(assert let288) ; native 80
(assert let286) ; native 81
(assert let284) ; native 82
(assert let282) ; native 83
(assert let280) ; native 84
(assert let278) ; native 85
(assert let276) ; native 86
(assert let274) ; native 87
(assert let272) ; native 88
(assert let270) ; native 89
(assert let268) ; native 90
(assert let266) ; native 91
(assert let264) ; native 92
(assert let262) ; native 93
(assert let260) ; native 94
(assert let258) ; native 95
(assert let256) ; native 96
(assert let254) ; native 97
(assert let252) ; native 98
(assert let250) ; native 99
(assert (not let86)) ; native 100
; selector definitions
(assert (= sel_1 (ite let347 1 0))) ; def sel_1
(assert (= sel_2 (ite let344 1 0))) ; def sel_2
(assert (= sel_3 (ite let341 1 0))) ; def sel_3
(assert (= sel_4 (ite let338 1 0))) ; def sel_4
(assert (= sel_5 (ite let335 1 0))) ; def sel_5
(assert (= sel_6 (ite let332 1 0))) ; def sel_6
(assert (= sel_7 (ite let329 1 0))) ; def sel_7
(assert (= sel_8 (ite let326 1 0))) ; def sel_8
(assert (= sel_9 (ite let323 1 0))) ; def sel_9
(assert (= sel_10 (ite let320 1 0))) ; def sel_10
(assert (= sel_11 (ite let317 1 0))) ; def sel_11
(assert (= sel_12 (ite let314 1 0))) ; def sel_12
(assert (= sel_13 (ite let179 1 0))) ; def sel_13
(assert (= sel_14 (ite let171 1 0))) ; def sel_14
(assert (= sel_15 (ite let163 1 0))) ; def sel_15
(assert (= sel_16 (ite let155 1 0))) ; def sel_16
(assert (= sel_17 (ite let148 1 0))) ; def sel_17
(assert (= sel_18 (ite let145 1 0))) ; def sel_18
(assert (= sel_19 (ite let141 1 0))) ; def sel_19
(assert (= sel_20 (ite let137 1 0))) ; def sel_20
(assert (= sel_21 (ite let133 1 0))) ; def sel_21
(assert (= sel_22 (ite let129 1 0))) ; def sel_22
(assert (= sel_23 (ite let125 1 0))) ; def sel_23
(assert (= sel_24 (ite let121 1 0))) ; def sel_24
(assert (= sel_25 (ite let117 1 0))) ; def sel_25
(assert (= sel_26 (ite let113 1 0))) ; def sel_26
(assert (= sel_27 (ite let109 1 0))) ; def sel_27
(assert (= sel_28 (ite let105 1 0))) ; def sel_28
(assert (= sel_29 (ite let101 1 0))) ; def sel_29
(assert (= sel_30 (ite let97 1 0))) ; def sel_30
(assert (= sel_31 (ite let93 1 0))) ; def sel_31
(assert (= sel_32 (ite let89 1 0))) ; def sel_32
; algebraic part
(assert (eqmodP1 let353!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let350!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let311!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let309!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let307!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let305!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let303!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let301!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let299!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let297!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let295!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let293!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let291!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let289!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let287!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let285!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let283!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let281!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let279!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let277!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let275!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let273!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let271!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let269!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let267!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let265!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let263!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let261!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let259!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let257!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let255!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let253!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let251!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let249!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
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
