; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_13.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 31/31/31/31 disj 0/0/0/0 neg 1/0/1/0 other 60/0/60/0; selectors 26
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
(declare-fun b () (_ BitVec 13))
(declare-fun a () (_ BitVec 13))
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
(declare-fun fresh_pf1_is_zero () Int)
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
(declare-fun fresh_pf15_shift_bit13 () Int)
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
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 13) b)
(define-fun let5 () (_ BitVec 13) a)
(define-fun let6 () (_ BitVec 13) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf13_shift_bit11)
(define-fun let62 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_shift_bit12)
(define-fun let67 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Bool (and let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let72 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let73 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let2 let1))
(define-fun let76 () Int (- let75))
(define-fun let77 () Int 2)
(define-fun let78 () Int (* let75 let77))
(define-fun let79 () Int (+ let78 let76))
(define-fun let80 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let81 () Bool (= let80 let3))
(define-fun let82 () Int (ite let81 let2 let1))
(define-fun let83 () Int (* let82 let79))
(define-fun let84 () Int (+ let83 let75))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int 4)
(define-fun let87 () Int (* let84 let86))
(define-fun let88 () Int (+ let87 let85))
(define-fun let89 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let90 () Bool (= let89 let3))
(define-fun let91 () Int (ite let90 let2 let1))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int (+ let92 let84))
(define-fun let94 () Int (- let93))
(define-fun let95 () Int 16)
(define-fun let96 () Int (* let93 let95))
(define-fun let97 () Int (+ let96 let94))
(define-fun let98 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let2 let1))
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Int (+ let101 let93))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int 256)
(define-fun let105 () Int (* let102 let104))
(define-fun let106 () Int (+ let105 let103))
(define-fun let107 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let2 let1))
(define-fun let110 () Int (* let109 let106))
(define-fun let111 () Int (+ let110 let102))
(define-fun let112 () Int (+ let111 let72))
(define-fun let113 () Int (* let75 let112))
(define-fun let114 () Int 4096)
(define-fun let115 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let116 () Bool (= let115 let3))
(define-fun let117 () Int (ite let116 let2 let1))
(define-fun let118 () Int (* let117 let114))
(define-fun let119 () Int 2048)
(define-fun let120 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let2 let1))
(define-fun let123 () Int (* let122 let119))
(define-fun let124 () Int 1024)
(define-fun let125 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let126 () Bool (= let125 let3))
(define-fun let127 () Int (ite let126 let2 let1))
(define-fun let128 () Int (* let127 let124))
(define-fun let129 () Int 512)
(define-fun let130 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let2 let1))
(define-fun let133 () Int (* let132 let129))
(define-fun let134 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let135 () Bool (= let134 let3))
(define-fun let136 () Int (ite let135 let2 let1))
(define-fun let137 () Int (* let136 let104))
(define-fun let138 () Int 128)
(define-fun let139 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let140 () Bool (= let139 let3))
(define-fun let141 () Int (ite let140 let2 let1))
(define-fun let142 () Int (* let141 let138))
(define-fun let143 () Int 64)
(define-fun let144 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let2 let1))
(define-fun let147 () Int (* let146 let143))
(define-fun let148 () Int 32)
(define-fun let149 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let150 () Bool (= let149 let3))
(define-fun let151 () Int (ite let150 let2 let1))
(define-fun let152 () Int (* let151 let148))
(define-fun let153 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let2 let1))
(define-fun let156 () Int (* let155 let95))
(define-fun let157 () Int 8)
(define-fun let158 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let159 () Bool (= let158 let3))
(define-fun let160 () Int (ite let159 let2 let1))
(define-fun let161 () Int (* let160 let157))
(define-fun let162 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let2 let1))
(define-fun let165 () Int (* let164 let86))
(define-fun let166 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let167 () Bool (= let166 let3))
(define-fun let168 () Int (ite let167 let2 let1))
(define-fun let169 () Int (* let168 let77))
(define-fun let170 () Int (+ let75 let169 let165 let161 let156 let152 let147 let142 let137 let133 let128 let123 let118))
(define-fun let171 () Int (- let170))
(define-fun let172 () Int (* let170 let77))
(define-fun let173 () Int (+ let172 let171))
(define-fun let174 () Int (* let82 let173))
(define-fun let175 () Int (+ let174 let170))
(define-fun let176 () Int (- let175))
(define-fun let177 () Int (* let175 let86))
(define-fun let178 () Int (+ let177 let176))
(define-fun let179 () Int (* let91 let178))
(define-fun let180 () Int (+ let179 let175))
(define-fun let181 () Int (- let180))
(define-fun let182 () Int (* let180 let95))
(define-fun let183 () Int (+ let182 let181))
(define-fun let184 () Int (* let100 let183))
(define-fun let185 () Int (+ let184 let180))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (* let185 let104))
(define-fun let188 () Int (+ let187 let186))
(define-fun let189 () Int (* let109 let188))
(define-fun let190 () Int (+ let189 let185))
(define-fun let191 () Int (+ let190 let113))
(define-fun let192 () Int (- let191))
(define-fun let193 () Int 8191)
(define-fun let194 () Int (* let75 let193))
(define-fun let195 () Int (+ let194 let192))
(define-fun let196 () Int fresh_pf1_is_zero)
(define-fun let197 () Int (- let196))
(define-fun let198 () Int (+ let197 let2))
(define-fun let199 () Int (* let198 let195))
(define-fun let200 () Int (+ let199 let191))
(define-fun let201 () Int 134217728)
(define-fun let202 () Int fresh_pf29_shift_bit27)
(define-fun let203 () Int (* let202 let201))
(define-fun let204 () Int 67108864)
(define-fun let205 () Int fresh_pf28_shift_bit26)
(define-fun let206 () Int (* let205 let204))
(define-fun let207 () Int 33554432)
(define-fun let208 () Int fresh_pf27_shift_bit25)
(define-fun let209 () Int (* let208 let207))
(define-fun let210 () Int 16777216)
(define-fun let211 () Int fresh_pf26_shift_bit24)
(define-fun let212 () Int (* let211 let210))
(define-fun let213 () Int 8388608)
(define-fun let214 () Int fresh_pf25_shift_bit23)
(define-fun let215 () Int (* let214 let213))
(define-fun let216 () Int 4194304)
(define-fun let217 () Int fresh_pf24_shift_bit22)
(define-fun let218 () Int (* let217 let216))
(define-fun let219 () Int 2097152)
(define-fun let220 () Int fresh_pf23_shift_bit21)
(define-fun let221 () Int (* let220 let219))
(define-fun let222 () Int 1048576)
(define-fun let223 () Int fresh_pf22_shift_bit20)
(define-fun let224 () Int (* let223 let222))
(define-fun let225 () Int 524288)
(define-fun let226 () Int fresh_pf21_shift_bit19)
(define-fun let227 () Int (* let226 let225))
(define-fun let228 () Int 262144)
(define-fun let229 () Int fresh_pf20_shift_bit18)
(define-fun let230 () Int (* let229 let228))
(define-fun let231 () Int 131072)
(define-fun let232 () Int fresh_pf19_shift_bit17)
(define-fun let233 () Int (* let232 let231))
(define-fun let234 () Int 65536)
(define-fun let235 () Int fresh_pf18_shift_bit16)
(define-fun let236 () Int (* let235 let234))
(define-fun let237 () Int 32768)
(define-fun let238 () Int fresh_pf17_shift_bit15)
(define-fun let239 () Int (* let238 let237))
(define-fun let240 () Int 16384)
(define-fun let241 () Int fresh_pf16_shift_bit14)
(define-fun let242 () Int (* let241 let240))
(define-fun let243 () Int 8192)
(define-fun let244 () Int fresh_pf15_shift_bit13)
(define-fun let245 () Int (* let244 let243))
(define-fun let246 () Int (* let66 let114))
(define-fun let247 () Int (* let61 let119))
(define-fun let248 () Int (* let56 let124))
(define-fun let249 () Int (* let51 let129))
(define-fun let250 () Int (* let46 let104))
(define-fun let251 () Int (* let41 let138))
(define-fun let252 () Int (* let36 let143))
(define-fun let253 () Int (* let31 let148))
(define-fun let254 () Int (* let26 let95))
(define-fun let255 () Int (* let21 let157))
(define-fun let256 () Int (* let16 let86))
(define-fun let257 () Int (* let11 let77))
(define-fun let258 () Int (+ let0 let257 let256 let255 let254 let253 let252 let251 let250 let249 let248 let247 let246 let245 let242 let239 let236 let233 let230 let227 let224 let221 let218 let215 let212 let209 let206 let203))
(define-fun let259 () Bool (= (mod (- let258 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let202 let202))
(define-fun let261 () Bool (= (mod (- let260 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let205 let205))
(define-fun let263 () Bool (= (mod (- let262 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let208 let208))
(define-fun let265 () Bool (= (mod (- let264 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let211 let211))
(define-fun let267 () Bool (= (mod (- let266 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let214 let214))
(define-fun let269 () Bool (= (mod (- let268 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let217 let217))
(define-fun let271 () Bool (= (mod (- let270 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let220 let220))
(define-fun let273 () Bool (= (mod (- let272 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let223 let223))
(define-fun let275 () Bool (= (mod (- let274 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let226 let226))
(define-fun let277 () Bool (= (mod (- let276 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let229 let229))
(define-fun let279 () Bool (= (mod (- let278 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let232 let232))
(define-fun let281 () Bool (= (mod (- let280 let232) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let235 let235))
(define-fun let283 () Bool (= (mod (- let282 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let238 let238))
(define-fun let285 () Bool (= (mod (- let284 let238) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let241 let241))
(define-fun let287 () Bool (= (mod (- let286 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let244 let244))
(define-fun let289 () Bool (= (mod (- let288 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int (* let66 let66))
(define-fun let291 () Bool (= (mod (- let290 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Int (* let61 let61))
(define-fun let293 () Bool (= (mod (- let292 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let56 let56))
(define-fun let295 () Bool (= (mod (- let294 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let51 let51))
(define-fun let297 () Bool (= (mod (- let296 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Int (* let46 let46))
(define-fun let299 () Bool (= (mod (- let298 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Int (* let41 let41))
(define-fun let301 () Bool (= (mod (- let300 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Int (* let36 let36))
(define-fun let303 () Bool (= (mod (- let302 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Int (* let31 let31))
(define-fun let305 () Bool (= (mod (- let304 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let26 let26))
(define-fun let307 () Bool (= (mod (- let306 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let21 let21))
(define-fun let309 () Bool (= (mod (- let308 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let16 let16))
(define-fun let311 () Bool (= (mod (- let310 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let11 let11))
(define-fun let313 () Bool (= (mod (- let312 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let0 let0))
(define-fun let315 () Bool (= (mod (- let314 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let317 () Bool (= let316 let3))
(define-fun let318 () Int (ite let317 let2 let1))
(define-fun let319 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let320 () Bool (= let319 let3))
(define-fun let321 () Int (ite let320 let2 let1))
(define-fun let322 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let323 () Bool (= let322 let3))
(define-fun let324 () Int (ite let323 let2 let1))
(define-fun let325 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let326 () Bool (= let325 let3))
(define-fun let327 () Int (ite let326 let2 let1))
(define-fun let328 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let329 () Bool (= let328 let3))
(define-fun let330 () Int (ite let329 let2 let1))
(define-fun let331 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let332 () Bool (= let331 let3))
(define-fun let333 () Int (ite let332 let2 let1))
(define-fun let334 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let335 () Bool (= let334 let3))
(define-fun let336 () Int (ite let335 let2 let1))
(define-fun let337 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let338 () Bool (= let337 let3))
(define-fun let339 () Int (ite let338 let2 let1))
(define-fun let340 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let341 () Bool (= let340 let3))
(define-fun let342 () Int (ite let341 let2 let1))
(define-fun let343 () Int (+ let342 let339 let336 let333 let330 let327 let324 let321 let318))
(define-fun let344 () Int (* let196 let343))
(define-fun let345 () Bool (= (mod (- let344 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Int fresh_pf0_is_zero_inv)
(define-fun let347 () Int (* let346 let343))
(define-fun let348 () Bool (= (mod (- let347 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let349 () Bool (and let348 let345 let315 let313 let311 let309 let307 let305 let303 let301 let299 let297 let295 let293 let291 let289 let287 let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let259))
(define-fun let350 () Bool (=> let349 let71))
(define-fun let351 () Bool (not let350))
(define-fun let346!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let342!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let339!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let336!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let333!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let330!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let327!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let324!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let321!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let318!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let343!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let342!p let339!p) let336!p) let333!p) let330!p) let327!p) let324!p) let321!p) let318!p))
(define-fun let347!p () (Poly Int) (PMul let346!p let343!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let197!p () (Poly Int) (PNeg let196!p))
(define-fun let198!p () (Poly Int) (PAdd let197!p let2!p))
(define-fun let344!p () (Poly Int) (PMul let196!p let343!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let314!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let312!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let310!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let308!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let306!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let304!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let302!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let300!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let298!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let296!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let294!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let292!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let290!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let288!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let286!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let238!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let284!p () (Poly Int) (PMul let238!p let238!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let282!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let232!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let280!p () (Poly Int) (PMul let232!p let232!p))
(define-fun let229!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let278!p () (Poly Int) (PMul let229!p let229!p))
(define-fun let226!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let276!p () (Poly Int) (PMul let226!p let226!p))
(define-fun let223!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let274!p () (Poly Int) (PMul let223!p let223!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let272!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let217!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let270!p () (Poly Int) (PMul let217!p let217!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let268!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let211!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let266!p () (Poly Int) (PMul let211!p let211!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let264!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let205!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let262!p () (Poly Int) (PMul let205!p let205!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let260!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let77!p () (Poly Int) (PConst 2))
(define-fun let257!p () (Poly Int) (PMul let11!p let77!p))
(define-fun let86!p () (Poly Int) (PConst 4))
(define-fun let256!p () (Poly Int) (PMul let16!p let86!p))
(define-fun let157!p () (Poly Int) (PConst 8))
(define-fun let255!p () (Poly Int) (PMul let21!p let157!p))
(define-fun let95!p () (Poly Int) (PConst 16))
(define-fun let254!p () (Poly Int) (PMul let26!p let95!p))
(define-fun let148!p () (Poly Int) (PConst 32))
(define-fun let253!p () (Poly Int) (PMul let31!p let148!p))
(define-fun let143!p () (Poly Int) (PConst 64))
(define-fun let252!p () (Poly Int) (PMul let36!p let143!p))
(define-fun let138!p () (Poly Int) (PConst 128))
(define-fun let251!p () (Poly Int) (PMul let41!p let138!p))
(define-fun let104!p () (Poly Int) (PConst 256))
(define-fun let250!p () (Poly Int) (PMul let46!p let104!p))
(define-fun let129!p () (Poly Int) (PConst 512))
(define-fun let249!p () (Poly Int) (PMul let51!p let129!p))
(define-fun let124!p () (Poly Int) (PConst 1024))
(define-fun let248!p () (Poly Int) (PMul let56!p let124!p))
(define-fun let119!p () (Poly Int) (PConst 2048))
(define-fun let247!p () (Poly Int) (PMul let61!p let119!p))
(define-fun let114!p () (Poly Int) (PConst 4096))
(define-fun let246!p () (Poly Int) (PMul let66!p let114!p))
(define-fun let243!p () (Poly Int) (PConst 8192))
(define-fun let245!p () (Poly Int) (PMul let244!p let243!p))
(define-fun let240!p () (Poly Int) (PConst 16384))
(define-fun let242!p () (Poly Int) (PMul let241!p let240!p))
(define-fun let237!p () (Poly Int) (PConst 32768))
(define-fun let239!p () (Poly Int) (PMul let238!p let237!p))
(define-fun let234!p () (Poly Int) (PConst 65536))
(define-fun let236!p () (Poly Int) (PMul let235!p let234!p))
(define-fun let231!p () (Poly Int) (PConst 131072))
(define-fun let233!p () (Poly Int) (PMul let232!p let231!p))
(define-fun let228!p () (Poly Int) (PConst 262144))
(define-fun let230!p () (Poly Int) (PMul let229!p let228!p))
(define-fun let225!p () (Poly Int) (PConst 524288))
(define-fun let227!p () (Poly Int) (PMul let226!p let225!p))
(define-fun let222!p () (Poly Int) (PConst 1048576))
(define-fun let224!p () (Poly Int) (PMul let223!p let222!p))
(define-fun let219!p () (Poly Int) (PConst 2097152))
(define-fun let221!p () (Poly Int) (PMul let220!p let219!p))
(define-fun let216!p () (Poly Int) (PConst 4194304))
(define-fun let218!p () (Poly Int) (PMul let217!p let216!p))
(define-fun let213!p () (Poly Int) (PConst 8388608))
(define-fun let215!p () (Poly Int) (PMul let214!p let213!p))
(define-fun let210!p () (Poly Int) (PConst 16777216))
(define-fun let212!p () (Poly Int) (PMul let211!p let210!p))
(define-fun let207!p () (Poly Int) (PConst 33554432))
(define-fun let209!p () (Poly Int) (PMul let208!p let207!p))
(define-fun let204!p () (Poly Int) (PConst 67108864))
(define-fun let206!p () (Poly Int) (PMul let205!p let204!p))
(define-fun let201!p () (Poly Int) (PConst 134217728))
(define-fun let203!p () (Poly Int) (PMul let202!p let201!p))
(define-fun let258!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let257!p) let256!p) let255!p) let254!p) let253!p) let252!p) let251!p) let250!p) let249!p) let248!p) let247!p) let246!p) let245!p) let242!p) let239!p) let236!p) let233!p) let230!p) let227!p) let224!p) let221!p) let218!p) let215!p) let212!p) let209!p) let206!p) let203!p))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let193!p () (Poly Int) (PConst 8191))
(define-fun let194!p () (Poly Int) (PMul let75!p let193!p))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let168!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let169!p () (Poly Int) (PMul let168!p let77!p))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let165!p () (Poly Int) (PMul let164!p let86!p))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let161!p () (Poly Int) (PMul let160!p let157!p))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let156!p () (Poly Int) (PMul let155!p let95!p))
(define-fun let151!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let152!p () (Poly Int) (PMul let151!p let148!p))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let147!p () (Poly Int) (PMul let146!p let143!p))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let142!p () (Poly Int) (PMul let141!p let138!p))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let137!p () (Poly Int) (PMul let136!p let104!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let133!p () (Poly Int) (PMul let132!p let129!p))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_24) let2!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let128!p () (Poly Int) (PMul let127!p let124!p))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_25) let2!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let123!p () (Poly Int) (PMul let122!p let119!p))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_26) let2!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let118!p () (Poly Int) (PMul let117!p let114!p))
(define-fun let170!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let75!p let169!p) let165!p) let161!p) let156!p) let152!p) let147!p) let142!p) let137!p) let133!p) let128!p) let123!p) let118!p))
(define-fun let172!p () (Poly Int) (PMul let170!p let77!p))
(define-fun let171!p () (Poly Int) (PNeg let170!p))
(define-fun let173!p () (Poly Int) (PAdd let172!p let171!p))
(define-fun let174!p () (Poly Int) (PMul let82!p let173!p))
(define-fun let175!p () (Poly Int) (PAdd let174!p let170!p))
(define-fun let177!p () (Poly Int) (PMul let175!p let86!p))
(define-fun let176!p () (Poly Int) (PNeg let175!p))
(define-fun let178!p () (Poly Int) (PAdd let177!p let176!p))
(define-fun let179!p () (Poly Int) (PMul let91!p let178!p))
(define-fun let180!p () (Poly Int) (PAdd let179!p let175!p))
(define-fun let182!p () (Poly Int) (PMul let180!p let95!p))
(define-fun let181!p () (Poly Int) (PNeg let180!p))
(define-fun let183!p () (Poly Int) (PAdd let182!p let181!p))
(define-fun let184!p () (Poly Int) (PMul let100!p let183!p))
(define-fun let185!p () (Poly Int) (PAdd let184!p let180!p))
(define-fun let187!p () (Poly Int) (PMul let185!p let104!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let186!p))
(define-fun let189!p () (Poly Int) (PMul let109!p let188!p))
(define-fun let190!p () (Poly Int) (PAdd let189!p let185!p))
(define-fun let78!p () (Poly Int) (PMul let75!p let77!p))
(define-fun let76!p () (Poly Int) (PNeg let75!p))
(define-fun let79!p () (Poly Int) (PAdd let78!p let76!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let79!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let75!p))
(define-fun let87!p () (Poly Int) (PMul let84!p let86!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let85!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let84!p))
(define-fun let96!p () (Poly Int) (PMul let93!p let95!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let94!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let102!p () (Poly Int) (PAdd let101!p let93!p))
(define-fun let105!p () (Poly Int) (PMul let102!p let104!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let103!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let106!p))
(define-fun let111!p () (Poly Int) (PAdd let110!p let102!p))
(define-fun let72!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let112!p () (Poly Int) (PAdd let111!p let72!p))
(define-fun let113!p () (Poly Int) (PMul let75!p let112!p))
(define-fun let191!p () (Poly Int) (PAdd let190!p let113!p))
(define-fun let192!p () (Poly Int) (PNeg let191!p))
(define-fun let195!p () (Poly Int) (PAdd let194!p let192!p))
(define-fun let199!p () (Poly Int) (PMul let198!p let195!p))
(define-fun let200!p () (Poly Int) (PAdd let199!p let191!p))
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
(assert (>= fresh_pf1_is_zero 0)) ; native 26
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf29_shift_bit27 0)) ; native 28
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf28_shift_bit26 0)) ; native 30
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf27_shift_bit25 0)) ; native 32
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf26_shift_bit24 0)) ; native 34
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf25_shift_bit23 0)) ; native 36
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf24_shift_bit22 0)) ; native 38
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf23_shift_bit21 0)) ; native 40
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf22_shift_bit20 0)) ; native 42
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf21_shift_bit19 0)) ; native 44
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf20_shift_bit18 0)) ; native 46
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf19_shift_bit17 0)) ; native 48
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf18_shift_bit16 0)) ; native 50
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf17_shift_bit15 0)) ; native 52
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf16_shift_bit14 0)) ; native 54
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf15_shift_bit13 0)) ; native 56
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 58
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert let348) ; native 60
(assert let345) ; native 61
(assert let315) ; native 62
(assert let313) ; native 63
(assert let311) ; native 64
(assert let309) ; native 65
(assert let307) ; native 66
(assert let305) ; native 67
(assert let303) ; native 68
(assert let301) ; native 69
(assert let299) ; native 70
(assert let297) ; native 71
(assert let295) ; native 72
(assert let293) ; native 73
(assert let291) ; native 74
(assert let289) ; native 75
(assert let287) ; native 76
(assert let285) ; native 77
(assert let283) ; native 78
(assert let281) ; native 79
(assert let279) ; native 80
(assert let277) ; native 81
(assert let275) ; native 82
(assert let273) ; native 83
(assert let271) ; native 84
(assert let269) ; native 85
(assert let267) ; native 86
(assert let265) ; native 87
(assert let263) ; native 88
(assert let261) ; native 89
(assert let259) ; native 90
(assert (not let71)) ; native 91
; selector definitions
(assert (= sel_1 (ite let341 1 0))) ; def sel_1
(assert (= sel_2 (ite let338 1 0))) ; def sel_2
(assert (= sel_3 (ite let335 1 0))) ; def sel_3
(assert (= sel_4 (ite let332 1 0))) ; def sel_4
(assert (= sel_5 (ite let329 1 0))) ; def sel_5
(assert (= sel_6 (ite let326 1 0))) ; def sel_6
(assert (= sel_7 (ite let323 1 0))) ; def sel_7
(assert (= sel_8 (ite let320 1 0))) ; def sel_8
(assert (= sel_9 (ite let317 1 0))) ; def sel_9
(assert (= sel_10 (ite let74 1 0))) ; def sel_10
(assert (= sel_11 (ite let108 1 0))) ; def sel_11
(assert (= sel_12 (ite let99 1 0))) ; def sel_12
(assert (= sel_13 (ite let90 1 0))) ; def sel_13
(assert (= sel_14 (ite let81 1 0))) ; def sel_14
(assert (= sel_15 (ite let167 1 0))) ; def sel_15
(assert (= sel_16 (ite let163 1 0))) ; def sel_16
(assert (= sel_17 (ite let159 1 0))) ; def sel_17
(assert (= sel_18 (ite let154 1 0))) ; def sel_18
(assert (= sel_19 (ite let150 1 0))) ; def sel_19
(assert (= sel_20 (ite let145 1 0))) ; def sel_20
(assert (= sel_21 (ite let140 1 0))) ; def sel_21
(assert (= sel_22 (ite let135 1 0))) ; def sel_22
(assert (= sel_23 (ite let131 1 0))) ; def sel_23
(assert (= sel_24 (ite let126 1 0))) ; def sel_24
(assert (= sel_25 (ite let121 1 0))) ; def sel_25
(assert (= sel_26 (ite let116 1 0))) ; def sel_26
; algebraic part
(assert (eqmodP1 let347!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let344!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let314!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let312!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let310!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let308!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let306!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let304!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let302!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let300!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let298!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let296!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let294!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let292!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let290!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let288!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let286!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let284!p let238!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let282!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let280!p let232!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let278!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let276!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let274!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let272!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let270!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let268!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let266!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let264!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let262!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let260!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let258!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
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
(check-sat)
(exit)
