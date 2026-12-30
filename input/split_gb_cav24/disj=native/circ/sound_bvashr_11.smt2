; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 29/29/29/29 disj 0/0/0/0 neg 1/0/1/0 other 56/0/56/0; selectors 22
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
(declare-fun b () (_ BitVec 11))
(declare-fun a () (_ BitVec 11))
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
(declare-fun fresh_pf1_is_zero () Int)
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
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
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
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 11) b)
(define-fun let5 () (_ BitVec 11) a)
(define-fun let6 () (_ BitVec 11) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let62 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let63 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let64 () Bool (= let63 let3))
(define-fun let65 () Int (ite let64 let2 let1))
(define-fun let66 () Int (- let65))
(define-fun let67 () Int 2)
(define-fun let68 () Int (* let65 let67))
(define-fun let69 () Int (+ let68 let66))
(define-fun let70 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let71 () Bool (= let70 let3))
(define-fun let72 () Int (ite let71 let2 let1))
(define-fun let73 () Int (* let72 let69))
(define-fun let74 () Int (+ let73 let65))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int 4)
(define-fun let77 () Int (* let74 let76))
(define-fun let78 () Int (+ let77 let75))
(define-fun let79 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let80 () Bool (= let79 let3))
(define-fun let81 () Int (ite let80 let2 let1))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int (+ let82 let74))
(define-fun let84 () Int (- let83))
(define-fun let85 () Int 16)
(define-fun let86 () Int (* let83 let85))
(define-fun let87 () Int (+ let86 let84))
(define-fun let88 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let2 let1))
(define-fun let91 () Int (* let90 let87))
(define-fun let92 () Int (+ let91 let83))
(define-fun let93 () Int (- let92))
(define-fun let94 () Int 256)
(define-fun let95 () Int (* let92 let94))
(define-fun let96 () Int (+ let95 let93))
(define-fun let97 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Int (* let99 let96))
(define-fun let101 () Int (+ let100 let92))
(define-fun let102 () Int (+ let101 let62))
(define-fun let103 () Int (* let65 let102))
(define-fun let104 () Int 1024)
(define-fun let105 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let106 () Bool (= let105 let3))
(define-fun let107 () Int (ite let106 let2 let1))
(define-fun let108 () Int (* let107 let104))
(define-fun let109 () Int 512)
(define-fun let110 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let111 () Bool (= let110 let3))
(define-fun let112 () Int (ite let111 let2 let1))
(define-fun let113 () Int (* let112 let109))
(define-fun let114 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let2 let1))
(define-fun let117 () Int (* let116 let94))
(define-fun let118 () Int 128)
(define-fun let119 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let120 () Bool (= let119 let3))
(define-fun let121 () Int (ite let120 let2 let1))
(define-fun let122 () Int (* let121 let118))
(define-fun let123 () Int 64)
(define-fun let124 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let2 let1))
(define-fun let127 () Int (* let126 let123))
(define-fun let128 () Int 32)
(define-fun let129 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let2 let1))
(define-fun let132 () Int (* let131 let128))
(define-fun let133 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let2 let1))
(define-fun let136 () Int (* let135 let85))
(define-fun let137 () Int 8)
(define-fun let138 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let2 let1))
(define-fun let141 () Int (* let140 let137))
(define-fun let142 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let2 let1))
(define-fun let145 () Int (* let144 let76))
(define-fun let146 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let147 () Bool (= let146 let3))
(define-fun let148 () Int (ite let147 let2 let1))
(define-fun let149 () Int (* let148 let67))
(define-fun let150 () Int (+ let65 let149 let145 let141 let136 let132 let127 let122 let117 let113 let108))
(define-fun let151 () Int (- let150))
(define-fun let152 () Int (* let150 let67))
(define-fun let153 () Int (+ let152 let151))
(define-fun let154 () Int (* let72 let153))
(define-fun let155 () Int (+ let154 let150))
(define-fun let156 () Int (- let155))
(define-fun let157 () Int (* let155 let76))
(define-fun let158 () Int (+ let157 let156))
(define-fun let159 () Int (* let81 let158))
(define-fun let160 () Int (+ let159 let155))
(define-fun let161 () Int (- let160))
(define-fun let162 () Int (* let160 let85))
(define-fun let163 () Int (+ let162 let161))
(define-fun let164 () Int (* let90 let163))
(define-fun let165 () Int (+ let164 let160))
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (* let165 let94))
(define-fun let168 () Int (+ let167 let166))
(define-fun let169 () Int (* let99 let168))
(define-fun let170 () Int (+ let169 let165))
(define-fun let171 () Int (+ let170 let103))
(define-fun let172 () Int (- let171))
(define-fun let173 () Int 2047)
(define-fun let174 () Int (* let65 let173))
(define-fun let175 () Int (+ let174 let172))
(define-fun let176 () Int fresh_pf1_is_zero)
(define-fun let177 () Int (- let176))
(define-fun let178 () Int (+ let177 let2))
(define-fun let179 () Int (* let178 let175))
(define-fun let180 () Int (+ let179 let171))
(define-fun let181 () Int 33554432)
(define-fun let182 () Int fresh_pf27_shift_bit25)
(define-fun let183 () Int (* let182 let181))
(define-fun let184 () Int 16777216)
(define-fun let185 () Int fresh_pf26_shift_bit24)
(define-fun let186 () Int (* let185 let184))
(define-fun let187 () Int 8388608)
(define-fun let188 () Int fresh_pf25_shift_bit23)
(define-fun let189 () Int (* let188 let187))
(define-fun let190 () Int 4194304)
(define-fun let191 () Int fresh_pf24_shift_bit22)
(define-fun let192 () Int (* let191 let190))
(define-fun let193 () Int 2097152)
(define-fun let194 () Int fresh_pf23_shift_bit21)
(define-fun let195 () Int (* let194 let193))
(define-fun let196 () Int 1048576)
(define-fun let197 () Int fresh_pf22_shift_bit20)
(define-fun let198 () Int (* let197 let196))
(define-fun let199 () Int 524288)
(define-fun let200 () Int fresh_pf21_shift_bit19)
(define-fun let201 () Int (* let200 let199))
(define-fun let202 () Int 262144)
(define-fun let203 () Int fresh_pf20_shift_bit18)
(define-fun let204 () Int (* let203 let202))
(define-fun let205 () Int 131072)
(define-fun let206 () Int fresh_pf19_shift_bit17)
(define-fun let207 () Int (* let206 let205))
(define-fun let208 () Int 65536)
(define-fun let209 () Int fresh_pf18_shift_bit16)
(define-fun let210 () Int (* let209 let208))
(define-fun let211 () Int 32768)
(define-fun let212 () Int fresh_pf17_shift_bit15)
(define-fun let213 () Int (* let212 let211))
(define-fun let214 () Int 16384)
(define-fun let215 () Int fresh_pf16_shift_bit14)
(define-fun let216 () Int (* let215 let214))
(define-fun let217 () Int 8192)
(define-fun let218 () Int fresh_pf15_shift_bit13)
(define-fun let219 () Int (* let218 let217))
(define-fun let220 () Int 4096)
(define-fun let221 () Int fresh_pf14_shift_bit12)
(define-fun let222 () Int (* let221 let220))
(define-fun let223 () Int 2048)
(define-fun let224 () Int fresh_pf13_shift_bit11)
(define-fun let225 () Int (* let224 let223))
(define-fun let226 () Int (* let56 let104))
(define-fun let227 () Int (* let51 let109))
(define-fun let228 () Int (* let46 let94))
(define-fun let229 () Int (* let41 let118))
(define-fun let230 () Int (* let36 let123))
(define-fun let231 () Int (* let31 let128))
(define-fun let232 () Int (* let26 let85))
(define-fun let233 () Int (* let21 let137))
(define-fun let234 () Int (* let16 let76))
(define-fun let235 () Int (* let11 let67))
(define-fun let236 () Int (+ let0 let235 let234 let233 let232 let231 let230 let229 let228 let227 let226 let225 let222 let219 let216 let213 let210 let207 let204 let201 let198 let195 let192 let189 let186 let183))
(define-fun let237 () Bool (= (mod (- let236 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Int (* let182 let182))
(define-fun let239 () Bool (= (mod (- let238 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int (* let185 let185))
(define-fun let241 () Bool (= (mod (- let240 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Int (* let188 let188))
(define-fun let243 () Bool (= (mod (- let242 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Int (* let191 let191))
(define-fun let245 () Bool (= (mod (- let244 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (* let194 let194))
(define-fun let247 () Bool (= (mod (- let246 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Int (* let197 let197))
(define-fun let249 () Bool (= (mod (- let248 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int (* let200 let200))
(define-fun let251 () Bool (= (mod (- let250 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int (* let203 let203))
(define-fun let253 () Bool (= (mod (- let252 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let206 let206))
(define-fun let255 () Bool (= (mod (- let254 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let209 let209))
(define-fun let257 () Bool (= (mod (- let256 let209) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let212 let212))
(define-fun let259 () Bool (= (mod (- let258 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let215 let215))
(define-fun let261 () Bool (= (mod (- let260 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let218 let218))
(define-fun let263 () Bool (= (mod (- let262 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let221 let221))
(define-fun let265 () Bool (= (mod (- let264 let221) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let224 let224))
(define-fun let267 () Bool (= (mod (- let266 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let56 let56))
(define-fun let269 () Bool (= (mod (- let268 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let51 let51))
(define-fun let271 () Bool (= (mod (- let270 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let46 let46))
(define-fun let273 () Bool (= (mod (- let272 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let41 let41))
(define-fun let275 () Bool (= (mod (- let274 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let36 let36))
(define-fun let277 () Bool (= (mod (- let276 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let31 let31))
(define-fun let279 () Bool (= (mod (- let278 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let26 let26))
(define-fun let281 () Bool (= (mod (- let280 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let21 let21))
(define-fun let283 () Bool (= (mod (- let282 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let16 let16))
(define-fun let285 () Bool (= (mod (- let284 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let11 let11))
(define-fun let287 () Bool (= (mod (- let286 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let0 let0))
(define-fun let289 () Bool (= (mod (- let288 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let291 () Bool (= let290 let3))
(define-fun let292 () Int (ite let291 let2 let1))
(define-fun let293 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let294 () Bool (= let293 let3))
(define-fun let295 () Int (ite let294 let2 let1))
(define-fun let296 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let297 () Bool (= let296 let3))
(define-fun let298 () Int (ite let297 let2 let1))
(define-fun let299 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let300 () Bool (= let299 let3))
(define-fun let301 () Int (ite let300 let2 let1))
(define-fun let302 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let303 () Bool (= let302 let3))
(define-fun let304 () Int (ite let303 let2 let1))
(define-fun let305 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let306 () Bool (= let305 let3))
(define-fun let307 () Int (ite let306 let2 let1))
(define-fun let308 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let309 () Bool (= let308 let3))
(define-fun let310 () Int (ite let309 let2 let1))
(define-fun let311 () Int (+ let310 let307 let304 let301 let298 let295 let292))
(define-fun let312 () Int (* let176 let311))
(define-fun let313 () Bool (= (mod (- let312 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int fresh_pf0_is_zero_inv)
(define-fun let315 () Int (* let314 let311))
(define-fun let316 () Bool (= (mod (- let315 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Bool (and let316 let313 let289 let287 let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241 let239 let237))
(define-fun let318 () Bool (=> let317 let61))
(define-fun let319 () Bool (not let318))
(define-fun let314!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let310!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let307!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let304!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let301!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let298!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let295!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let292!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let311!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let310!p let307!p) let304!p) let301!p) let298!p) let295!p) let292!p))
(define-fun let315!p () (Poly Int) (PMul let314!p let311!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let177!p () (Poly Int) (PNeg let176!p))
(define-fun let178!p () (Poly Int) (PAdd let177!p let2!p))
(define-fun let312!p () (Poly Int) (PMul let176!p let311!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let288!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let286!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let284!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let282!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let280!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let278!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let276!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let274!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let272!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let270!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let268!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let266!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let221!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let264!p () (Poly Int) (PMul let221!p let221!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let262!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let215!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let260!p () (Poly Int) (PMul let215!p let215!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let258!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let209!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let256!p () (Poly Int) (PMul let209!p let209!p))
(define-fun let206!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let254!p () (Poly Int) (PMul let206!p let206!p))
(define-fun let203!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let252!p () (Poly Int) (PMul let203!p let203!p))
(define-fun let200!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let250!p () (Poly Int) (PMul let200!p let200!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let248!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let246!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let244!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let242!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let240!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let238!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let67!p () (Poly Int) (PConst 2))
(define-fun let235!p () (Poly Int) (PMul let11!p let67!p))
(define-fun let76!p () (Poly Int) (PConst 4))
(define-fun let234!p () (Poly Int) (PMul let16!p let76!p))
(define-fun let137!p () (Poly Int) (PConst 8))
(define-fun let233!p () (Poly Int) (PMul let21!p let137!p))
(define-fun let85!p () (Poly Int) (PConst 16))
(define-fun let232!p () (Poly Int) (PMul let26!p let85!p))
(define-fun let128!p () (Poly Int) (PConst 32))
(define-fun let231!p () (Poly Int) (PMul let31!p let128!p))
(define-fun let123!p () (Poly Int) (PConst 64))
(define-fun let230!p () (Poly Int) (PMul let36!p let123!p))
(define-fun let118!p () (Poly Int) (PConst 128))
(define-fun let229!p () (Poly Int) (PMul let41!p let118!p))
(define-fun let94!p () (Poly Int) (PConst 256))
(define-fun let228!p () (Poly Int) (PMul let46!p let94!p))
(define-fun let109!p () (Poly Int) (PConst 512))
(define-fun let227!p () (Poly Int) (PMul let51!p let109!p))
(define-fun let104!p () (Poly Int) (PConst 1024))
(define-fun let226!p () (Poly Int) (PMul let56!p let104!p))
(define-fun let223!p () (Poly Int) (PConst 2048))
(define-fun let225!p () (Poly Int) (PMul let224!p let223!p))
(define-fun let220!p () (Poly Int) (PConst 4096))
(define-fun let222!p () (Poly Int) (PMul let221!p let220!p))
(define-fun let217!p () (Poly Int) (PConst 8192))
(define-fun let219!p () (Poly Int) (PMul let218!p let217!p))
(define-fun let214!p () (Poly Int) (PConst 16384))
(define-fun let216!p () (Poly Int) (PMul let215!p let214!p))
(define-fun let211!p () (Poly Int) (PConst 32768))
(define-fun let213!p () (Poly Int) (PMul let212!p let211!p))
(define-fun let208!p () (Poly Int) (PConst 65536))
(define-fun let210!p () (Poly Int) (PMul let209!p let208!p))
(define-fun let205!p () (Poly Int) (PConst 131072))
(define-fun let207!p () (Poly Int) (PMul let206!p let205!p))
(define-fun let202!p () (Poly Int) (PConst 262144))
(define-fun let204!p () (Poly Int) (PMul let203!p let202!p))
(define-fun let199!p () (Poly Int) (PConst 524288))
(define-fun let201!p () (Poly Int) (PMul let200!p let199!p))
(define-fun let196!p () (Poly Int) (PConst 1048576))
(define-fun let198!p () (Poly Int) (PMul let197!p let196!p))
(define-fun let193!p () (Poly Int) (PConst 2097152))
(define-fun let195!p () (Poly Int) (PMul let194!p let193!p))
(define-fun let190!p () (Poly Int) (PConst 4194304))
(define-fun let192!p () (Poly Int) (PMul let191!p let190!p))
(define-fun let187!p () (Poly Int) (PConst 8388608))
(define-fun let189!p () (Poly Int) (PMul let188!p let187!p))
(define-fun let184!p () (Poly Int) (PConst 16777216))
(define-fun let186!p () (Poly Int) (PMul let185!p let184!p))
(define-fun let181!p () (Poly Int) (PConst 33554432))
(define-fun let183!p () (Poly Int) (PMul let182!p let181!p))
(define-fun let236!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let235!p) let234!p) let233!p) let232!p) let231!p) let230!p) let229!p) let228!p) let227!p) let226!p) let225!p) let222!p) let219!p) let216!p) let213!p) let210!p) let207!p) let204!p) let201!p) let198!p) let195!p) let192!p) let189!p) let186!p) let183!p))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let173!p () (Poly Int) (PConst 2047))
(define-fun let174!p () (Poly Int) (PMul let65!p let173!p))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let149!p () (Poly Int) (PMul let148!p let67!p))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let145!p () (Poly Int) (PMul let144!p let76!p))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let141!p () (Poly Int) (PMul let140!p let137!p))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let136!p () (Poly Int) (PMul let135!p let85!p))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let132!p () (Poly Int) (PMul let131!p let128!p))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let127!p () (Poly Int) (PMul let126!p let123!p))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let122!p () (Poly Int) (PMul let121!p let118!p))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let117!p () (Poly Int) (PMul let116!p let94!p))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let113!p () (Poly Int) (PMul let112!p let109!p))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let108!p () (Poly Int) (PMul let107!p let104!p))
(define-fun let150!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let65!p let149!p) let145!p) let141!p) let136!p) let132!p) let127!p) let122!p) let117!p) let113!p) let108!p))
(define-fun let152!p () (Poly Int) (PMul let150!p let67!p))
(define-fun let151!p () (Poly Int) (PNeg let150!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let151!p))
(define-fun let154!p () (Poly Int) (PMul let72!p let153!p))
(define-fun let155!p () (Poly Int) (PAdd let154!p let150!p))
(define-fun let157!p () (Poly Int) (PMul let155!p let76!p))
(define-fun let156!p () (Poly Int) (PNeg let155!p))
(define-fun let158!p () (Poly Int) (PAdd let157!p let156!p))
(define-fun let159!p () (Poly Int) (PMul let81!p let158!p))
(define-fun let160!p () (Poly Int) (PAdd let159!p let155!p))
(define-fun let162!p () (Poly Int) (PMul let160!p let85!p))
(define-fun let161!p () (Poly Int) (PNeg let160!p))
(define-fun let163!p () (Poly Int) (PAdd let162!p let161!p))
(define-fun let164!p () (Poly Int) (PMul let90!p let163!p))
(define-fun let165!p () (Poly Int) (PAdd let164!p let160!p))
(define-fun let167!p () (Poly Int) (PMul let165!p let94!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let168!p () (Poly Int) (PAdd let167!p let166!p))
(define-fun let169!p () (Poly Int) (PMul let99!p let168!p))
(define-fun let170!p () (Poly Int) (PAdd let169!p let165!p))
(define-fun let68!p () (Poly Int) (PMul let65!p let67!p))
(define-fun let66!p () (Poly Int) (PNeg let65!p))
(define-fun let69!p () (Poly Int) (PAdd let68!p let66!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let69!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let65!p))
(define-fun let77!p () (Poly Int) (PMul let74!p let76!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let78!p () (Poly Int) (PAdd let77!p let75!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let74!p))
(define-fun let86!p () (Poly Int) (PMul let83!p let85!p))
(define-fun let84!p () (Poly Int) (PNeg let83!p))
(define-fun let87!p () (Poly Int) (PAdd let86!p let84!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let87!p))
(define-fun let92!p () (Poly Int) (PAdd let91!p let83!p))
(define-fun let95!p () (Poly Int) (PMul let92!p let94!p))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let93!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let96!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let92!p))
(define-fun let62!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let102!p () (Poly Int) (PAdd let101!p let62!p))
(define-fun let103!p () (Poly Int) (PMul let65!p let102!p))
(define-fun let171!p () (Poly Int) (PAdd let170!p let103!p))
(define-fun let172!p () (Poly Int) (PNeg let171!p))
(define-fun let175!p () (Poly Int) (PAdd let174!p let172!p))
(define-fun let179!p () (Poly Int) (PMul let178!p let175!p))
(define-fun let180!p () (Poly Int) (PAdd let179!p let171!p))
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
(assert (>= fresh_pf1_is_zero 0)) ; native 22
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf27_shift_bit25 0)) ; native 24
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf26_shift_bit24 0)) ; native 26
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf25_shift_bit23 0)) ; native 28
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf24_shift_bit22 0)) ; native 30
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf23_shift_bit21 0)) ; native 32
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf22_shift_bit20 0)) ; native 34
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf21_shift_bit19 0)) ; native 36
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf20_shift_bit18 0)) ; native 38
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf19_shift_bit17 0)) ; native 40
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf18_shift_bit16 0)) ; native 42
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf17_shift_bit15 0)) ; native 44
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf16_shift_bit14 0)) ; native 46
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf15_shift_bit13 0)) ; native 48
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf14_shift_bit12 0)) ; native 50
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf13_shift_bit11 0)) ; native 52
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 54
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let316) ; native 56
(assert let313) ; native 57
(assert let289) ; native 58
(assert let287) ; native 59
(assert let285) ; native 60
(assert let283) ; native 61
(assert let281) ; native 62
(assert let279) ; native 63
(assert let277) ; native 64
(assert let275) ; native 65
(assert let273) ; native 66
(assert let271) ; native 67
(assert let269) ; native 68
(assert let267) ; native 69
(assert let265) ; native 70
(assert let263) ; native 71
(assert let261) ; native 72
(assert let259) ; native 73
(assert let257) ; native 74
(assert let255) ; native 75
(assert let253) ; native 76
(assert let251) ; native 77
(assert let249) ; native 78
(assert let247) ; native 79
(assert let245) ; native 80
(assert let243) ; native 81
(assert let241) ; native 82
(assert let239) ; native 83
(assert let237) ; native 84
(assert (not let61)) ; native 85
; selector definitions
(assert (= sel_1 (ite let309 1 0))) ; def sel_1
(assert (= sel_2 (ite let306 1 0))) ; def sel_2
(assert (= sel_3 (ite let303 1 0))) ; def sel_3
(assert (= sel_4 (ite let300 1 0))) ; def sel_4
(assert (= sel_5 (ite let297 1 0))) ; def sel_5
(assert (= sel_6 (ite let294 1 0))) ; def sel_6
(assert (= sel_7 (ite let291 1 0))) ; def sel_7
(assert (= sel_8 (ite let64 1 0))) ; def sel_8
(assert (= sel_9 (ite let98 1 0))) ; def sel_9
(assert (= sel_10 (ite let89 1 0))) ; def sel_10
(assert (= sel_11 (ite let80 1 0))) ; def sel_11
(assert (= sel_12 (ite let71 1 0))) ; def sel_12
(assert (= sel_13 (ite let147 1 0))) ; def sel_13
(assert (= sel_14 (ite let143 1 0))) ; def sel_14
(assert (= sel_15 (ite let139 1 0))) ; def sel_15
(assert (= sel_16 (ite let134 1 0))) ; def sel_16
(assert (= sel_17 (ite let130 1 0))) ; def sel_17
(assert (= sel_18 (ite let125 1 0))) ; def sel_18
(assert (= sel_19 (ite let120 1 0))) ; def sel_19
(assert (= sel_20 (ite let115 1 0))) ; def sel_20
(assert (= sel_21 (ite let111 1 0))) ; def sel_21
(assert (= sel_22 (ite let106 1 0))) ; def sel_22
; algebraic part
(assert (eqmodP1 let315!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let312!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let288!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let286!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let284!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let282!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let280!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let278!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let276!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let274!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let272!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let270!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let268!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let266!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let264!p let221!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let262!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let260!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let258!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let256!p let209!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let254!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let252!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let250!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let248!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let246!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let244!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let242!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let240!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let238!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let236!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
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
(check-sat)
(exit)
