; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvlshr_11.smt2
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
(define-fun let6 () (_ BitVec 11) (bvlshr let5 let4))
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
(define-fun let62 () Int 1024)
(define-fun let63 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let64 () Bool (= let63 let3))
(define-fun let65 () Int (ite let64 let2 let1))
(define-fun let66 () Int (* let65 let62))
(define-fun let67 () Int 512)
(define-fun let68 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let2 let1))
(define-fun let71 () Int (* let70 let67))
(define-fun let72 () Int 256)
(define-fun let73 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let2 let1))
(define-fun let76 () Int (* let75 let72))
(define-fun let77 () Int 128)
(define-fun let78 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let2 let1))
(define-fun let81 () Int (* let80 let77))
(define-fun let82 () Int 64)
(define-fun let83 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let84 () Bool (= let83 let3))
(define-fun let85 () Int (ite let84 let2 let1))
(define-fun let86 () Int (* let85 let82))
(define-fun let87 () Int 32)
(define-fun let88 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let2 let1))
(define-fun let91 () Int (* let90 let87))
(define-fun let92 () Int 16)
(define-fun let93 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let2 let1))
(define-fun let96 () Int (* let95 let92))
(define-fun let97 () Int 8)
(define-fun let98 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let2 let1))
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Int 4)
(define-fun let103 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let2 let1))
(define-fun let106 () Int (* let105 let102))
(define-fun let107 () Int 2)
(define-fun let108 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let2 let1))
(define-fun let111 () Int (* let110 let107))
(define-fun let112 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let2 let1))
(define-fun let115 () Int (+ let114 let111 let106 let101 let96 let91 let86 let81 let76 let71 let66))
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (* let115 let107))
(define-fun let118 () Int (+ let117 let116))
(define-fun let119 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let120 () Bool (= let119 let3))
(define-fun let121 () Int (ite let120 let2 let1))
(define-fun let122 () Int (* let121 let118))
(define-fun let123 () Int (+ let122 let115))
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (* let123 let102))
(define-fun let126 () Int (+ let125 let124))
(define-fun let127 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let2 let1))
(define-fun let130 () Int (* let129 let126))
(define-fun let131 () Int (+ let130 let123))
(define-fun let132 () Int (- let131))
(define-fun let133 () Int (* let131 let92))
(define-fun let134 () Int (+ let133 let132))
(define-fun let135 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let2 let1))
(define-fun let138 () Int (* let137 let134))
(define-fun let139 () Int (+ let138 let131))
(define-fun let140 () Int (- let139))
(define-fun let141 () Int (* let139 let72))
(define-fun let142 () Int (+ let141 let140))
(define-fun let143 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let144 () Bool (= let143 let3))
(define-fun let145 () Int (ite let144 let2 let1))
(define-fun let146 () Int (* let145 let142))
(define-fun let147 () Int (+ let146 let139))
(define-fun let148 () Int (- let147))
(define-fun let149 () Int fresh_pf1_is_zero)
(define-fun let150 () Int (- let149))
(define-fun let151 () Int (+ let150 let2))
(define-fun let152 () Int (* let151 let148))
(define-fun let153 () Int (+ let152 let147))
(define-fun let154 () Int 33554432)
(define-fun let155 () Int fresh_pf27_shift_bit25)
(define-fun let156 () Int (* let155 let154))
(define-fun let157 () Int 16777216)
(define-fun let158 () Int fresh_pf26_shift_bit24)
(define-fun let159 () Int (* let158 let157))
(define-fun let160 () Int 8388608)
(define-fun let161 () Int fresh_pf25_shift_bit23)
(define-fun let162 () Int (* let161 let160))
(define-fun let163 () Int 4194304)
(define-fun let164 () Int fresh_pf24_shift_bit22)
(define-fun let165 () Int (* let164 let163))
(define-fun let166 () Int 2097152)
(define-fun let167 () Int fresh_pf23_shift_bit21)
(define-fun let168 () Int (* let167 let166))
(define-fun let169 () Int 1048576)
(define-fun let170 () Int fresh_pf22_shift_bit20)
(define-fun let171 () Int (* let170 let169))
(define-fun let172 () Int 524288)
(define-fun let173 () Int fresh_pf21_shift_bit19)
(define-fun let174 () Int (* let173 let172))
(define-fun let175 () Int 262144)
(define-fun let176 () Int fresh_pf20_shift_bit18)
(define-fun let177 () Int (* let176 let175))
(define-fun let178 () Int 131072)
(define-fun let179 () Int fresh_pf19_shift_bit17)
(define-fun let180 () Int (* let179 let178))
(define-fun let181 () Int 65536)
(define-fun let182 () Int fresh_pf18_shift_bit16)
(define-fun let183 () Int (* let182 let181))
(define-fun let184 () Int 32768)
(define-fun let185 () Int fresh_pf17_shift_bit15)
(define-fun let186 () Int (* let185 let184))
(define-fun let187 () Int 16384)
(define-fun let188 () Int fresh_pf16_shift_bit14)
(define-fun let189 () Int (* let188 let187))
(define-fun let190 () Int 8192)
(define-fun let191 () Int fresh_pf15_shift_bit13)
(define-fun let192 () Int (* let191 let190))
(define-fun let193 () Int 4096)
(define-fun let194 () Int fresh_pf14_shift_bit12)
(define-fun let195 () Int (* let194 let193))
(define-fun let196 () Int 2048)
(define-fun let197 () Int fresh_pf13_shift_bit11)
(define-fun let198 () Int (* let197 let196))
(define-fun let199 () Int (* let56 let62))
(define-fun let200 () Int (* let51 let67))
(define-fun let201 () Int (* let46 let72))
(define-fun let202 () Int (* let41 let77))
(define-fun let203 () Int (* let36 let82))
(define-fun let204 () Int (* let31 let87))
(define-fun let205 () Int (* let26 let92))
(define-fun let206 () Int (* let21 let97))
(define-fun let207 () Int (* let16 let102))
(define-fun let208 () Int (* let11 let107))
(define-fun let209 () Int (+ let0 let208 let207 let206 let205 let204 let203 let202 let201 let200 let199 let198 let195 let192 let189 let186 let183 let180 let177 let174 let171 let168 let165 let162 let159 let156))
(define-fun let210 () Bool (= (mod (- let209 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let155 let155))
(define-fun let212 () Bool (= (mod (- let211 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let158 let158))
(define-fun let214 () Bool (= (mod (- let213 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let161 let161))
(define-fun let216 () Bool (= (mod (- let215 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let164 let164))
(define-fun let218 () Bool (= (mod (- let217 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let167 let167))
(define-fun let220 () Bool (= (mod (- let219 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let170 let170))
(define-fun let222 () Bool (= (mod (- let221 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let173 let173))
(define-fun let224 () Bool (= (mod (- let223 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let176 let176))
(define-fun let226 () Bool (= (mod (- let225 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let179 let179))
(define-fun let228 () Bool (= (mod (- let227 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let182 let182))
(define-fun let230 () Bool (= (mod (- let229 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let185 let185))
(define-fun let232 () Bool (= (mod (- let231 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let188 let188))
(define-fun let234 () Bool (= (mod (- let233 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let191 let191))
(define-fun let236 () Bool (= (mod (- let235 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let194 let194))
(define-fun let238 () Bool (= (mod (- let237 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let197 let197))
(define-fun let240 () Bool (= (mod (- let239 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Int (* let56 let56))
(define-fun let242 () Bool (= (mod (- let241 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let51 let51))
(define-fun let244 () Bool (= (mod (- let243 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let46 let46))
(define-fun let246 () Bool (= (mod (- let245 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let41 let41))
(define-fun let248 () Bool (= (mod (- let247 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let36 let36))
(define-fun let250 () Bool (= (mod (- let249 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let31 let31))
(define-fun let252 () Bool (= (mod (- let251 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let26 let26))
(define-fun let254 () Bool (= (mod (- let253 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let21 let21))
(define-fun let256 () Bool (= (mod (- let255 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let16 let16))
(define-fun let258 () Bool (= (mod (- let257 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let11 let11))
(define-fun let260 () Bool (= (mod (- let259 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let0 let0))
(define-fun let262 () Bool (= (mod (- let261 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let264 () Bool (= let263 let3))
(define-fun let265 () Int (ite let264 let2 let1))
(define-fun let266 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let267 () Bool (= let266 let3))
(define-fun let268 () Int (ite let267 let2 let1))
(define-fun let269 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let270 () Bool (= let269 let3))
(define-fun let271 () Int (ite let270 let2 let1))
(define-fun let272 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let273 () Bool (= let272 let3))
(define-fun let274 () Int (ite let273 let2 let1))
(define-fun let275 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let276 () Bool (= let275 let3))
(define-fun let277 () Int (ite let276 let2 let1))
(define-fun let278 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let279 () Bool (= let278 let3))
(define-fun let280 () Int (ite let279 let2 let1))
(define-fun let281 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let282 () Bool (= let281 let3))
(define-fun let283 () Int (ite let282 let2 let1))
(define-fun let284 () Int (+ let283 let280 let277 let274 let271 let268 let265))
(define-fun let285 () Int (* let149 let284))
(define-fun let286 () Bool (= (mod (- let285 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int fresh_pf0_is_zero_inv)
(define-fun let288 () Int (* let287 let284))
(define-fun let289 () Bool (= (mod (- let288 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Bool (and let289 let286 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244 let242 let240 let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210))
(define-fun let291 () Bool (=> let290 let61))
(define-fun let292 () Bool (not let291))
(define-fun let287!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let283!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let280!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let277!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let274!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let271!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let268!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let265!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let284!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let283!p let280!p) let277!p) let274!p) let271!p) let268!p) let265!p))
(define-fun let288!p () (Poly Int) (PMul let287!p let284!p))
(define-fun let149!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let150!p () (Poly Int) (PNeg let149!p))
(define-fun let151!p () (Poly Int) (PAdd let150!p let2!p))
(define-fun let285!p () (Poly Int) (PMul let149!p let284!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let261!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let259!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let257!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let255!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let253!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let251!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let249!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let247!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let245!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let243!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let241!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let239!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let237!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let235!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let233!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let231!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let229!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let227!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let225!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let223!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let221!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let219!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let217!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let215!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let213!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let211!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let107!p () (Poly Int) (PConst 2))
(define-fun let208!p () (Poly Int) (PMul let11!p let107!p))
(define-fun let102!p () (Poly Int) (PConst 4))
(define-fun let207!p () (Poly Int) (PMul let16!p let102!p))
(define-fun let97!p () (Poly Int) (PConst 8))
(define-fun let206!p () (Poly Int) (PMul let21!p let97!p))
(define-fun let92!p () (Poly Int) (PConst 16))
(define-fun let205!p () (Poly Int) (PMul let26!p let92!p))
(define-fun let87!p () (Poly Int) (PConst 32))
(define-fun let204!p () (Poly Int) (PMul let31!p let87!p))
(define-fun let82!p () (Poly Int) (PConst 64))
(define-fun let203!p () (Poly Int) (PMul let36!p let82!p))
(define-fun let77!p () (Poly Int) (PConst 128))
(define-fun let202!p () (Poly Int) (PMul let41!p let77!p))
(define-fun let72!p () (Poly Int) (PConst 256))
(define-fun let201!p () (Poly Int) (PMul let46!p let72!p))
(define-fun let67!p () (Poly Int) (PConst 512))
(define-fun let200!p () (Poly Int) (PMul let51!p let67!p))
(define-fun let62!p () (Poly Int) (PConst 1024))
(define-fun let199!p () (Poly Int) (PMul let56!p let62!p))
(define-fun let196!p () (Poly Int) (PConst 2048))
(define-fun let198!p () (Poly Int) (PMul let197!p let196!p))
(define-fun let193!p () (Poly Int) (PConst 4096))
(define-fun let195!p () (Poly Int) (PMul let194!p let193!p))
(define-fun let190!p () (Poly Int) (PConst 8192))
(define-fun let192!p () (Poly Int) (PMul let191!p let190!p))
(define-fun let187!p () (Poly Int) (PConst 16384))
(define-fun let189!p () (Poly Int) (PMul let188!p let187!p))
(define-fun let184!p () (Poly Int) (PConst 32768))
(define-fun let186!p () (Poly Int) (PMul let185!p let184!p))
(define-fun let181!p () (Poly Int) (PConst 65536))
(define-fun let183!p () (Poly Int) (PMul let182!p let181!p))
(define-fun let178!p () (Poly Int) (PConst 131072))
(define-fun let180!p () (Poly Int) (PMul let179!p let178!p))
(define-fun let175!p () (Poly Int) (PConst 262144))
(define-fun let177!p () (Poly Int) (PMul let176!p let175!p))
(define-fun let172!p () (Poly Int) (PConst 524288))
(define-fun let174!p () (Poly Int) (PMul let173!p let172!p))
(define-fun let169!p () (Poly Int) (PConst 1048576))
(define-fun let171!p () (Poly Int) (PMul let170!p let169!p))
(define-fun let166!p () (Poly Int) (PConst 2097152))
(define-fun let168!p () (Poly Int) (PMul let167!p let166!p))
(define-fun let163!p () (Poly Int) (PConst 4194304))
(define-fun let165!p () (Poly Int) (PMul let164!p let163!p))
(define-fun let160!p () (Poly Int) (PConst 8388608))
(define-fun let162!p () (Poly Int) (PMul let161!p let160!p))
(define-fun let157!p () (Poly Int) (PConst 16777216))
(define-fun let159!p () (Poly Int) (PMul let158!p let157!p))
(define-fun let154!p () (Poly Int) (PConst 33554432))
(define-fun let156!p () (Poly Int) (PMul let155!p let154!p))
(define-fun let209!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let208!p) let207!p) let206!p) let205!p) let204!p) let203!p) let202!p) let201!p) let200!p) let199!p) let198!p) let195!p) let192!p) let189!p) let186!p) let183!p) let180!p) let177!p) let174!p) let171!p) let168!p) let165!p) let162!p) let159!p) let156!p))
(define-fun let145!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let111!p () (Poly Int) (PMul let110!p let107!p))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let106!p () (Poly Int) (PMul let105!p let102!p))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let96!p () (Poly Int) (PMul let95!p let92!p))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let91!p () (Poly Int) (PMul let90!p let87!p))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let86!p () (Poly Int) (PMul let85!p let82!p))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let81!p () (Poly Int) (PMul let80!p let77!p))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let76!p () (Poly Int) (PMul let75!p let72!p))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let71!p () (Poly Int) (PMul let70!p let67!p))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let66!p () (Poly Int) (PMul let65!p let62!p))
(define-fun let115!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let114!p let111!p) let106!p) let101!p) let96!p) let91!p) let86!p) let81!p) let76!p) let71!p) let66!p))
(define-fun let117!p () (Poly Int) (PMul let115!p let107!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let116!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let118!p))
(define-fun let123!p () (Poly Int) (PAdd let122!p let115!p))
(define-fun let125!p () (Poly Int) (PMul let123!p let102!p))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let126!p () (Poly Int) (PAdd let125!p let124!p))
(define-fun let130!p () (Poly Int) (PMul let129!p let126!p))
(define-fun let131!p () (Poly Int) (PAdd let130!p let123!p))
(define-fun let133!p () (Poly Int) (PMul let131!p let92!p))
(define-fun let132!p () (Poly Int) (PNeg let131!p))
(define-fun let134!p () (Poly Int) (PAdd let133!p let132!p))
(define-fun let138!p () (Poly Int) (PMul let137!p let134!p))
(define-fun let139!p () (Poly Int) (PAdd let138!p let131!p))
(define-fun let141!p () (Poly Int) (PMul let139!p let72!p))
(define-fun let140!p () (Poly Int) (PNeg let139!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let140!p))
(define-fun let146!p () (Poly Int) (PMul let145!p let142!p))
(define-fun let147!p () (Poly Int) (PAdd let146!p let139!p))
(define-fun let148!p () (Poly Int) (PNeg let147!p))
(define-fun let152!p () (Poly Int) (PMul let151!p let148!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let147!p))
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
(assert let289) ; native 56
(assert let286) ; native 57
(assert let262) ; native 58
(assert let260) ; native 59
(assert let258) ; native 60
(assert let256) ; native 61
(assert let254) ; native 62
(assert let252) ; native 63
(assert let250) ; native 64
(assert let248) ; native 65
(assert let246) ; native 66
(assert let244) ; native 67
(assert let242) ; native 68
(assert let240) ; native 69
(assert let238) ; native 70
(assert let236) ; native 71
(assert let234) ; native 72
(assert let232) ; native 73
(assert let230) ; native 74
(assert let228) ; native 75
(assert let226) ; native 76
(assert let224) ; native 77
(assert let222) ; native 78
(assert let220) ; native 79
(assert let218) ; native 80
(assert let216) ; native 81
(assert let214) ; native 82
(assert let212) ; native 83
(assert let210) ; native 84
(assert (not let61)) ; native 85
; selector definitions
(assert (= sel_1 (ite let282 1 0))) ; def sel_1
(assert (= sel_2 (ite let279 1 0))) ; def sel_2
(assert (= sel_3 (ite let276 1 0))) ; def sel_3
(assert (= sel_4 (ite let273 1 0))) ; def sel_4
(assert (= sel_5 (ite let270 1 0))) ; def sel_5
(assert (= sel_6 (ite let267 1 0))) ; def sel_6
(assert (= sel_7 (ite let264 1 0))) ; def sel_7
(assert (= sel_8 (ite let144 1 0))) ; def sel_8
(assert (= sel_9 (ite let136 1 0))) ; def sel_9
(assert (= sel_10 (ite let128 1 0))) ; def sel_10
(assert (= sel_11 (ite let120 1 0))) ; def sel_11
(assert (= sel_12 (ite let113 1 0))) ; def sel_12
(assert (= sel_13 (ite let109 1 0))) ; def sel_13
(assert (= sel_14 (ite let104 1 0))) ; def sel_14
(assert (= sel_15 (ite let99 1 0))) ; def sel_15
(assert (= sel_16 (ite let94 1 0))) ; def sel_16
(assert (= sel_17 (ite let89 1 0))) ; def sel_17
(assert (= sel_18 (ite let84 1 0))) ; def sel_18
(assert (= sel_19 (ite let79 1 0))) ; def sel_19
(assert (= sel_20 (ite let74 1 0))) ; def sel_20
(assert (= sel_21 (ite let69 1 0))) ; def sel_21
(assert (= sel_22 (ite let64 1 0))) ; def sel_22
; algebraic part
(assert (eqmodP1 let288!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let285!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let261!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let259!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let257!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let255!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let253!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let251!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let249!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let247!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let245!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let243!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let241!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let239!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let237!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let235!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let233!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let231!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let229!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let227!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let225!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let223!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let221!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let219!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let217!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let215!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let213!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let211!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let209!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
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
