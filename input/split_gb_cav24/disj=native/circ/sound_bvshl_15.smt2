; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvshl_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 33/33/33/33 disj 0/0/0/0 neg 1/0/1/0 other 64/0/64/0; selectors 30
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
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun b () (_ BitVec 15))
(declare-fun a () (_ BitVec 15))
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
(declare-fun fresh_pf17_shift_bit15 () Int)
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
(define-fun let0 () Int fresh_pf16_shift_bit14)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 15) b)
(define-fun let5 () (_ BitVec 15) a)
(define-fun let6 () (_ BitVec 15) (bvshl let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf15_shift_bit13)
(define-fun let12 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf14_shift_bit12)
(define-fun let17 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf13_shift_bit11)
(define-fun let22 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf12_shift_bit10)
(define-fun let27 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf11_shift_bit9)
(define-fun let32 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf10_shift_bit8)
(define-fun let37 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf8_shift_bit6)
(define-fun let47 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf7_shift_bit5)
(define-fun let52 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf6_shift_bit4)
(define-fun let57 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf5_shift_bit3)
(define-fun let62 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf4_shift_bit2)
(define-fun let67 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf3_shift_bit1)
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf2_shift_bit0)
(define-fun let77 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Bool (and let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let82 () Int 16384)
(define-fun let83 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let84 () Bool (= let83 let3))
(define-fun let85 () Int (ite let84 let82 let1))
(define-fun let86 () Int 8192)
(define-fun let87 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let86 let1))
(define-fun let90 () Int 4096)
(define-fun let91 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let90 let1))
(define-fun let94 () Int 2048)
(define-fun let95 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let96 () Bool (= let95 let3))
(define-fun let97 () Int (ite let96 let94 let1))
(define-fun let98 () Int 1024)
(define-fun let99 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let100 () Bool (= let99 let3))
(define-fun let101 () Int (ite let100 let98 let1))
(define-fun let102 () Int 512)
(define-fun let103 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let102 let1))
(define-fun let106 () Int 256)
(define-fun let107 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let106 let1))
(define-fun let110 () Int 128)
(define-fun let111 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let112 () Bool (= let111 let3))
(define-fun let113 () Int (ite let112 let110 let1))
(define-fun let114 () Int 64)
(define-fun let115 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let116 () Bool (= let115 let3))
(define-fun let117 () Int (ite let116 let114 let1))
(define-fun let118 () Int 32)
(define-fun let119 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let120 () Bool (= let119 let3))
(define-fun let121 () Int (ite let120 let118 let1))
(define-fun let122 () Int 16)
(define-fun let123 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let122 let1))
(define-fun let126 () Int 8)
(define-fun let127 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let126 let1))
(define-fun let130 () Int 4)
(define-fun let131 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let132 () Bool (= let131 let3))
(define-fun let133 () Int (ite let132 let130 let1))
(define-fun let134 () Int 2)
(define-fun let135 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let134 let1))
(define-fun let138 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let2 let1))
(define-fun let141 () Int (+ let140 let137 let133 let129 let125 let121 let117 let113 let109 let105 let101 let97 let93 let89 let85))
(define-fun let142 () Int (- let141))
(define-fun let143 () Int (* let141 let134))
(define-fun let144 () Int (+ let143 let142))
(define-fun let145 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let2 let1))
(define-fun let148 () Int (* let147 let144))
(define-fun let149 () Int (+ let148 let141))
(define-fun let150 () Int (- let149))
(define-fun let151 () Int (* let149 let130))
(define-fun let152 () Int (+ let151 let150))
(define-fun let153 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let2 let1))
(define-fun let156 () Int (* let155 let152))
(define-fun let157 () Int (+ let156 let149))
(define-fun let158 () Int (- let157))
(define-fun let159 () Int (* let157 let122))
(define-fun let160 () Int (+ let159 let158))
(define-fun let161 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let162 () Bool (= let161 let3))
(define-fun let163 () Int (ite let162 let2 let1))
(define-fun let164 () Int (* let163 let160))
(define-fun let165 () Int (+ let164 let157))
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (* let165 let106))
(define-fun let168 () Int (+ let167 let166))
(define-fun let169 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let2 let1))
(define-fun let172 () Int (* let171 let168))
(define-fun let173 () Int (+ let172 let165))
(define-fun let174 () Int (- let173))
(define-fun let175 () Int fresh_pf1_is_zero)
(define-fun let176 () Int (- let175))
(define-fun let177 () Int (+ let176 let2))
(define-fun let178 () Int (* let177 let174))
(define-fun let179 () Int (+ let178 let173))
(define-fun let180 () Int 536870912)
(define-fun let181 () Int fresh_pf31_shift_bit29)
(define-fun let182 () Int (* let181 let180))
(define-fun let183 () Int 268435456)
(define-fun let184 () Int fresh_pf30_shift_bit28)
(define-fun let185 () Int (* let184 let183))
(define-fun let186 () Int 134217728)
(define-fun let187 () Int fresh_pf29_shift_bit27)
(define-fun let188 () Int (* let187 let186))
(define-fun let189 () Int 67108864)
(define-fun let190 () Int fresh_pf28_shift_bit26)
(define-fun let191 () Int (* let190 let189))
(define-fun let192 () Int 33554432)
(define-fun let193 () Int fresh_pf27_shift_bit25)
(define-fun let194 () Int (* let193 let192))
(define-fun let195 () Int 16777216)
(define-fun let196 () Int fresh_pf26_shift_bit24)
(define-fun let197 () Int (* let196 let195))
(define-fun let198 () Int 8388608)
(define-fun let199 () Int fresh_pf25_shift_bit23)
(define-fun let200 () Int (* let199 let198))
(define-fun let201 () Int 4194304)
(define-fun let202 () Int fresh_pf24_shift_bit22)
(define-fun let203 () Int (* let202 let201))
(define-fun let204 () Int 2097152)
(define-fun let205 () Int fresh_pf23_shift_bit21)
(define-fun let206 () Int (* let205 let204))
(define-fun let207 () Int 1048576)
(define-fun let208 () Int fresh_pf22_shift_bit20)
(define-fun let209 () Int (* let208 let207))
(define-fun let210 () Int 524288)
(define-fun let211 () Int fresh_pf21_shift_bit19)
(define-fun let212 () Int (* let211 let210))
(define-fun let213 () Int 262144)
(define-fun let214 () Int fresh_pf20_shift_bit18)
(define-fun let215 () Int (* let214 let213))
(define-fun let216 () Int 131072)
(define-fun let217 () Int fresh_pf19_shift_bit17)
(define-fun let218 () Int (* let217 let216))
(define-fun let219 () Int 65536)
(define-fun let220 () Int fresh_pf18_shift_bit16)
(define-fun let221 () Int (* let220 let219))
(define-fun let222 () Int 32768)
(define-fun let223 () Int fresh_pf17_shift_bit15)
(define-fun let224 () Int (* let223 let222))
(define-fun let225 () Int (* let0 let82))
(define-fun let226 () Int (* let11 let86))
(define-fun let227 () Int (* let16 let90))
(define-fun let228 () Int (* let21 let94))
(define-fun let229 () Int (* let26 let98))
(define-fun let230 () Int (* let31 let102))
(define-fun let231 () Int (* let36 let106))
(define-fun let232 () Int (* let41 let110))
(define-fun let233 () Int (* let46 let114))
(define-fun let234 () Int (* let51 let118))
(define-fun let235 () Int (* let56 let122))
(define-fun let236 () Int (* let61 let126))
(define-fun let237 () Int (* let66 let130))
(define-fun let238 () Int (* let71 let134))
(define-fun let239 () Int (+ let76 let238 let237 let236 let235 let234 let233 let232 let231 let230 let229 let228 let227 let226 let225 let224 let221 let218 let215 let212 let209 let206 let203 let200 let197 let194 let191 let188 let185 let182))
(define-fun let240 () Bool (= (mod (- let239 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Int (* let181 let181))
(define-fun let242 () Bool (= (mod (- let241 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let184 let184))
(define-fun let244 () Bool (= (mod (- let243 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let187 let187))
(define-fun let246 () Bool (= (mod (- let245 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let190 let190))
(define-fun let248 () Bool (= (mod (- let247 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let193 let193))
(define-fun let250 () Bool (= (mod (- let249 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let196 let196))
(define-fun let252 () Bool (= (mod (- let251 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let199 let199))
(define-fun let254 () Bool (= (mod (- let253 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let202 let202))
(define-fun let256 () Bool (= (mod (- let255 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let205 let205))
(define-fun let258 () Bool (= (mod (- let257 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (* let208 let208))
(define-fun let260 () Bool (= (mod (- let259 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let211 let211))
(define-fun let262 () Bool (= (mod (- let261 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (* let214 let214))
(define-fun let264 () Bool (= (mod (- let263 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let217 let217))
(define-fun let266 () Bool (= (mod (- let265 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Int (* let220 let220))
(define-fun let268 () Bool (= (mod (- let267 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int (* let223 let223))
(define-fun let270 () Bool (= (mod (- let269 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let0 let0))
(define-fun let272 () Bool (= (mod (- let271 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let11 let11))
(define-fun let274 () Bool (= (mod (- let273 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let16 let16))
(define-fun let276 () Bool (= (mod (- let275 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let21 let21))
(define-fun let278 () Bool (= (mod (- let277 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let26 let26))
(define-fun let280 () Bool (= (mod (- let279 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let31 let31))
(define-fun let282 () Bool (= (mod (- let281 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let36 let36))
(define-fun let284 () Bool (= (mod (- let283 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let41 let41))
(define-fun let286 () Bool (= (mod (- let285 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let46 let46))
(define-fun let288 () Bool (= (mod (- let287 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let51 let51))
(define-fun let290 () Bool (= (mod (- let289 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let56 let56))
(define-fun let292 () Bool (= (mod (- let291 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let61 let61))
(define-fun let294 () Bool (= (mod (- let293 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let66 let66))
(define-fun let296 () Bool (= (mod (- let295 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let71 let71))
(define-fun let298 () Bool (= (mod (- let297 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let76 let76))
(define-fun let300 () Bool (= (mod (- let299 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let302 () Bool (= let301 let3))
(define-fun let303 () Int (ite let302 let2 let1))
(define-fun let304 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let305 () Bool (= let304 let3))
(define-fun let306 () Int (ite let305 let2 let1))
(define-fun let307 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let308 () Bool (= let307 let3))
(define-fun let309 () Int (ite let308 let2 let1))
(define-fun let310 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let311 () Bool (= let310 let3))
(define-fun let312 () Int (ite let311 let2 let1))
(define-fun let313 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let314 () Bool (= let313 let3))
(define-fun let315 () Int (ite let314 let2 let1))
(define-fun let316 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let317 () Bool (= let316 let3))
(define-fun let318 () Int (ite let317 let2 let1))
(define-fun let319 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let320 () Bool (= let319 let3))
(define-fun let321 () Int (ite let320 let2 let1))
(define-fun let322 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let323 () Bool (= let322 let3))
(define-fun let324 () Int (ite let323 let2 let1))
(define-fun let325 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let326 () Bool (= let325 let3))
(define-fun let327 () Int (ite let326 let2 let1))
(define-fun let328 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let329 () Bool (= let328 let3))
(define-fun let330 () Int (ite let329 let2 let1))
(define-fun let331 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let332 () Bool (= let331 let3))
(define-fun let333 () Int (ite let332 let2 let1))
(define-fun let334 () Int (+ let333 let330 let327 let324 let321 let318 let315 let312 let309 let306 let303))
(define-fun let335 () Int (* let175 let334))
(define-fun let336 () Bool (= (mod (- let335 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let337 () Int fresh_pf0_is_zero_inv)
(define-fun let338 () Int (* let337 let334))
(define-fun let339 () Bool (= (mod (- let338 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Bool (and let339 let336 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272 let270 let268 let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244 let242 let240))
(define-fun let341 () Bool (=> let340 let81))
(define-fun let342 () Bool (not let341))
(define-fun let337!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let333!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let330!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let327!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let324!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let321!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let318!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let315!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let312!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let309!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let306!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let303!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let334!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let333!p let330!p) let327!p) let324!p) let321!p) let318!p) let315!p) let312!p) let309!p) let306!p) let303!p))
(define-fun let338!p () (Poly Int) (PMul let337!p let334!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let176!p () (Poly Int) (PNeg let175!p))
(define-fun let177!p () (Poly Int) (PAdd let176!p let2!p))
(define-fun let335!p () (Poly Int) (PMul let175!p let334!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let299!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let297!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let295!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let293!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let291!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let289!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let287!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let285!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let283!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let281!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let279!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let277!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let275!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let273!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let271!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let223!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let269!p () (Poly Int) (PMul let223!p let223!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let267!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let217!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let265!p () (Poly Int) (PMul let217!p let217!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let263!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let211!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let261!p () (Poly Int) (PMul let211!p let211!p))
(define-fun let208!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let259!p () (Poly Int) (PMul let208!p let208!p))
(define-fun let205!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let257!p () (Poly Int) (PMul let205!p let205!p))
(define-fun let202!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let255!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let253!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let251!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let249!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let247!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let245!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let243!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf31_shift_bit29))
(define-fun let241!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let134!p () (Poly Int) (PConst 2))
(define-fun let238!p () (Poly Int) (PMul let71!p let134!p))
(define-fun let130!p () (Poly Int) (PConst 4))
(define-fun let237!p () (Poly Int) (PMul let66!p let130!p))
(define-fun let126!p () (Poly Int) (PConst 8))
(define-fun let236!p () (Poly Int) (PMul let61!p let126!p))
(define-fun let122!p () (Poly Int) (PConst 16))
(define-fun let235!p () (Poly Int) (PMul let56!p let122!p))
(define-fun let118!p () (Poly Int) (PConst 32))
(define-fun let234!p () (Poly Int) (PMul let51!p let118!p))
(define-fun let114!p () (Poly Int) (PConst 64))
(define-fun let233!p () (Poly Int) (PMul let46!p let114!p))
(define-fun let110!p () (Poly Int) (PConst 128))
(define-fun let232!p () (Poly Int) (PMul let41!p let110!p))
(define-fun let106!p () (Poly Int) (PConst 256))
(define-fun let231!p () (Poly Int) (PMul let36!p let106!p))
(define-fun let102!p () (Poly Int) (PConst 512))
(define-fun let230!p () (Poly Int) (PMul let31!p let102!p))
(define-fun let98!p () (Poly Int) (PConst 1024))
(define-fun let229!p () (Poly Int) (PMul let26!p let98!p))
(define-fun let94!p () (Poly Int) (PConst 2048))
(define-fun let228!p () (Poly Int) (PMul let21!p let94!p))
(define-fun let90!p () (Poly Int) (PConst 4096))
(define-fun let227!p () (Poly Int) (PMul let16!p let90!p))
(define-fun let86!p () (Poly Int) (PConst 8192))
(define-fun let226!p () (Poly Int) (PMul let11!p let86!p))
(define-fun let82!p () (Poly Int) (PConst 16384))
(define-fun let225!p () (Poly Int) (PMul let0!p let82!p))
(define-fun let222!p () (Poly Int) (PConst 32768))
(define-fun let224!p () (Poly Int) (PMul let223!p let222!p))
(define-fun let219!p () (Poly Int) (PConst 65536))
(define-fun let221!p () (Poly Int) (PMul let220!p let219!p))
(define-fun let216!p () (Poly Int) (PConst 131072))
(define-fun let218!p () (Poly Int) (PMul let217!p let216!p))
(define-fun let213!p () (Poly Int) (PConst 262144))
(define-fun let215!p () (Poly Int) (PMul let214!p let213!p))
(define-fun let210!p () (Poly Int) (PConst 524288))
(define-fun let212!p () (Poly Int) (PMul let211!p let210!p))
(define-fun let207!p () (Poly Int) (PConst 1048576))
(define-fun let209!p () (Poly Int) (PMul let208!p let207!p))
(define-fun let204!p () (Poly Int) (PConst 2097152))
(define-fun let206!p () (Poly Int) (PMul let205!p let204!p))
(define-fun let201!p () (Poly Int) (PConst 4194304))
(define-fun let203!p () (Poly Int) (PMul let202!p let201!p))
(define-fun let198!p () (Poly Int) (PConst 8388608))
(define-fun let200!p () (Poly Int) (PMul let199!p let198!p))
(define-fun let195!p () (Poly Int) (PConst 16777216))
(define-fun let197!p () (Poly Int) (PMul let196!p let195!p))
(define-fun let192!p () (Poly Int) (PConst 33554432))
(define-fun let194!p () (Poly Int) (PMul let193!p let192!p))
(define-fun let189!p () (Poly Int) (PConst 67108864))
(define-fun let191!p () (Poly Int) (PMul let190!p let189!p))
(define-fun let186!p () (Poly Int) (PConst 134217728))
(define-fun let188!p () (Poly Int) (PMul let187!p let186!p))
(define-fun let183!p () (Poly Int) (PConst 268435456))
(define-fun let185!p () (Poly Int) (PMul let184!p let183!p))
(define-fun let180!p () (Poly Int) (PConst 536870912))
(define-fun let182!p () (Poly Int) (PMul let181!p let180!p))
(define-fun let239!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let76!p let238!p) let237!p) let236!p) let235!p) let234!p) let233!p) let232!p) let231!p) let230!p) let229!p) let228!p) let227!p) let226!p) let225!p) let224!p) let221!p) let218!p) let215!p) let212!p) let209!p) let206!p) let203!p) let200!p) let197!p) let194!p) let191!p) let188!p) let185!p) let182!p))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let163!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_17) let134!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let133!p () (Poly Int) (PAdd (PMul (PConst sel_18) let130!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_19) let126!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_20) let122!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_21) let118!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_22) let114!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_23) let110!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_24) let106!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_25) let102!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_26) let98!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_27) let94!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_28) let90!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_29) let86!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_30) let82!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let140!p let137!p) let133!p) let129!p) let125!p) let121!p) let117!p) let113!p) let109!p) let105!p) let101!p) let97!p) let93!p) let89!p) let85!p))
(define-fun let143!p () (Poly Int) (PMul let141!p let134!p))
(define-fun let142!p () (Poly Int) (PNeg let141!p))
(define-fun let144!p () (Poly Int) (PAdd let143!p let142!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let144!p))
(define-fun let149!p () (Poly Int) (PAdd let148!p let141!p))
(define-fun let151!p () (Poly Int) (PMul let149!p let130!p))
(define-fun let150!p () (Poly Int) (PNeg let149!p))
(define-fun let152!p () (Poly Int) (PAdd let151!p let150!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let152!p))
(define-fun let157!p () (Poly Int) (PAdd let156!p let149!p))
(define-fun let159!p () (Poly Int) (PMul let157!p let122!p))
(define-fun let158!p () (Poly Int) (PNeg let157!p))
(define-fun let160!p () (Poly Int) (PAdd let159!p let158!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let160!p))
(define-fun let165!p () (Poly Int) (PAdd let164!p let157!p))
(define-fun let167!p () (Poly Int) (PMul let165!p let106!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let168!p () (Poly Int) (PAdd let167!p let166!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let168!p))
(define-fun let173!p () (Poly Int) (PAdd let172!p let165!p))
(define-fun let174!p () (Poly Int) (PNeg let173!p))
(define-fun let178!p () (Poly Int) (PMul let177!p let174!p))
(define-fun let179!p () (Poly Int) (PAdd let178!p let173!p))
; native part
(assert (>= fresh_pf16_shift_bit14 0)) ; native 0
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf15_shift_bit13 0)) ; native 2
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf14_shift_bit12 0)) ; native 4
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf13_shift_bit11 0)) ; native 6
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf12_shift_bit10 0)) ; native 8
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf11_shift_bit9 0)) ; native 10
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf10_shift_bit8 0)) ; native 12
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_shift_bit7 0)) ; native 14
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf8_shift_bit6 0)) ; native 16
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf7_shift_bit5 0)) ; native 18
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf6_shift_bit4 0)) ; native 20
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf5_shift_bit3 0)) ; native 22
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf4_shift_bit2 0)) ; native 24
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf3_shift_bit1 0)) ; native 26
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf2_shift_bit0 0)) ; native 28
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf1_is_zero 0)) ; native 30
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf31_shift_bit29 0)) ; native 32
(assert (< fresh_pf31_shift_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf30_shift_bit28 0)) ; native 34
(assert (< fresh_pf30_shift_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf29_shift_bit27 0)) ; native 36
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf28_shift_bit26 0)) ; native 38
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf27_shift_bit25 0)) ; native 40
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf26_shift_bit24 0)) ; native 42
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf25_shift_bit23 0)) ; native 44
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf24_shift_bit22 0)) ; native 46
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf23_shift_bit21 0)) ; native 48
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf22_shift_bit20 0)) ; native 50
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf21_shift_bit19 0)) ; native 52
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf20_shift_bit18 0)) ; native 54
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf19_shift_bit17 0)) ; native 56
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf18_shift_bit16 0)) ; native 58
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf17_shift_bit15 0)) ; native 60
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 62
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let339) ; native 64
(assert let336) ; native 65
(assert let300) ; native 66
(assert let298) ; native 67
(assert let296) ; native 68
(assert let294) ; native 69
(assert let292) ; native 70
(assert let290) ; native 71
(assert let288) ; native 72
(assert let286) ; native 73
(assert let284) ; native 74
(assert let282) ; native 75
(assert let280) ; native 76
(assert let278) ; native 77
(assert let276) ; native 78
(assert let274) ; native 79
(assert let272) ; native 80
(assert let270) ; native 81
(assert let268) ; native 82
(assert let266) ; native 83
(assert let264) ; native 84
(assert let262) ; native 85
(assert let260) ; native 86
(assert let258) ; native 87
(assert let256) ; native 88
(assert let254) ; native 89
(assert let252) ; native 90
(assert let250) ; native 91
(assert let248) ; native 92
(assert let246) ; native 93
(assert let244) ; native 94
(assert let242) ; native 95
(assert let240) ; native 96
(assert (not let81)) ; native 97
; selector definitions
(assert (= sel_1 (ite let332 1 0))) ; def sel_1
(assert (= sel_2 (ite let329 1 0))) ; def sel_2
(assert (= sel_3 (ite let326 1 0))) ; def sel_3
(assert (= sel_4 (ite let323 1 0))) ; def sel_4
(assert (= sel_5 (ite let320 1 0))) ; def sel_5
(assert (= sel_6 (ite let317 1 0))) ; def sel_6
(assert (= sel_7 (ite let314 1 0))) ; def sel_7
(assert (= sel_8 (ite let311 1 0))) ; def sel_8
(assert (= sel_9 (ite let308 1 0))) ; def sel_9
(assert (= sel_10 (ite let305 1 0))) ; def sel_10
(assert (= sel_11 (ite let302 1 0))) ; def sel_11
(assert (= sel_12 (ite let170 1 0))) ; def sel_12
(assert (= sel_13 (ite let162 1 0))) ; def sel_13
(assert (= sel_14 (ite let154 1 0))) ; def sel_14
(assert (= sel_15 (ite let146 1 0))) ; def sel_15
(assert (= sel_16 (ite let139 1 0))) ; def sel_16
(assert (= sel_17 (ite let136 1 0))) ; def sel_17
(assert (= sel_18 (ite let132 1 0))) ; def sel_18
(assert (= sel_19 (ite let128 1 0))) ; def sel_19
(assert (= sel_20 (ite let124 1 0))) ; def sel_20
(assert (= sel_21 (ite let120 1 0))) ; def sel_21
(assert (= sel_22 (ite let116 1 0))) ; def sel_22
(assert (= sel_23 (ite let112 1 0))) ; def sel_23
(assert (= sel_24 (ite let108 1 0))) ; def sel_24
(assert (= sel_25 (ite let104 1 0))) ; def sel_25
(assert (= sel_26 (ite let100 1 0))) ; def sel_26
(assert (= sel_27 (ite let96 1 0))) ; def sel_27
(assert (= sel_28 (ite let92 1 0))) ; def sel_28
(assert (= sel_29 (ite let88 1 0))) ; def sel_29
(assert (= sel_30 (ite let84 1 0))) ; def sel_30
; algebraic part
(assert (eqmodP1 let338!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let335!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let299!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let297!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let295!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let293!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let291!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let289!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let287!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let285!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let283!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let281!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let279!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let277!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let275!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let273!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let271!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let269!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let267!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let265!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let263!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let261!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let259!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let257!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let255!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let253!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let251!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let249!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let247!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let245!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let243!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let241!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let239!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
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
(check-sat)
(exit)
