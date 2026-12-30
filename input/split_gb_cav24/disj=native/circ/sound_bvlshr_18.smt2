; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvlshr_18.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 52/52/52/52 disj 0/0/0/0 neg 1/0/1/0 other 102/0/102/0; selectors 36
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
(declare-fun b () (_ BitVec 18))
(declare-fun a () (_ BitVec 18))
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
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun fresh_pf17_shift_bit15 () Int)
(declare-fun fresh_pf18_shift_bit16 () Int)
(declare-fun fresh_pf19_shift_bit17 () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf50_shift_bit48 () Int)
(declare-fun fresh_pf49_shift_bit47 () Int)
(declare-fun fresh_pf48_shift_bit46 () Int)
(declare-fun fresh_pf47_shift_bit45 () Int)
(declare-fun fresh_pf46_shift_bit44 () Int)
(declare-fun fresh_pf45_shift_bit43 () Int)
(declare-fun fresh_pf44_shift_bit42 () Int)
(declare-fun fresh_pf43_shift_bit41 () Int)
(declare-fun fresh_pf42_shift_bit40 () Int)
(declare-fun fresh_pf41_shift_bit39 () Int)
(declare-fun fresh_pf40_shift_bit38 () Int)
(declare-fun fresh_pf39_shift_bit37 () Int)
(declare-fun fresh_pf38_shift_bit36 () Int)
(declare-fun fresh_pf37_shift_bit35 () Int)
(declare-fun fresh_pf36_shift_bit34 () Int)
(declare-fun fresh_pf35_shift_bit33 () Int)
(declare-fun fresh_pf34_shift_bit32 () Int)
(declare-fun fresh_pf33_shift_bit31 () Int)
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
(declare-fun sel_33 () Int)
(declare-fun sel_34 () Int)
(declare-fun sel_35 () Int)
(declare-fun sel_36 () Int)
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 18) b)
(define-fun let5 () (_ BitVec 18) a)
(define-fun let6 () (_ BitVec 18) (bvlshr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf13_shift_bit11)
(define-fun let62 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_shift_bit12)
(define-fun let67 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf15_shift_bit13)
(define-fun let72 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf16_shift_bit14)
(define-fun let77 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf17_shift_bit15)
(define-fun let82 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf18_shift_bit16)
(define-fun let87 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf19_shift_bit17)
(define-fun let92 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (and let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let97 () Int 131072)
(define-fun let98 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let2 let1))
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Int 65536)
(define-fun let103 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let2 let1))
(define-fun let106 () Int (* let105 let102))
(define-fun let107 () Int 32768)
(define-fun let108 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let2 let1))
(define-fun let111 () Int (* let110 let107))
(define-fun let112 () Int 16384)
(define-fun let113 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let114 () Bool (= let113 let3))
(define-fun let115 () Int (ite let114 let2 let1))
(define-fun let116 () Int (* let115 let112))
(define-fun let117 () Int 8192)
(define-fun let118 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let2 let1))
(define-fun let121 () Int (* let120 let117))
(define-fun let122 () Int 4096)
(define-fun let123 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let2 let1))
(define-fun let126 () Int (* let125 let122))
(define-fun let127 () Int 2048)
(define-fun let128 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let129 () Bool (= let128 let3))
(define-fun let130 () Int (ite let129 let2 let1))
(define-fun let131 () Int (* let130 let127))
(define-fun let132 () Int 1024)
(define-fun let133 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let2 let1))
(define-fun let136 () Int (* let135 let132))
(define-fun let137 () Int 512)
(define-fun let138 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let2 let1))
(define-fun let141 () Int (* let140 let137))
(define-fun let142 () Int 256)
(define-fun let143 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let144 () Bool (= let143 let3))
(define-fun let145 () Int (ite let144 let2 let1))
(define-fun let146 () Int (* let145 let142))
(define-fun let147 () Int 128)
(define-fun let148 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let149 () Bool (= let148 let3))
(define-fun let150 () Int (ite let149 let2 let1))
(define-fun let151 () Int (* let150 let147))
(define-fun let152 () Int 64)
(define-fun let153 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let2 let1))
(define-fun let156 () Int (* let155 let152))
(define-fun let157 () Int 32)
(define-fun let158 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let159 () Bool (= let158 let3))
(define-fun let160 () Int (ite let159 let2 let1))
(define-fun let161 () Int (* let160 let157))
(define-fun let162 () Int 16)
(define-fun let163 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let164 () Bool (= let163 let3))
(define-fun let165 () Int (ite let164 let2 let1))
(define-fun let166 () Int (* let165 let162))
(define-fun let167 () Int 8)
(define-fun let168 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let169 () Bool (= let168 let3))
(define-fun let170 () Int (ite let169 let2 let1))
(define-fun let171 () Int (* let170 let167))
(define-fun let172 () Int 4)
(define-fun let173 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let174 () Bool (= let173 let3))
(define-fun let175 () Int (ite let174 let2 let1))
(define-fun let176 () Int (* let175 let172))
(define-fun let177 () Int 2)
(define-fun let178 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let2 let1))
(define-fun let181 () Int (* let180 let177))
(define-fun let182 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let183 () Bool (= let182 let3))
(define-fun let184 () Int (ite let183 let2 let1))
(define-fun let185 () Int (+ let184 let181 let176 let171 let166 let161 let156 let151 let146 let141 let136 let131 let126 let121 let116 let111 let106 let101))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (* let185 let177))
(define-fun let188 () Int (+ let187 let186))
(define-fun let189 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let190 () Bool (= let189 let3))
(define-fun let191 () Int (ite let190 let2 let1))
(define-fun let192 () Int (* let191 let188))
(define-fun let193 () Int (+ let192 let185))
(define-fun let194 () Int (- let193))
(define-fun let195 () Int (* let193 let172))
(define-fun let196 () Int (+ let195 let194))
(define-fun let197 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let198 () Bool (= let197 let3))
(define-fun let199 () Int (ite let198 let2 let1))
(define-fun let200 () Int (* let199 let196))
(define-fun let201 () Int (+ let200 let193))
(define-fun let202 () Int (- let201))
(define-fun let203 () Int (* let201 let162))
(define-fun let204 () Int (+ let203 let202))
(define-fun let205 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let206 () Bool (= let205 let3))
(define-fun let207 () Int (ite let206 let2 let1))
(define-fun let208 () Int (* let207 let204))
(define-fun let209 () Int (+ let208 let201))
(define-fun let210 () Int (- let209))
(define-fun let211 () Int (* let209 let142))
(define-fun let212 () Int (+ let211 let210))
(define-fun let213 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let214 () Bool (= let213 let3))
(define-fun let215 () Int (ite let214 let2 let1))
(define-fun let216 () Int (* let215 let212))
(define-fun let217 () Int (+ let216 let209))
(define-fun let218 () Int (- let217))
(define-fun let219 () Int (* let217 let102))
(define-fun let220 () Int (+ let219 let218))
(define-fun let221 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let222 () Bool (= let221 let3))
(define-fun let223 () Int (ite let222 let2 let1))
(define-fun let224 () Int (* let223 let220))
(define-fun let225 () Int (+ let224 let217))
(define-fun let226 () Int (- let225))
(define-fun let227 () Int fresh_pf1_is_zero)
(define-fun let228 () Int (- let227))
(define-fun let229 () Int (+ let228 let2))
(define-fun let230 () Int (* let229 let226))
(define-fun let231 () Int (+ let230 let225))
(define-fun let232 () Int 281474976710656)
(define-fun let233 () Int fresh_pf50_shift_bit48)
(define-fun let234 () Int (* let233 let232))
(define-fun let235 () Int 140737488355328)
(define-fun let236 () Int fresh_pf49_shift_bit47)
(define-fun let237 () Int (* let236 let235))
(define-fun let238 () Int 70368744177664)
(define-fun let239 () Int fresh_pf48_shift_bit46)
(define-fun let240 () Int (* let239 let238))
(define-fun let241 () Int 35184372088832)
(define-fun let242 () Int fresh_pf47_shift_bit45)
(define-fun let243 () Int (* let242 let241))
(define-fun let244 () Int 17592186044416)
(define-fun let245 () Int fresh_pf46_shift_bit44)
(define-fun let246 () Int (* let245 let244))
(define-fun let247 () Int 8796093022208)
(define-fun let248 () Int fresh_pf45_shift_bit43)
(define-fun let249 () Int (* let248 let247))
(define-fun let250 () Int 4398046511104)
(define-fun let251 () Int fresh_pf44_shift_bit42)
(define-fun let252 () Int (* let251 let250))
(define-fun let253 () Int 2199023255552)
(define-fun let254 () Int fresh_pf43_shift_bit41)
(define-fun let255 () Int (* let254 let253))
(define-fun let256 () Int 1099511627776)
(define-fun let257 () Int fresh_pf42_shift_bit40)
(define-fun let258 () Int (* let257 let256))
(define-fun let259 () Int 549755813888)
(define-fun let260 () Int fresh_pf41_shift_bit39)
(define-fun let261 () Int (* let260 let259))
(define-fun let262 () Int 274877906944)
(define-fun let263 () Int fresh_pf40_shift_bit38)
(define-fun let264 () Int (* let263 let262))
(define-fun let265 () Int 137438953472)
(define-fun let266 () Int fresh_pf39_shift_bit37)
(define-fun let267 () Int (* let266 let265))
(define-fun let268 () Int 68719476736)
(define-fun let269 () Int fresh_pf38_shift_bit36)
(define-fun let270 () Int (* let269 let268))
(define-fun let271 () Int 34359738368)
(define-fun let272 () Int fresh_pf37_shift_bit35)
(define-fun let273 () Int (* let272 let271))
(define-fun let274 () Int 17179869184)
(define-fun let275 () Int fresh_pf36_shift_bit34)
(define-fun let276 () Int (* let275 let274))
(define-fun let277 () Int 8589934592)
(define-fun let278 () Int fresh_pf35_shift_bit33)
(define-fun let279 () Int (* let278 let277))
(define-fun let280 () Int 4294967296)
(define-fun let281 () Int fresh_pf34_shift_bit32)
(define-fun let282 () Int (* let281 let280))
(define-fun let283 () Int 2147483648)
(define-fun let284 () Int fresh_pf33_shift_bit31)
(define-fun let285 () Int (* let284 let283))
(define-fun let286 () Int 1073741824)
(define-fun let287 () Int fresh_pf32_shift_bit30)
(define-fun let288 () Int (* let287 let286))
(define-fun let289 () Int 536870912)
(define-fun let290 () Int fresh_pf31_shift_bit29)
(define-fun let291 () Int (* let290 let289))
(define-fun let292 () Int 268435456)
(define-fun let293 () Int fresh_pf30_shift_bit28)
(define-fun let294 () Int (* let293 let292))
(define-fun let295 () Int 134217728)
(define-fun let296 () Int fresh_pf29_shift_bit27)
(define-fun let297 () Int (* let296 let295))
(define-fun let298 () Int 67108864)
(define-fun let299 () Int fresh_pf28_shift_bit26)
(define-fun let300 () Int (* let299 let298))
(define-fun let301 () Int 33554432)
(define-fun let302 () Int fresh_pf27_shift_bit25)
(define-fun let303 () Int (* let302 let301))
(define-fun let304 () Int 16777216)
(define-fun let305 () Int fresh_pf26_shift_bit24)
(define-fun let306 () Int (* let305 let304))
(define-fun let307 () Int 8388608)
(define-fun let308 () Int fresh_pf25_shift_bit23)
(define-fun let309 () Int (* let308 let307))
(define-fun let310 () Int 4194304)
(define-fun let311 () Int fresh_pf24_shift_bit22)
(define-fun let312 () Int (* let311 let310))
(define-fun let313 () Int 2097152)
(define-fun let314 () Int fresh_pf23_shift_bit21)
(define-fun let315 () Int (* let314 let313))
(define-fun let316 () Int 1048576)
(define-fun let317 () Int fresh_pf22_shift_bit20)
(define-fun let318 () Int (* let317 let316))
(define-fun let319 () Int 524288)
(define-fun let320 () Int fresh_pf21_shift_bit19)
(define-fun let321 () Int (* let320 let319))
(define-fun let322 () Int 262144)
(define-fun let323 () Int fresh_pf20_shift_bit18)
(define-fun let324 () Int (* let323 let322))
(define-fun let325 () Int (* let91 let97))
(define-fun let326 () Int (* let86 let102))
(define-fun let327 () Int (* let81 let107))
(define-fun let328 () Int (* let76 let112))
(define-fun let329 () Int (* let71 let117))
(define-fun let330 () Int (* let66 let122))
(define-fun let331 () Int (* let61 let127))
(define-fun let332 () Int (* let56 let132))
(define-fun let333 () Int (* let51 let137))
(define-fun let334 () Int (* let46 let142))
(define-fun let335 () Int (* let41 let147))
(define-fun let336 () Int (* let36 let152))
(define-fun let337 () Int (* let31 let157))
(define-fun let338 () Int (* let26 let162))
(define-fun let339 () Int (* let21 let167))
(define-fun let340 () Int (* let16 let172))
(define-fun let341 () Int (* let11 let177))
(define-fun let342 () Int (+ let0 let341 let340 let339 let338 let337 let336 let335 let334 let333 let332 let331 let330 let329 let328 let327 let326 let325 let324 let321 let318 let315 let312 let309 let306 let303 let300 let297 let294 let291 let288 let285 let282 let279 let276 let273 let270 let267 let264 let261 let258 let255 let252 let249 let246 let243 let240 let237 let234))
(define-fun let343 () Bool (= (mod (- let342 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Int (* let233 let233))
(define-fun let345 () Bool (= (mod (- let344 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Int (* let236 let236))
(define-fun let347 () Bool (= (mod (- let346 let236) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let348 () Int (* let239 let239))
(define-fun let349 () Bool (= (mod (- let348 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let350 () Int (* let242 let242))
(define-fun let351 () Bool (= (mod (- let350 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let352 () Int (* let245 let245))
(define-fun let353 () Bool (= (mod (- let352 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let354 () Int (* let248 let248))
(define-fun let355 () Bool (= (mod (- let354 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let356 () Int (* let251 let251))
(define-fun let357 () Bool (= (mod (- let356 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let358 () Int (* let254 let254))
(define-fun let359 () Bool (= (mod (- let358 let254) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let360 () Int (* let257 let257))
(define-fun let361 () Bool (= (mod (- let360 let257) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let362 () Int (* let260 let260))
(define-fun let363 () Bool (= (mod (- let362 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let364 () Int (* let263 let263))
(define-fun let365 () Bool (= (mod (- let364 let263) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let366 () Int (* let266 let266))
(define-fun let367 () Bool (= (mod (- let366 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let368 () Int (* let269 let269))
(define-fun let369 () Bool (= (mod (- let368 let269) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let370 () Int (* let272 let272))
(define-fun let371 () Bool (= (mod (- let370 let272) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let372 () Int (* let275 let275))
(define-fun let373 () Bool (= (mod (- let372 let275) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let374 () Int (* let278 let278))
(define-fun let375 () Bool (= (mod (- let374 let278) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let376 () Int (* let281 let281))
(define-fun let377 () Bool (= (mod (- let376 let281) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let378 () Int (* let284 let284))
(define-fun let379 () Bool (= (mod (- let378 let284) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let380 () Int (* let287 let287))
(define-fun let381 () Bool (= (mod (- let380 let287) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let382 () Int (* let290 let290))
(define-fun let383 () Bool (= (mod (- let382 let290) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let384 () Int (* let293 let293))
(define-fun let385 () Bool (= (mod (- let384 let293) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let386 () Int (* let296 let296))
(define-fun let387 () Bool (= (mod (- let386 let296) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let388 () Int (* let299 let299))
(define-fun let389 () Bool (= (mod (- let388 let299) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let390 () Int (* let302 let302))
(define-fun let391 () Bool (= (mod (- let390 let302) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let392 () Int (* let305 let305))
(define-fun let393 () Bool (= (mod (- let392 let305) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let394 () Int (* let308 let308))
(define-fun let395 () Bool (= (mod (- let394 let308) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let396 () Int (* let311 let311))
(define-fun let397 () Bool (= (mod (- let396 let311) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let398 () Int (* let314 let314))
(define-fun let399 () Bool (= (mod (- let398 let314) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let400 () Int (* let317 let317))
(define-fun let401 () Bool (= (mod (- let400 let317) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let402 () Int (* let320 let320))
(define-fun let403 () Bool (= (mod (- let402 let320) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let404 () Int (* let323 let323))
(define-fun let405 () Bool (= (mod (- let404 let323) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let406 () Int (* let91 let91))
(define-fun let407 () Bool (= (mod (- let406 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let408 () Int (* let86 let86))
(define-fun let409 () Bool (= (mod (- let408 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let410 () Int (* let81 let81))
(define-fun let411 () Bool (= (mod (- let410 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let412 () Int (* let76 let76))
(define-fun let413 () Bool (= (mod (- let412 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let414 () Int (* let71 let71))
(define-fun let415 () Bool (= (mod (- let414 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let416 () Int (* let66 let66))
(define-fun let417 () Bool (= (mod (- let416 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let418 () Int (* let61 let61))
(define-fun let419 () Bool (= (mod (- let418 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let420 () Int (* let56 let56))
(define-fun let421 () Bool (= (mod (- let420 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let422 () Int (* let51 let51))
(define-fun let423 () Bool (= (mod (- let422 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let424 () Int (* let46 let46))
(define-fun let425 () Bool (= (mod (- let424 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let426 () Int (* let41 let41))
(define-fun let427 () Bool (= (mod (- let426 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let428 () Int (* let36 let36))
(define-fun let429 () Bool (= (mod (- let428 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let430 () Int (* let31 let31))
(define-fun let431 () Bool (= (mod (- let430 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let432 () Int (* let26 let26))
(define-fun let433 () Bool (= (mod (- let432 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let434 () Int (* let21 let21))
(define-fun let435 () Bool (= (mod (- let434 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let436 () Int (* let16 let16))
(define-fun let437 () Bool (= (mod (- let436 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let438 () Int (* let11 let11))
(define-fun let439 () Bool (= (mod (- let438 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let440 () Int (* let0 let0))
(define-fun let441 () Bool (= (mod (- let440 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let442 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let443 () Bool (= let442 let3))
(define-fun let444 () Int (ite let443 let2 let1))
(define-fun let445 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let446 () Bool (= let445 let3))
(define-fun let447 () Int (ite let446 let2 let1))
(define-fun let448 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let449 () Bool (= let448 let3))
(define-fun let450 () Int (ite let449 let2 let1))
(define-fun let451 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let452 () Bool (= let451 let3))
(define-fun let453 () Int (ite let452 let2 let1))
(define-fun let454 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let455 () Bool (= let454 let3))
(define-fun let456 () Int (ite let455 let2 let1))
(define-fun let457 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let458 () Bool (= let457 let3))
(define-fun let459 () Int (ite let458 let2 let1))
(define-fun let460 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let461 () Bool (= let460 let3))
(define-fun let462 () Int (ite let461 let2 let1))
(define-fun let463 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let464 () Bool (= let463 let3))
(define-fun let465 () Int (ite let464 let2 let1))
(define-fun let466 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let467 () Bool (= let466 let3))
(define-fun let468 () Int (ite let467 let2 let1))
(define-fun let469 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let470 () Bool (= let469 let3))
(define-fun let471 () Int (ite let470 let2 let1))
(define-fun let472 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let473 () Bool (= let472 let3))
(define-fun let474 () Int (ite let473 let2 let1))
(define-fun let475 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let476 () Bool (= let475 let3))
(define-fun let477 () Int (ite let476 let2 let1))
(define-fun let478 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let479 () Bool (= let478 let3))
(define-fun let480 () Int (ite let479 let2 let1))
(define-fun let481 () Int (+ let480 let477 let474 let471 let468 let465 let462 let459 let456 let453 let450 let447 let444))
(define-fun let482 () Int (* let227 let481))
(define-fun let483 () Bool (= (mod (- let482 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let484 () Int fresh_pf0_is_zero_inv)
(define-fun let485 () Int (* let484 let481))
(define-fun let486 () Bool (= (mod (- let485 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let487 () Bool (and let486 let483 let441 let439 let437 let435 let433 let431 let429 let427 let425 let423 let421 let419 let417 let415 let413 let411 let409 let407 let405 let403 let401 let399 let397 let395 let393 let391 let389 let387 let385 let383 let381 let379 let377 let375 let373 let371 let369 let367 let365 let363 let361 let359 let357 let355 let353 let351 let349 let347 let345 let343))
(define-fun let488 () Bool (=> let487 let96))
(define-fun let489 () Bool (not let488))
(define-fun let484!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let480!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let477!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let474!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let471!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let468!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let465!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let462!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let459!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let456!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let453!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let450!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let447!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let444!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let481!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let480!p let477!p) let474!p) let471!p) let468!p) let465!p) let462!p) let459!p) let456!p) let453!p) let450!p) let447!p) let444!p))
(define-fun let485!p () (Poly Int) (PMul let484!p let481!p))
(define-fun let227!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let228!p () (Poly Int) (PNeg let227!p))
(define-fun let229!p () (Poly Int) (PAdd let228!p let2!p))
(define-fun let482!p () (Poly Int) (PMul let227!p let481!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let440!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let438!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let436!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let434!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let432!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let430!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let428!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let426!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let424!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let422!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let420!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let418!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let416!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let414!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let412!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let410!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let408!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let406!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let323!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let404!p () (Poly Int) (PMul let323!p let323!p))
(define-fun let320!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let402!p () (Poly Int) (PMul let320!p let320!p))
(define-fun let317!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let400!p () (Poly Int) (PMul let317!p let317!p))
(define-fun let314!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let398!p () (Poly Int) (PMul let314!p let314!p))
(define-fun let311!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let396!p () (Poly Int) (PMul let311!p let311!p))
(define-fun let308!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let394!p () (Poly Int) (PMul let308!p let308!p))
(define-fun let305!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let392!p () (Poly Int) (PMul let305!p let305!p))
(define-fun let302!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let390!p () (Poly Int) (PMul let302!p let302!p))
(define-fun let299!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let388!p () (Poly Int) (PMul let299!p let299!p))
(define-fun let296!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let386!p () (Poly Int) (PMul let296!p let296!p))
(define-fun let293!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let384!p () (Poly Int) (PMul let293!p let293!p))
(define-fun let290!p () (Poly Int) (PConst fresh_pf31_shift_bit29))
(define-fun let382!p () (Poly Int) (PMul let290!p let290!p))
(define-fun let287!p () (Poly Int) (PConst fresh_pf32_shift_bit30))
(define-fun let380!p () (Poly Int) (PMul let287!p let287!p))
(define-fun let284!p () (Poly Int) (PConst fresh_pf33_shift_bit31))
(define-fun let378!p () (Poly Int) (PMul let284!p let284!p))
(define-fun let281!p () (Poly Int) (PConst fresh_pf34_shift_bit32))
(define-fun let376!p () (Poly Int) (PMul let281!p let281!p))
(define-fun let278!p () (Poly Int) (PConst fresh_pf35_shift_bit33))
(define-fun let374!p () (Poly Int) (PMul let278!p let278!p))
(define-fun let275!p () (Poly Int) (PConst fresh_pf36_shift_bit34))
(define-fun let372!p () (Poly Int) (PMul let275!p let275!p))
(define-fun let272!p () (Poly Int) (PConst fresh_pf37_shift_bit35))
(define-fun let370!p () (Poly Int) (PMul let272!p let272!p))
(define-fun let269!p () (Poly Int) (PConst fresh_pf38_shift_bit36))
(define-fun let368!p () (Poly Int) (PMul let269!p let269!p))
(define-fun let266!p () (Poly Int) (PConst fresh_pf39_shift_bit37))
(define-fun let366!p () (Poly Int) (PMul let266!p let266!p))
(define-fun let263!p () (Poly Int) (PConst fresh_pf40_shift_bit38))
(define-fun let364!p () (Poly Int) (PMul let263!p let263!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf41_shift_bit39))
(define-fun let362!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let257!p () (Poly Int) (PConst fresh_pf42_shift_bit40))
(define-fun let360!p () (Poly Int) (PMul let257!p let257!p))
(define-fun let254!p () (Poly Int) (PConst fresh_pf43_shift_bit41))
(define-fun let358!p () (Poly Int) (PMul let254!p let254!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf44_shift_bit42))
(define-fun let356!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let248!p () (Poly Int) (PConst fresh_pf45_shift_bit43))
(define-fun let354!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf46_shift_bit44))
(define-fun let352!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf47_shift_bit45))
(define-fun let350!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf48_shift_bit46))
(define-fun let348!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let236!p () (Poly Int) (PConst fresh_pf49_shift_bit47))
(define-fun let346!p () (Poly Int) (PMul let236!p let236!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf50_shift_bit48))
(define-fun let344!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let177!p () (Poly Int) (PConst 2))
(define-fun let341!p () (Poly Int) (PMul let11!p let177!p))
(define-fun let172!p () (Poly Int) (PConst 4))
(define-fun let340!p () (Poly Int) (PMul let16!p let172!p))
(define-fun let167!p () (Poly Int) (PConst 8))
(define-fun let339!p () (Poly Int) (PMul let21!p let167!p))
(define-fun let162!p () (Poly Int) (PConst 16))
(define-fun let338!p () (Poly Int) (PMul let26!p let162!p))
(define-fun let157!p () (Poly Int) (PConst 32))
(define-fun let337!p () (Poly Int) (PMul let31!p let157!p))
(define-fun let152!p () (Poly Int) (PConst 64))
(define-fun let336!p () (Poly Int) (PMul let36!p let152!p))
(define-fun let147!p () (Poly Int) (PConst 128))
(define-fun let335!p () (Poly Int) (PMul let41!p let147!p))
(define-fun let142!p () (Poly Int) (PConst 256))
(define-fun let334!p () (Poly Int) (PMul let46!p let142!p))
(define-fun let137!p () (Poly Int) (PConst 512))
(define-fun let333!p () (Poly Int) (PMul let51!p let137!p))
(define-fun let132!p () (Poly Int) (PConst 1024))
(define-fun let332!p () (Poly Int) (PMul let56!p let132!p))
(define-fun let127!p () (Poly Int) (PConst 2048))
(define-fun let331!p () (Poly Int) (PMul let61!p let127!p))
(define-fun let122!p () (Poly Int) (PConst 4096))
(define-fun let330!p () (Poly Int) (PMul let66!p let122!p))
(define-fun let117!p () (Poly Int) (PConst 8192))
(define-fun let329!p () (Poly Int) (PMul let71!p let117!p))
(define-fun let112!p () (Poly Int) (PConst 16384))
(define-fun let328!p () (Poly Int) (PMul let76!p let112!p))
(define-fun let107!p () (Poly Int) (PConst 32768))
(define-fun let327!p () (Poly Int) (PMul let81!p let107!p))
(define-fun let102!p () (Poly Int) (PConst 65536))
(define-fun let326!p () (Poly Int) (PMul let86!p let102!p))
(define-fun let97!p () (Poly Int) (PConst 131072))
(define-fun let325!p () (Poly Int) (PMul let91!p let97!p))
(define-fun let322!p () (Poly Int) (PConst 262144))
(define-fun let324!p () (Poly Int) (PMul let323!p let322!p))
(define-fun let319!p () (Poly Int) (PConst 524288))
(define-fun let321!p () (Poly Int) (PMul let320!p let319!p))
(define-fun let316!p () (Poly Int) (PConst 1048576))
(define-fun let318!p () (Poly Int) (PMul let317!p let316!p))
(define-fun let313!p () (Poly Int) (PConst 2097152))
(define-fun let315!p () (Poly Int) (PMul let314!p let313!p))
(define-fun let310!p () (Poly Int) (PConst 4194304))
(define-fun let312!p () (Poly Int) (PMul let311!p let310!p))
(define-fun let307!p () (Poly Int) (PConst 8388608))
(define-fun let309!p () (Poly Int) (PMul let308!p let307!p))
(define-fun let304!p () (Poly Int) (PConst 16777216))
(define-fun let306!p () (Poly Int) (PMul let305!p let304!p))
(define-fun let301!p () (Poly Int) (PConst 33554432))
(define-fun let303!p () (Poly Int) (PMul let302!p let301!p))
(define-fun let298!p () (Poly Int) (PConst 67108864))
(define-fun let300!p () (Poly Int) (PMul let299!p let298!p))
(define-fun let295!p () (Poly Int) (PConst 134217728))
(define-fun let297!p () (Poly Int) (PMul let296!p let295!p))
(define-fun let292!p () (Poly Int) (PConst 268435456))
(define-fun let294!p () (Poly Int) (PMul let293!p let292!p))
(define-fun let289!p () (Poly Int) (PConst 536870912))
(define-fun let291!p () (Poly Int) (PMul let290!p let289!p))
(define-fun let286!p () (Poly Int) (PConst 1073741824))
(define-fun let288!p () (Poly Int) (PMul let287!p let286!p))
(define-fun let283!p () (Poly Int) (PConst 2147483648))
(define-fun let285!p () (Poly Int) (PMul let284!p let283!p))
(define-fun let280!p () (Poly Int) (PConst 4294967296))
(define-fun let282!p () (Poly Int) (PMul let281!p let280!p))
(define-fun let277!p () (Poly Int) (PConst 8589934592))
(define-fun let279!p () (Poly Int) (PMul let278!p let277!p))
(define-fun let274!p () (Poly Int) (PConst 17179869184))
(define-fun let276!p () (Poly Int) (PMul let275!p let274!p))
(define-fun let271!p () (Poly Int) (PConst 34359738368))
(define-fun let273!p () (Poly Int) (PMul let272!p let271!p))
(define-fun let268!p () (Poly Int) (PConst 68719476736))
(define-fun let270!p () (Poly Int) (PMul let269!p let268!p))
(define-fun let265!p () (Poly Int) (PConst 137438953472))
(define-fun let267!p () (Poly Int) (PMul let266!p let265!p))
(define-fun let262!p () (Poly Int) (PConst 274877906944))
(define-fun let264!p () (Poly Int) (PMul let263!p let262!p))
(define-fun let259!p () (Poly Int) (PConst 549755813888))
(define-fun let261!p () (Poly Int) (PMul let260!p let259!p))
(define-fun let256!p () (Poly Int) (PConst 1099511627776))
(define-fun let258!p () (Poly Int) (PMul let257!p let256!p))
(define-fun let253!p () (Poly Int) (PConst 2199023255552))
(define-fun let255!p () (Poly Int) (PMul let254!p let253!p))
(define-fun let250!p () (Poly Int) (PConst 4398046511104))
(define-fun let252!p () (Poly Int) (PMul let251!p let250!p))
(define-fun let247!p () (Poly Int) (PConst 8796093022208))
(define-fun let249!p () (Poly Int) (PMul let248!p let247!p))
(define-fun let244!p () (Poly Int) (PConst 17592186044416))
(define-fun let246!p () (Poly Int) (PMul let245!p let244!p))
(define-fun let241!p () (Poly Int) (PConst 35184372088832))
(define-fun let243!p () (Poly Int) (PMul let242!p let241!p))
(define-fun let238!p () (Poly Int) (PConst 70368744177664))
(define-fun let240!p () (Poly Int) (PMul let239!p let238!p))
(define-fun let235!p () (Poly Int) (PConst 140737488355328))
(define-fun let237!p () (Poly Int) (PMul let236!p let235!p))
(define-fun let232!p () (Poly Int) (PConst 281474976710656))
(define-fun let234!p () (Poly Int) (PMul let233!p let232!p))
(define-fun let342!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let341!p) let340!p) let339!p) let338!p) let337!p) let336!p) let335!p) let334!p) let333!p) let332!p) let331!p) let330!p) let329!p) let328!p) let327!p) let326!p) let325!p) let324!p) let321!p) let318!p) let315!p) let312!p) let309!p) let306!p) let303!p) let300!p) let297!p) let294!p) let291!p) let288!p) let285!p) let282!p) let279!p) let276!p) let273!p) let270!p) let267!p) let264!p) let261!p) let258!p) let255!p) let252!p) let249!p) let246!p) let243!p) let240!p) let237!p) let234!p))
(define-fun let223!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let207!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let199!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let191!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let184!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let181!p () (Poly Int) (PMul let180!p let177!p))
(define-fun let175!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let176!p () (Poly Int) (PMul let175!p let172!p))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let171!p () (Poly Int) (PMul let170!p let167!p))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let166!p () (Poly Int) (PMul let165!p let162!p))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_24) let2!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let161!p () (Poly Int) (PMul let160!p let157!p))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_25) let2!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let156!p () (Poly Int) (PMul let155!p let152!p))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_26) let2!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let151!p () (Poly Int) (PMul let150!p let147!p))
(define-fun let145!p () (Poly Int) (PAdd (PMul (PConst sel_27) let2!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let146!p () (Poly Int) (PMul let145!p let142!p))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_28) let2!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let141!p () (Poly Int) (PMul let140!p let137!p))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_29) let2!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let136!p () (Poly Int) (PMul let135!p let132!p))
(define-fun let130!p () (Poly Int) (PAdd (PMul (PConst sel_30) let2!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let131!p () (Poly Int) (PMul let130!p let127!p))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_31) let2!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let126!p () (Poly Int) (PMul let125!p let122!p))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_32) let2!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let121!p () (Poly Int) (PMul let120!p let117!p))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_33) let2!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let116!p () (Poly Int) (PMul let115!p let112!p))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_34) let2!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let111!p () (Poly Int) (PMul let110!p let107!p))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_35) let2!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let106!p () (Poly Int) (PMul let105!p let102!p))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_36) let2!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let185!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let184!p let181!p) let176!p) let171!p) let166!p) let161!p) let156!p) let151!p) let146!p) let141!p) let136!p) let131!p) let126!p) let121!p) let116!p) let111!p) let106!p) let101!p))
(define-fun let187!p () (Poly Int) (PMul let185!p let177!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let186!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let188!p))
(define-fun let193!p () (Poly Int) (PAdd let192!p let185!p))
(define-fun let195!p () (Poly Int) (PMul let193!p let172!p))
(define-fun let194!p () (Poly Int) (PNeg let193!p))
(define-fun let196!p () (Poly Int) (PAdd let195!p let194!p))
(define-fun let200!p () (Poly Int) (PMul let199!p let196!p))
(define-fun let201!p () (Poly Int) (PAdd let200!p let193!p))
(define-fun let203!p () (Poly Int) (PMul let201!p let162!p))
(define-fun let202!p () (Poly Int) (PNeg let201!p))
(define-fun let204!p () (Poly Int) (PAdd let203!p let202!p))
(define-fun let208!p () (Poly Int) (PMul let207!p let204!p))
(define-fun let209!p () (Poly Int) (PAdd let208!p let201!p))
(define-fun let211!p () (Poly Int) (PMul let209!p let142!p))
(define-fun let210!p () (Poly Int) (PNeg let209!p))
(define-fun let212!p () (Poly Int) (PAdd let211!p let210!p))
(define-fun let216!p () (Poly Int) (PMul let215!p let212!p))
(define-fun let217!p () (Poly Int) (PAdd let216!p let209!p))
(define-fun let219!p () (Poly Int) (PMul let217!p let102!p))
(define-fun let218!p () (Poly Int) (PNeg let217!p))
(define-fun let220!p () (Poly Int) (PAdd let219!p let218!p))
(define-fun let224!p () (Poly Int) (PMul let223!p let220!p))
(define-fun let225!p () (Poly Int) (PAdd let224!p let217!p))
(define-fun let226!p () (Poly Int) (PNeg let225!p))
(define-fun let230!p () (Poly Int) (PMul let229!p let226!p))
(define-fun let231!p () (Poly Int) (PAdd let230!p let225!p))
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
(assert (>= fresh_pf15_shift_bit13 0)) ; native 26
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf16_shift_bit14 0)) ; native 28
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf17_shift_bit15 0)) ; native 30
(assert (< fresh_pf17_shift_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf18_shift_bit16 0)) ; native 32
(assert (< fresh_pf18_shift_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf19_shift_bit17 0)) ; native 34
(assert (< fresh_pf19_shift_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf1_is_zero 0)) ; native 36
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf50_shift_bit48 0)) ; native 38
(assert (< fresh_pf50_shift_bit48 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf49_shift_bit47 0)) ; native 40
(assert (< fresh_pf49_shift_bit47 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf48_shift_bit46 0)) ; native 42
(assert (< fresh_pf48_shift_bit46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf47_shift_bit45 0)) ; native 44
(assert (< fresh_pf47_shift_bit45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf46_shift_bit44 0)) ; native 46
(assert (< fresh_pf46_shift_bit44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf45_shift_bit43 0)) ; native 48
(assert (< fresh_pf45_shift_bit43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf44_shift_bit42 0)) ; native 50
(assert (< fresh_pf44_shift_bit42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf43_shift_bit41 0)) ; native 52
(assert (< fresh_pf43_shift_bit41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf42_shift_bit40 0)) ; native 54
(assert (< fresh_pf42_shift_bit40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf41_shift_bit39 0)) ; native 56
(assert (< fresh_pf41_shift_bit39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf40_shift_bit38 0)) ; native 58
(assert (< fresh_pf40_shift_bit38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf39_shift_bit37 0)) ; native 60
(assert (< fresh_pf39_shift_bit37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf38_shift_bit36 0)) ; native 62
(assert (< fresh_pf38_shift_bit36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf37_shift_bit35 0)) ; native 64
(assert (< fresh_pf37_shift_bit35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf36_shift_bit34 0)) ; native 66
(assert (< fresh_pf36_shift_bit34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf35_shift_bit33 0)) ; native 68
(assert (< fresh_pf35_shift_bit33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf34_shift_bit32 0)) ; native 70
(assert (< fresh_pf34_shift_bit32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf33_shift_bit31 0)) ; native 72
(assert (< fresh_pf33_shift_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf32_shift_bit30 0)) ; native 74
(assert (< fresh_pf32_shift_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf31_shift_bit29 0)) ; native 76
(assert (< fresh_pf31_shift_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf30_shift_bit28 0)) ; native 78
(assert (< fresh_pf30_shift_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf29_shift_bit27 0)) ; native 80
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf28_shift_bit26 0)) ; native 82
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf27_shift_bit25 0)) ; native 84
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf26_shift_bit24 0)) ; native 86
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf25_shift_bit23 0)) ; native 88
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf24_shift_bit22 0)) ; native 90
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf23_shift_bit21 0)) ; native 92
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf22_shift_bit20 0)) ; native 94
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf21_shift_bit19 0)) ; native 96
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf20_shift_bit18 0)) ; native 98
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 100
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert let486) ; native 102
(assert let483) ; native 103
(assert let441) ; native 104
(assert let439) ; native 105
(assert let437) ; native 106
(assert let435) ; native 107
(assert let433) ; native 108
(assert let431) ; native 109
(assert let429) ; native 110
(assert let427) ; native 111
(assert let425) ; native 112
(assert let423) ; native 113
(assert let421) ; native 114
(assert let419) ; native 115
(assert let417) ; native 116
(assert let415) ; native 117
(assert let413) ; native 118
(assert let411) ; native 119
(assert let409) ; native 120
(assert let407) ; native 121
(assert let405) ; native 122
(assert let403) ; native 123
(assert let401) ; native 124
(assert let399) ; native 125
(assert let397) ; native 126
(assert let395) ; native 127
(assert let393) ; native 128
(assert let391) ; native 129
(assert let389) ; native 130
(assert let387) ; native 131
(assert let385) ; native 132
(assert let383) ; native 133
(assert let381) ; native 134
(assert let379) ; native 135
(assert let377) ; native 136
(assert let375) ; native 137
(assert let373) ; native 138
(assert let371) ; native 139
(assert let369) ; native 140
(assert let367) ; native 141
(assert let365) ; native 142
(assert let363) ; native 143
(assert let361) ; native 144
(assert let359) ; native 145
(assert let357) ; native 146
(assert let355) ; native 147
(assert let353) ; native 148
(assert let351) ; native 149
(assert let349) ; native 150
(assert let347) ; native 151
(assert let345) ; native 152
(assert let343) ; native 153
(assert (not let96)) ; native 154
; selector definitions
(assert (= sel_1 (ite let479 1 0))) ; def sel_1
(assert (= sel_2 (ite let476 1 0))) ; def sel_2
(assert (= sel_3 (ite let473 1 0))) ; def sel_3
(assert (= sel_4 (ite let470 1 0))) ; def sel_4
(assert (= sel_5 (ite let467 1 0))) ; def sel_5
(assert (= sel_6 (ite let464 1 0))) ; def sel_6
(assert (= sel_7 (ite let461 1 0))) ; def sel_7
(assert (= sel_8 (ite let458 1 0))) ; def sel_8
(assert (= sel_9 (ite let455 1 0))) ; def sel_9
(assert (= sel_10 (ite let452 1 0))) ; def sel_10
(assert (= sel_11 (ite let449 1 0))) ; def sel_11
(assert (= sel_12 (ite let446 1 0))) ; def sel_12
(assert (= sel_13 (ite let443 1 0))) ; def sel_13
(assert (= sel_14 (ite let222 1 0))) ; def sel_14
(assert (= sel_15 (ite let214 1 0))) ; def sel_15
(assert (= sel_16 (ite let206 1 0))) ; def sel_16
(assert (= sel_17 (ite let198 1 0))) ; def sel_17
(assert (= sel_18 (ite let190 1 0))) ; def sel_18
(assert (= sel_19 (ite let183 1 0))) ; def sel_19
(assert (= sel_20 (ite let179 1 0))) ; def sel_20
(assert (= sel_21 (ite let174 1 0))) ; def sel_21
(assert (= sel_22 (ite let169 1 0))) ; def sel_22
(assert (= sel_23 (ite let164 1 0))) ; def sel_23
(assert (= sel_24 (ite let159 1 0))) ; def sel_24
(assert (= sel_25 (ite let154 1 0))) ; def sel_25
(assert (= sel_26 (ite let149 1 0))) ; def sel_26
(assert (= sel_27 (ite let144 1 0))) ; def sel_27
(assert (= sel_28 (ite let139 1 0))) ; def sel_28
(assert (= sel_29 (ite let134 1 0))) ; def sel_29
(assert (= sel_30 (ite let129 1 0))) ; def sel_30
(assert (= sel_31 (ite let124 1 0))) ; def sel_31
(assert (= sel_32 (ite let119 1 0))) ; def sel_32
(assert (= sel_33 (ite let114 1 0))) ; def sel_33
(assert (= sel_34 (ite let109 1 0))) ; def sel_34
(assert (= sel_35 (ite let104 1 0))) ; def sel_35
(assert (= sel_36 (ite let99 1 0))) ; def sel_36
; algebraic part
(assert (eqmodP1 let485!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let482!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let440!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let438!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let436!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let434!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let432!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let430!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let428!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let426!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let424!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let422!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let420!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let418!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let416!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let414!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let412!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let410!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let408!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let406!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let404!p let323!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let402!p let320!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let400!p let317!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let398!p let314!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let396!p let311!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let394!p let308!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let392!p let305!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let390!p let302!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let388!p let299!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let386!p let296!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let384!p let293!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let382!p let290!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let380!p let287!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let378!p let284!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let376!p let281!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let374!p let278!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let372!p let275!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let370!p let272!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let368!p let269!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let366!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let364!p let263!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let362!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let360!p let257!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let358!p let254!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let356!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let354!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let352!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let350!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let348!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let346!p let236!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let344!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let342!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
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
(check-sat)
(exit)
