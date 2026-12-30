; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_21.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 55/55/55/55 disj 0/0/0/0 neg 1/0/1/0 other 108/0/108/0; selectors 42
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
(declare-fun b () (_ BitVec 21))
(declare-fun a () (_ BitVec 21))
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
(declare-fun fresh_pf20_shift_bit18 () Int)
(declare-fun fresh_pf21_shift_bit19 () Int)
(declare-fun fresh_pf22_shift_bit20 () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf53_shift_bit51 () Int)
(declare-fun fresh_pf52_shift_bit50 () Int)
(declare-fun fresh_pf51_shift_bit49 () Int)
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
(declare-fun sel_37 () Int)
(declare-fun sel_38 () Int)
(declare-fun sel_39 () Int)
(declare-fun sel_40 () Int)
(declare-fun sel_41 () Int)
(declare-fun sel_42 () Int)
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 21) b)
(define-fun let5 () (_ BitVec 21) a)
(define-fun let6 () (_ BitVec 21) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 20 20) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 19 19) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 18 18) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf10_shift_bit8)
(define-fun let47 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf11_shift_bit9)
(define-fun let52 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf12_shift_bit10)
(define-fun let57 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf13_shift_bit11)
(define-fun let62 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_shift_bit12)
(define-fun let67 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf15_shift_bit13)
(define-fun let72 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf16_shift_bit14)
(define-fun let77 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf17_shift_bit15)
(define-fun let82 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf18_shift_bit16)
(define-fun let87 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf19_shift_bit17)
(define-fun let92 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int fresh_pf20_shift_bit18)
(define-fun let97 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int fresh_pf21_shift_bit19)
(define-fun let102 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let2 let1))
(define-fun let105 () Bool (= (mod (- let104 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int fresh_pf22_shift_bit20)
(define-fun let107 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let2 let1))
(define-fun let110 () Bool (= (mod (- let109 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Bool (and let110 let105 let100 let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let112 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let113 () (_ BitVec 1) ((_ extract 20 20) let5))
(define-fun let114 () Bool (= let113 let3))
(define-fun let115 () Int (ite let114 let2 let1))
(define-fun let116 () Int (- let115))
(define-fun let117 () Int 2)
(define-fun let118 () Int (* let115 let117))
(define-fun let119 () Int (+ let118 let116))
(define-fun let120 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let2 let1))
(define-fun let123 () Int (* let122 let119))
(define-fun let124 () Int (+ let123 let115))
(define-fun let125 () Int (- let124))
(define-fun let126 () Int 4)
(define-fun let127 () Int (* let124 let126))
(define-fun let128 () Int (+ let127 let125))
(define-fun let129 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let2 let1))
(define-fun let132 () Int (* let131 let128))
(define-fun let133 () Int (+ let132 let124))
(define-fun let134 () Int (- let133))
(define-fun let135 () Int 16)
(define-fun let136 () Int (* let133 let135))
(define-fun let137 () Int (+ let136 let134))
(define-fun let138 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let2 let1))
(define-fun let141 () Int (* let140 let137))
(define-fun let142 () Int (+ let141 let133))
(define-fun let143 () Int (- let142))
(define-fun let144 () Int 256)
(define-fun let145 () Int (* let142 let144))
(define-fun let146 () Int (+ let145 let143))
(define-fun let147 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let2 let1))
(define-fun let150 () Int (* let149 let146))
(define-fun let151 () Int (+ let150 let142))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int 65536)
(define-fun let154 () Int (* let151 let153))
(define-fun let155 () Int (+ let154 let152))
(define-fun let156 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let157 () Bool (= let156 let3))
(define-fun let158 () Int (ite let157 let2 let1))
(define-fun let159 () Int (* let158 let155))
(define-fun let160 () Int (+ let159 let151))
(define-fun let161 () Int (+ let160 let112))
(define-fun let162 () Int (* let115 let161))
(define-fun let163 () Int 1048576)
(define-fun let164 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let165 () Bool (= let164 let3))
(define-fun let166 () Int (ite let165 let2 let1))
(define-fun let167 () Int (* let166 let163))
(define-fun let168 () Int 524288)
(define-fun let169 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let2 let1))
(define-fun let172 () Int (* let171 let168))
(define-fun let173 () Int 262144)
(define-fun let174 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let175 () Bool (= let174 let3))
(define-fun let176 () Int (ite let175 let2 let1))
(define-fun let177 () Int (* let176 let173))
(define-fun let178 () Int 131072)
(define-fun let179 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let180 () Bool (= let179 let3))
(define-fun let181 () Int (ite let180 let2 let1))
(define-fun let182 () Int (* let181 let178))
(define-fun let183 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let184 () Bool (= let183 let3))
(define-fun let185 () Int (ite let184 let2 let1))
(define-fun let186 () Int (* let185 let153))
(define-fun let187 () Int 32768)
(define-fun let188 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let189 () Bool (= let188 let3))
(define-fun let190 () Int (ite let189 let2 let1))
(define-fun let191 () Int (* let190 let187))
(define-fun let192 () Int 16384)
(define-fun let193 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let194 () Bool (= let193 let3))
(define-fun let195 () Int (ite let194 let2 let1))
(define-fun let196 () Int (* let195 let192))
(define-fun let197 () Int 8192)
(define-fun let198 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let199 () Bool (= let198 let3))
(define-fun let200 () Int (ite let199 let2 let1))
(define-fun let201 () Int (* let200 let197))
(define-fun let202 () Int 4096)
(define-fun let203 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let204 () Bool (= let203 let3))
(define-fun let205 () Int (ite let204 let2 let1))
(define-fun let206 () Int (* let205 let202))
(define-fun let207 () Int 2048)
(define-fun let208 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let209 () Bool (= let208 let3))
(define-fun let210 () Int (ite let209 let2 let1))
(define-fun let211 () Int (* let210 let207))
(define-fun let212 () Int 1024)
(define-fun let213 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let214 () Bool (= let213 let3))
(define-fun let215 () Int (ite let214 let2 let1))
(define-fun let216 () Int (* let215 let212))
(define-fun let217 () Int 512)
(define-fun let218 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let219 () Bool (= let218 let3))
(define-fun let220 () Int (ite let219 let2 let1))
(define-fun let221 () Int (* let220 let217))
(define-fun let222 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let223 () Bool (= let222 let3))
(define-fun let224 () Int (ite let223 let2 let1))
(define-fun let225 () Int (* let224 let144))
(define-fun let226 () Int 128)
(define-fun let227 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let228 () Bool (= let227 let3))
(define-fun let229 () Int (ite let228 let2 let1))
(define-fun let230 () Int (* let229 let226))
(define-fun let231 () Int 64)
(define-fun let232 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let233 () Bool (= let232 let3))
(define-fun let234 () Int (ite let233 let2 let1))
(define-fun let235 () Int (* let234 let231))
(define-fun let236 () Int 32)
(define-fun let237 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let238 () Bool (= let237 let3))
(define-fun let239 () Int (ite let238 let2 let1))
(define-fun let240 () Int (* let239 let236))
(define-fun let241 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let242 () Bool (= let241 let3))
(define-fun let243 () Int (ite let242 let2 let1))
(define-fun let244 () Int (* let243 let135))
(define-fun let245 () Int 8)
(define-fun let246 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let247 () Bool (= let246 let3))
(define-fun let248 () Int (ite let247 let2 let1))
(define-fun let249 () Int (* let248 let245))
(define-fun let250 () (_ BitVec 1) ((_ extract 18 18) let5))
(define-fun let251 () Bool (= let250 let3))
(define-fun let252 () Int (ite let251 let2 let1))
(define-fun let253 () Int (* let252 let126))
(define-fun let254 () (_ BitVec 1) ((_ extract 19 19) let5))
(define-fun let255 () Bool (= let254 let3))
(define-fun let256 () Int (ite let255 let2 let1))
(define-fun let257 () Int (* let256 let117))
(define-fun let258 () Int (+ let115 let257 let253 let249 let244 let240 let235 let230 let225 let221 let216 let211 let206 let201 let196 let191 let186 let182 let177 let172 let167))
(define-fun let259 () Int (- let258))
(define-fun let260 () Int (* let258 let117))
(define-fun let261 () Int (+ let260 let259))
(define-fun let262 () Int (* let122 let261))
(define-fun let263 () Int (+ let262 let258))
(define-fun let264 () Int (- let263))
(define-fun let265 () Int (* let263 let126))
(define-fun let266 () Int (+ let265 let264))
(define-fun let267 () Int (* let131 let266))
(define-fun let268 () Int (+ let267 let263))
(define-fun let269 () Int (- let268))
(define-fun let270 () Int (* let268 let135))
(define-fun let271 () Int (+ let270 let269))
(define-fun let272 () Int (* let140 let271))
(define-fun let273 () Int (+ let272 let268))
(define-fun let274 () Int (- let273))
(define-fun let275 () Int (* let273 let144))
(define-fun let276 () Int (+ let275 let274))
(define-fun let277 () Int (* let149 let276))
(define-fun let278 () Int (+ let277 let273))
(define-fun let279 () Int (- let278))
(define-fun let280 () Int (* let278 let153))
(define-fun let281 () Int (+ let280 let279))
(define-fun let282 () Int (* let158 let281))
(define-fun let283 () Int (+ let282 let278))
(define-fun let284 () Int (+ let283 let162))
(define-fun let285 () Int (- let284))
(define-fun let286 () Int 2097151)
(define-fun let287 () Int (* let115 let286))
(define-fun let288 () Int (+ let287 let285))
(define-fun let289 () Int fresh_pf1_is_zero)
(define-fun let290 () Int (- let289))
(define-fun let291 () Int (+ let290 let2))
(define-fun let292 () Int (* let291 let288))
(define-fun let293 () Int (+ let292 let284))
(define-fun let294 () Int 2251799813685248)
(define-fun let295 () Int fresh_pf53_shift_bit51)
(define-fun let296 () Int (* let295 let294))
(define-fun let297 () Int 1125899906842624)
(define-fun let298 () Int fresh_pf52_shift_bit50)
(define-fun let299 () Int (* let298 let297))
(define-fun let300 () Int 562949953421312)
(define-fun let301 () Int fresh_pf51_shift_bit49)
(define-fun let302 () Int (* let301 let300))
(define-fun let303 () Int 281474976710656)
(define-fun let304 () Int fresh_pf50_shift_bit48)
(define-fun let305 () Int (* let304 let303))
(define-fun let306 () Int 140737488355328)
(define-fun let307 () Int fresh_pf49_shift_bit47)
(define-fun let308 () Int (* let307 let306))
(define-fun let309 () Int 70368744177664)
(define-fun let310 () Int fresh_pf48_shift_bit46)
(define-fun let311 () Int (* let310 let309))
(define-fun let312 () Int 35184372088832)
(define-fun let313 () Int fresh_pf47_shift_bit45)
(define-fun let314 () Int (* let313 let312))
(define-fun let315 () Int 17592186044416)
(define-fun let316 () Int fresh_pf46_shift_bit44)
(define-fun let317 () Int (* let316 let315))
(define-fun let318 () Int 8796093022208)
(define-fun let319 () Int fresh_pf45_shift_bit43)
(define-fun let320 () Int (* let319 let318))
(define-fun let321 () Int 4398046511104)
(define-fun let322 () Int fresh_pf44_shift_bit42)
(define-fun let323 () Int (* let322 let321))
(define-fun let324 () Int 2199023255552)
(define-fun let325 () Int fresh_pf43_shift_bit41)
(define-fun let326 () Int (* let325 let324))
(define-fun let327 () Int 1099511627776)
(define-fun let328 () Int fresh_pf42_shift_bit40)
(define-fun let329 () Int (* let328 let327))
(define-fun let330 () Int 549755813888)
(define-fun let331 () Int fresh_pf41_shift_bit39)
(define-fun let332 () Int (* let331 let330))
(define-fun let333 () Int 274877906944)
(define-fun let334 () Int fresh_pf40_shift_bit38)
(define-fun let335 () Int (* let334 let333))
(define-fun let336 () Int 137438953472)
(define-fun let337 () Int fresh_pf39_shift_bit37)
(define-fun let338 () Int (* let337 let336))
(define-fun let339 () Int 68719476736)
(define-fun let340 () Int fresh_pf38_shift_bit36)
(define-fun let341 () Int (* let340 let339))
(define-fun let342 () Int 34359738368)
(define-fun let343 () Int fresh_pf37_shift_bit35)
(define-fun let344 () Int (* let343 let342))
(define-fun let345 () Int 17179869184)
(define-fun let346 () Int fresh_pf36_shift_bit34)
(define-fun let347 () Int (* let346 let345))
(define-fun let348 () Int 8589934592)
(define-fun let349 () Int fresh_pf35_shift_bit33)
(define-fun let350 () Int (* let349 let348))
(define-fun let351 () Int 4294967296)
(define-fun let352 () Int fresh_pf34_shift_bit32)
(define-fun let353 () Int (* let352 let351))
(define-fun let354 () Int 2147483648)
(define-fun let355 () Int fresh_pf33_shift_bit31)
(define-fun let356 () Int (* let355 let354))
(define-fun let357 () Int 1073741824)
(define-fun let358 () Int fresh_pf32_shift_bit30)
(define-fun let359 () Int (* let358 let357))
(define-fun let360 () Int 536870912)
(define-fun let361 () Int fresh_pf31_shift_bit29)
(define-fun let362 () Int (* let361 let360))
(define-fun let363 () Int 268435456)
(define-fun let364 () Int fresh_pf30_shift_bit28)
(define-fun let365 () Int (* let364 let363))
(define-fun let366 () Int 134217728)
(define-fun let367 () Int fresh_pf29_shift_bit27)
(define-fun let368 () Int (* let367 let366))
(define-fun let369 () Int 67108864)
(define-fun let370 () Int fresh_pf28_shift_bit26)
(define-fun let371 () Int (* let370 let369))
(define-fun let372 () Int 33554432)
(define-fun let373 () Int fresh_pf27_shift_bit25)
(define-fun let374 () Int (* let373 let372))
(define-fun let375 () Int 16777216)
(define-fun let376 () Int fresh_pf26_shift_bit24)
(define-fun let377 () Int (* let376 let375))
(define-fun let378 () Int 8388608)
(define-fun let379 () Int fresh_pf25_shift_bit23)
(define-fun let380 () Int (* let379 let378))
(define-fun let381 () Int 4194304)
(define-fun let382 () Int fresh_pf24_shift_bit22)
(define-fun let383 () Int (* let382 let381))
(define-fun let384 () Int 2097152)
(define-fun let385 () Int fresh_pf23_shift_bit21)
(define-fun let386 () Int (* let385 let384))
(define-fun let387 () Int (* let106 let163))
(define-fun let388 () Int (* let101 let168))
(define-fun let389 () Int (* let96 let173))
(define-fun let390 () Int (* let91 let178))
(define-fun let391 () Int (* let86 let153))
(define-fun let392 () Int (* let81 let187))
(define-fun let393 () Int (* let76 let192))
(define-fun let394 () Int (* let71 let197))
(define-fun let395 () Int (* let66 let202))
(define-fun let396 () Int (* let61 let207))
(define-fun let397 () Int (* let56 let212))
(define-fun let398 () Int (* let51 let217))
(define-fun let399 () Int (* let46 let144))
(define-fun let400 () Int (* let41 let226))
(define-fun let401 () Int (* let36 let231))
(define-fun let402 () Int (* let31 let236))
(define-fun let403 () Int (* let26 let135))
(define-fun let404 () Int (* let21 let245))
(define-fun let405 () Int (* let16 let126))
(define-fun let406 () Int (* let11 let117))
(define-fun let407 () Int (+ let0 let406 let405 let404 let403 let402 let401 let400 let399 let398 let397 let396 let395 let394 let393 let392 let391 let390 let389 let388 let387 let386 let383 let380 let377 let374 let371 let368 let365 let362 let359 let356 let353 let350 let347 let344 let341 let338 let335 let332 let329 let326 let323 let320 let317 let314 let311 let308 let305 let302 let299 let296))
(define-fun let408 () Bool (= (mod (- let407 let293) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let409 () Int (* let295 let295))
(define-fun let410 () Bool (= (mod (- let409 let295) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let411 () Int (* let298 let298))
(define-fun let412 () Bool (= (mod (- let411 let298) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let413 () Int (* let301 let301))
(define-fun let414 () Bool (= (mod (- let413 let301) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let415 () Int (* let304 let304))
(define-fun let416 () Bool (= (mod (- let415 let304) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let417 () Int (* let307 let307))
(define-fun let418 () Bool (= (mod (- let417 let307) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let419 () Int (* let310 let310))
(define-fun let420 () Bool (= (mod (- let419 let310) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let421 () Int (* let313 let313))
(define-fun let422 () Bool (= (mod (- let421 let313) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let423 () Int (* let316 let316))
(define-fun let424 () Bool (= (mod (- let423 let316) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let425 () Int (* let319 let319))
(define-fun let426 () Bool (= (mod (- let425 let319) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let427 () Int (* let322 let322))
(define-fun let428 () Bool (= (mod (- let427 let322) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let429 () Int (* let325 let325))
(define-fun let430 () Bool (= (mod (- let429 let325) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let431 () Int (* let328 let328))
(define-fun let432 () Bool (= (mod (- let431 let328) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let433 () Int (* let331 let331))
(define-fun let434 () Bool (= (mod (- let433 let331) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let435 () Int (* let334 let334))
(define-fun let436 () Bool (= (mod (- let435 let334) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let437 () Int (* let337 let337))
(define-fun let438 () Bool (= (mod (- let437 let337) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let439 () Int (* let340 let340))
(define-fun let440 () Bool (= (mod (- let439 let340) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let441 () Int (* let343 let343))
(define-fun let442 () Bool (= (mod (- let441 let343) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let443 () Int (* let346 let346))
(define-fun let444 () Bool (= (mod (- let443 let346) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let445 () Int (* let349 let349))
(define-fun let446 () Bool (= (mod (- let445 let349) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let447 () Int (* let352 let352))
(define-fun let448 () Bool (= (mod (- let447 let352) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let449 () Int (* let355 let355))
(define-fun let450 () Bool (= (mod (- let449 let355) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let451 () Int (* let358 let358))
(define-fun let452 () Bool (= (mod (- let451 let358) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let453 () Int (* let361 let361))
(define-fun let454 () Bool (= (mod (- let453 let361) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let455 () Int (* let364 let364))
(define-fun let456 () Bool (= (mod (- let455 let364) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let457 () Int (* let367 let367))
(define-fun let458 () Bool (= (mod (- let457 let367) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let459 () Int (* let370 let370))
(define-fun let460 () Bool (= (mod (- let459 let370) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let461 () Int (* let373 let373))
(define-fun let462 () Bool (= (mod (- let461 let373) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let463 () Int (* let376 let376))
(define-fun let464 () Bool (= (mod (- let463 let376) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let465 () Int (* let379 let379))
(define-fun let466 () Bool (= (mod (- let465 let379) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let467 () Int (* let382 let382))
(define-fun let468 () Bool (= (mod (- let467 let382) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let469 () Int (* let385 let385))
(define-fun let470 () Bool (= (mod (- let469 let385) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let471 () Int (* let106 let106))
(define-fun let472 () Bool (= (mod (- let471 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let473 () Int (* let101 let101))
(define-fun let474 () Bool (= (mod (- let473 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let475 () Int (* let96 let96))
(define-fun let476 () Bool (= (mod (- let475 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let477 () Int (* let91 let91))
(define-fun let478 () Bool (= (mod (- let477 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let479 () Int (* let86 let86))
(define-fun let480 () Bool (= (mod (- let479 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let481 () Int (* let81 let81))
(define-fun let482 () Bool (= (mod (- let481 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let483 () Int (* let76 let76))
(define-fun let484 () Bool (= (mod (- let483 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let485 () Int (* let71 let71))
(define-fun let486 () Bool (= (mod (- let485 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let487 () Int (* let66 let66))
(define-fun let488 () Bool (= (mod (- let487 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let489 () Int (* let61 let61))
(define-fun let490 () Bool (= (mod (- let489 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let491 () Int (* let56 let56))
(define-fun let492 () Bool (= (mod (- let491 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let493 () Int (* let51 let51))
(define-fun let494 () Bool (= (mod (- let493 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let495 () Int (* let46 let46))
(define-fun let496 () Bool (= (mod (- let495 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let497 () Int (* let41 let41))
(define-fun let498 () Bool (= (mod (- let497 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let499 () Int (* let36 let36))
(define-fun let500 () Bool (= (mod (- let499 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let501 () Int (* let31 let31))
(define-fun let502 () Bool (= (mod (- let501 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let503 () Int (* let26 let26))
(define-fun let504 () Bool (= (mod (- let503 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let505 () Int (* let21 let21))
(define-fun let506 () Bool (= (mod (- let505 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let507 () Int (* let16 let16))
(define-fun let508 () Bool (= (mod (- let507 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let509 () Int (* let11 let11))
(define-fun let510 () Bool (= (mod (- let509 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let511 () Int (* let0 let0))
(define-fun let512 () Bool (= (mod (- let511 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let513 () (_ BitVec 1) ((_ extract 20 20) let4))
(define-fun let514 () Bool (= let513 let3))
(define-fun let515 () Int (ite let514 let2 let1))
(define-fun let516 () (_ BitVec 1) ((_ extract 19 19) let4))
(define-fun let517 () Bool (= let516 let3))
(define-fun let518 () Int (ite let517 let2 let1))
(define-fun let519 () (_ BitVec 1) ((_ extract 18 18) let4))
(define-fun let520 () Bool (= let519 let3))
(define-fun let521 () Int (ite let520 let2 let1))
(define-fun let522 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let523 () Bool (= let522 let3))
(define-fun let524 () Int (ite let523 let2 let1))
(define-fun let525 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let526 () Bool (= let525 let3))
(define-fun let527 () Int (ite let526 let2 let1))
(define-fun let528 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let529 () Bool (= let528 let3))
(define-fun let530 () Int (ite let529 let2 let1))
(define-fun let531 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let532 () Bool (= let531 let3))
(define-fun let533 () Int (ite let532 let2 let1))
(define-fun let534 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let535 () Bool (= let534 let3))
(define-fun let536 () Int (ite let535 let2 let1))
(define-fun let537 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let538 () Bool (= let537 let3))
(define-fun let539 () Int (ite let538 let2 let1))
(define-fun let540 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let541 () Bool (= let540 let3))
(define-fun let542 () Int (ite let541 let2 let1))
(define-fun let543 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let544 () Bool (= let543 let3))
(define-fun let545 () Int (ite let544 let2 let1))
(define-fun let546 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let547 () Bool (= let546 let3))
(define-fun let548 () Int (ite let547 let2 let1))
(define-fun let549 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let550 () Bool (= let549 let3))
(define-fun let551 () Int (ite let550 let2 let1))
(define-fun let552 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let553 () Bool (= let552 let3))
(define-fun let554 () Int (ite let553 let2 let1))
(define-fun let555 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let556 () Bool (= let555 let3))
(define-fun let557 () Int (ite let556 let2 let1))
(define-fun let558 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let559 () Bool (= let558 let3))
(define-fun let560 () Int (ite let559 let2 let1))
(define-fun let561 () Int (+ let560 let557 let554 let551 let548 let545 let542 let539 let536 let533 let530 let527 let524 let521 let518 let515))
(define-fun let562 () Int (* let289 let561))
(define-fun let563 () Bool (= (mod (- let562 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let564 () Int fresh_pf0_is_zero_inv)
(define-fun let565 () Int (* let564 let561))
(define-fun let566 () Bool (= (mod (- let565 let291) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let567 () Bool (and let566 let563 let512 let510 let508 let506 let504 let502 let500 let498 let496 let494 let492 let490 let488 let486 let484 let482 let480 let478 let476 let474 let472 let470 let468 let466 let464 let462 let460 let458 let456 let454 let452 let450 let448 let446 let444 let442 let440 let438 let436 let434 let432 let430 let428 let426 let424 let422 let420 let418 let416 let414 let412 let410 let408))
(define-fun let568 () Bool (=> let567 let111))
(define-fun let569 () Bool (not let568))
(define-fun let564!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let560!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let557!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let554!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let551!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let548!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let545!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let542!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let539!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let536!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let533!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let530!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let527!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let524!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let521!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let518!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let515!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let561!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let560!p let557!p) let554!p) let551!p) let548!p) let545!p) let542!p) let539!p) let536!p) let533!p) let530!p) let527!p) let524!p) let521!p) let518!p) let515!p))
(define-fun let565!p () (Poly Int) (PMul let564!p let561!p))
(define-fun let289!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let290!p () (Poly Int) (PNeg let289!p))
(define-fun let291!p () (Poly Int) (PAdd let290!p let2!p))
(define-fun let562!p () (Poly Int) (PMul let289!p let561!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let511!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let509!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let507!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let505!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let503!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let501!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let499!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let497!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let495!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let493!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let491!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let489!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let487!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let485!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let483!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf17_shift_bit15))
(define-fun let481!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf18_shift_bit16))
(define-fun let479!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf19_shift_bit17))
(define-fun let477!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf20_shift_bit18))
(define-fun let475!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf21_shift_bit19))
(define-fun let473!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf22_shift_bit20))
(define-fun let471!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let385!p () (Poly Int) (PConst fresh_pf23_shift_bit21))
(define-fun let469!p () (Poly Int) (PMul let385!p let385!p))
(define-fun let382!p () (Poly Int) (PConst fresh_pf24_shift_bit22))
(define-fun let467!p () (Poly Int) (PMul let382!p let382!p))
(define-fun let379!p () (Poly Int) (PConst fresh_pf25_shift_bit23))
(define-fun let465!p () (Poly Int) (PMul let379!p let379!p))
(define-fun let376!p () (Poly Int) (PConst fresh_pf26_shift_bit24))
(define-fun let463!p () (Poly Int) (PMul let376!p let376!p))
(define-fun let373!p () (Poly Int) (PConst fresh_pf27_shift_bit25))
(define-fun let461!p () (Poly Int) (PMul let373!p let373!p))
(define-fun let370!p () (Poly Int) (PConst fresh_pf28_shift_bit26))
(define-fun let459!p () (Poly Int) (PMul let370!p let370!p))
(define-fun let367!p () (Poly Int) (PConst fresh_pf29_shift_bit27))
(define-fun let457!p () (Poly Int) (PMul let367!p let367!p))
(define-fun let364!p () (Poly Int) (PConst fresh_pf30_shift_bit28))
(define-fun let455!p () (Poly Int) (PMul let364!p let364!p))
(define-fun let361!p () (Poly Int) (PConst fresh_pf31_shift_bit29))
(define-fun let453!p () (Poly Int) (PMul let361!p let361!p))
(define-fun let358!p () (Poly Int) (PConst fresh_pf32_shift_bit30))
(define-fun let451!p () (Poly Int) (PMul let358!p let358!p))
(define-fun let355!p () (Poly Int) (PConst fresh_pf33_shift_bit31))
(define-fun let449!p () (Poly Int) (PMul let355!p let355!p))
(define-fun let352!p () (Poly Int) (PConst fresh_pf34_shift_bit32))
(define-fun let447!p () (Poly Int) (PMul let352!p let352!p))
(define-fun let349!p () (Poly Int) (PConst fresh_pf35_shift_bit33))
(define-fun let445!p () (Poly Int) (PMul let349!p let349!p))
(define-fun let346!p () (Poly Int) (PConst fresh_pf36_shift_bit34))
(define-fun let443!p () (Poly Int) (PMul let346!p let346!p))
(define-fun let343!p () (Poly Int) (PConst fresh_pf37_shift_bit35))
(define-fun let441!p () (Poly Int) (PMul let343!p let343!p))
(define-fun let340!p () (Poly Int) (PConst fresh_pf38_shift_bit36))
(define-fun let439!p () (Poly Int) (PMul let340!p let340!p))
(define-fun let337!p () (Poly Int) (PConst fresh_pf39_shift_bit37))
(define-fun let437!p () (Poly Int) (PMul let337!p let337!p))
(define-fun let334!p () (Poly Int) (PConst fresh_pf40_shift_bit38))
(define-fun let435!p () (Poly Int) (PMul let334!p let334!p))
(define-fun let331!p () (Poly Int) (PConst fresh_pf41_shift_bit39))
(define-fun let433!p () (Poly Int) (PMul let331!p let331!p))
(define-fun let328!p () (Poly Int) (PConst fresh_pf42_shift_bit40))
(define-fun let431!p () (Poly Int) (PMul let328!p let328!p))
(define-fun let325!p () (Poly Int) (PConst fresh_pf43_shift_bit41))
(define-fun let429!p () (Poly Int) (PMul let325!p let325!p))
(define-fun let322!p () (Poly Int) (PConst fresh_pf44_shift_bit42))
(define-fun let427!p () (Poly Int) (PMul let322!p let322!p))
(define-fun let319!p () (Poly Int) (PConst fresh_pf45_shift_bit43))
(define-fun let425!p () (Poly Int) (PMul let319!p let319!p))
(define-fun let316!p () (Poly Int) (PConst fresh_pf46_shift_bit44))
(define-fun let423!p () (Poly Int) (PMul let316!p let316!p))
(define-fun let313!p () (Poly Int) (PConst fresh_pf47_shift_bit45))
(define-fun let421!p () (Poly Int) (PMul let313!p let313!p))
(define-fun let310!p () (Poly Int) (PConst fresh_pf48_shift_bit46))
(define-fun let419!p () (Poly Int) (PMul let310!p let310!p))
(define-fun let307!p () (Poly Int) (PConst fresh_pf49_shift_bit47))
(define-fun let417!p () (Poly Int) (PMul let307!p let307!p))
(define-fun let304!p () (Poly Int) (PConst fresh_pf50_shift_bit48))
(define-fun let415!p () (Poly Int) (PMul let304!p let304!p))
(define-fun let301!p () (Poly Int) (PConst fresh_pf51_shift_bit49))
(define-fun let413!p () (Poly Int) (PMul let301!p let301!p))
(define-fun let298!p () (Poly Int) (PConst fresh_pf52_shift_bit50))
(define-fun let411!p () (Poly Int) (PMul let298!p let298!p))
(define-fun let295!p () (Poly Int) (PConst fresh_pf53_shift_bit51))
(define-fun let409!p () (Poly Int) (PMul let295!p let295!p))
(define-fun let117!p () (Poly Int) (PConst 2))
(define-fun let406!p () (Poly Int) (PMul let11!p let117!p))
(define-fun let126!p () (Poly Int) (PConst 4))
(define-fun let405!p () (Poly Int) (PMul let16!p let126!p))
(define-fun let245!p () (Poly Int) (PConst 8))
(define-fun let404!p () (Poly Int) (PMul let21!p let245!p))
(define-fun let135!p () (Poly Int) (PConst 16))
(define-fun let403!p () (Poly Int) (PMul let26!p let135!p))
(define-fun let236!p () (Poly Int) (PConst 32))
(define-fun let402!p () (Poly Int) (PMul let31!p let236!p))
(define-fun let231!p () (Poly Int) (PConst 64))
(define-fun let401!p () (Poly Int) (PMul let36!p let231!p))
(define-fun let226!p () (Poly Int) (PConst 128))
(define-fun let400!p () (Poly Int) (PMul let41!p let226!p))
(define-fun let144!p () (Poly Int) (PConst 256))
(define-fun let399!p () (Poly Int) (PMul let46!p let144!p))
(define-fun let217!p () (Poly Int) (PConst 512))
(define-fun let398!p () (Poly Int) (PMul let51!p let217!p))
(define-fun let212!p () (Poly Int) (PConst 1024))
(define-fun let397!p () (Poly Int) (PMul let56!p let212!p))
(define-fun let207!p () (Poly Int) (PConst 2048))
(define-fun let396!p () (Poly Int) (PMul let61!p let207!p))
(define-fun let202!p () (Poly Int) (PConst 4096))
(define-fun let395!p () (Poly Int) (PMul let66!p let202!p))
(define-fun let197!p () (Poly Int) (PConst 8192))
(define-fun let394!p () (Poly Int) (PMul let71!p let197!p))
(define-fun let192!p () (Poly Int) (PConst 16384))
(define-fun let393!p () (Poly Int) (PMul let76!p let192!p))
(define-fun let187!p () (Poly Int) (PConst 32768))
(define-fun let392!p () (Poly Int) (PMul let81!p let187!p))
(define-fun let153!p () (Poly Int) (PConst 65536))
(define-fun let391!p () (Poly Int) (PMul let86!p let153!p))
(define-fun let178!p () (Poly Int) (PConst 131072))
(define-fun let390!p () (Poly Int) (PMul let91!p let178!p))
(define-fun let173!p () (Poly Int) (PConst 262144))
(define-fun let389!p () (Poly Int) (PMul let96!p let173!p))
(define-fun let168!p () (Poly Int) (PConst 524288))
(define-fun let388!p () (Poly Int) (PMul let101!p let168!p))
(define-fun let163!p () (Poly Int) (PConst 1048576))
(define-fun let387!p () (Poly Int) (PMul let106!p let163!p))
(define-fun let384!p () (Poly Int) (PConst 2097152))
(define-fun let386!p () (Poly Int) (PMul let385!p let384!p))
(define-fun let381!p () (Poly Int) (PConst 4194304))
(define-fun let383!p () (Poly Int) (PMul let382!p let381!p))
(define-fun let378!p () (Poly Int) (PConst 8388608))
(define-fun let380!p () (Poly Int) (PMul let379!p let378!p))
(define-fun let375!p () (Poly Int) (PConst 16777216))
(define-fun let377!p () (Poly Int) (PMul let376!p let375!p))
(define-fun let372!p () (Poly Int) (PConst 33554432))
(define-fun let374!p () (Poly Int) (PMul let373!p let372!p))
(define-fun let369!p () (Poly Int) (PConst 67108864))
(define-fun let371!p () (Poly Int) (PMul let370!p let369!p))
(define-fun let366!p () (Poly Int) (PConst 134217728))
(define-fun let368!p () (Poly Int) (PMul let367!p let366!p))
(define-fun let363!p () (Poly Int) (PConst 268435456))
(define-fun let365!p () (Poly Int) (PMul let364!p let363!p))
(define-fun let360!p () (Poly Int) (PConst 536870912))
(define-fun let362!p () (Poly Int) (PMul let361!p let360!p))
(define-fun let357!p () (Poly Int) (PConst 1073741824))
(define-fun let359!p () (Poly Int) (PMul let358!p let357!p))
(define-fun let354!p () (Poly Int) (PConst 2147483648))
(define-fun let356!p () (Poly Int) (PMul let355!p let354!p))
(define-fun let351!p () (Poly Int) (PConst 4294967296))
(define-fun let353!p () (Poly Int) (PMul let352!p let351!p))
(define-fun let348!p () (Poly Int) (PConst 8589934592))
(define-fun let350!p () (Poly Int) (PMul let349!p let348!p))
(define-fun let345!p () (Poly Int) (PConst 17179869184))
(define-fun let347!p () (Poly Int) (PMul let346!p let345!p))
(define-fun let342!p () (Poly Int) (PConst 34359738368))
(define-fun let344!p () (Poly Int) (PMul let343!p let342!p))
(define-fun let339!p () (Poly Int) (PConst 68719476736))
(define-fun let341!p () (Poly Int) (PMul let340!p let339!p))
(define-fun let336!p () (Poly Int) (PConst 137438953472))
(define-fun let338!p () (Poly Int) (PMul let337!p let336!p))
(define-fun let333!p () (Poly Int) (PConst 274877906944))
(define-fun let335!p () (Poly Int) (PMul let334!p let333!p))
(define-fun let330!p () (Poly Int) (PConst 549755813888))
(define-fun let332!p () (Poly Int) (PMul let331!p let330!p))
(define-fun let327!p () (Poly Int) (PConst 1099511627776))
(define-fun let329!p () (Poly Int) (PMul let328!p let327!p))
(define-fun let324!p () (Poly Int) (PConst 2199023255552))
(define-fun let326!p () (Poly Int) (PMul let325!p let324!p))
(define-fun let321!p () (Poly Int) (PConst 4398046511104))
(define-fun let323!p () (Poly Int) (PMul let322!p let321!p))
(define-fun let318!p () (Poly Int) (PConst 8796093022208))
(define-fun let320!p () (Poly Int) (PMul let319!p let318!p))
(define-fun let315!p () (Poly Int) (PConst 17592186044416))
(define-fun let317!p () (Poly Int) (PMul let316!p let315!p))
(define-fun let312!p () (Poly Int) (PConst 35184372088832))
(define-fun let314!p () (Poly Int) (PMul let313!p let312!p))
(define-fun let309!p () (Poly Int) (PConst 70368744177664))
(define-fun let311!p () (Poly Int) (PMul let310!p let309!p))
(define-fun let306!p () (Poly Int) (PConst 140737488355328))
(define-fun let308!p () (Poly Int) (PMul let307!p let306!p))
(define-fun let303!p () (Poly Int) (PConst 281474976710656))
(define-fun let305!p () (Poly Int) (PMul let304!p let303!p))
(define-fun let300!p () (Poly Int) (PConst 562949953421312))
(define-fun let302!p () (Poly Int) (PMul let301!p let300!p))
(define-fun let297!p () (Poly Int) (PConst 1125899906842624))
(define-fun let299!p () (Poly Int) (PMul let298!p let297!p))
(define-fun let294!p () (Poly Int) (PConst 2251799813685248))
(define-fun let296!p () (Poly Int) (PMul let295!p let294!p))
(define-fun let407!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let406!p) let405!p) let404!p) let403!p) let402!p) let401!p) let400!p) let399!p) let398!p) let397!p) let396!p) let395!p) let394!p) let393!p) let392!p) let391!p) let390!p) let389!p) let388!p) let387!p) let386!p) let383!p) let380!p) let377!p) let374!p) let371!p) let368!p) let365!p) let362!p) let359!p) let356!p) let353!p) let350!p) let347!p) let344!p) let341!p) let338!p) let335!p) let332!p) let329!p) let326!p) let323!p) let320!p) let317!p) let314!p) let311!p) let308!p) let305!p) let302!p) let299!p) let296!p))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_17) let2!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let286!p () (Poly Int) (PConst 2097151))
(define-fun let287!p () (Poly Int) (PMul let115!p let286!p))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_18) let2!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_19) let2!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_20) let2!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_21) let2!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_22) let2!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let256!p () (Poly Int) (PAdd (PMul (PConst sel_23) let2!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let257!p () (Poly Int) (PMul let256!p let117!p))
(define-fun let252!p () (Poly Int) (PAdd (PMul (PConst sel_24) let2!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let253!p () (Poly Int) (PMul let252!p let126!p))
(define-fun let248!p () (Poly Int) (PAdd (PMul (PConst sel_25) let2!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let249!p () (Poly Int) (PMul let248!p let245!p))
(define-fun let243!p () (Poly Int) (PAdd (PMul (PConst sel_26) let2!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let244!p () (Poly Int) (PMul let243!p let135!p))
(define-fun let239!p () (Poly Int) (PAdd (PMul (PConst sel_27) let2!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let240!p () (Poly Int) (PMul let239!p let236!p))
(define-fun let234!p () (Poly Int) (PAdd (PMul (PConst sel_28) let2!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let235!p () (Poly Int) (PMul let234!p let231!p))
(define-fun let229!p () (Poly Int) (PAdd (PMul (PConst sel_29) let2!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let230!p () (Poly Int) (PMul let229!p let226!p))
(define-fun let224!p () (Poly Int) (PAdd (PMul (PConst sel_30) let2!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let225!p () (Poly Int) (PMul let224!p let144!p))
(define-fun let220!p () (Poly Int) (PAdd (PMul (PConst sel_31) let2!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let221!p () (Poly Int) (PMul let220!p let217!p))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_32) let2!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let216!p () (Poly Int) (PMul let215!p let212!p))
(define-fun let210!p () (Poly Int) (PAdd (PMul (PConst sel_33) let2!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let211!p () (Poly Int) (PMul let210!p let207!p))
(define-fun let205!p () (Poly Int) (PAdd (PMul (PConst sel_34) let2!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let206!p () (Poly Int) (PMul let205!p let202!p))
(define-fun let200!p () (Poly Int) (PAdd (PMul (PConst sel_35) let2!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let201!p () (Poly Int) (PMul let200!p let197!p))
(define-fun let195!p () (Poly Int) (PAdd (PMul (PConst sel_36) let2!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let196!p () (Poly Int) (PMul let195!p let192!p))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_37) let2!p) (PMul (PSub (PConst 1) (PConst sel_37)) let1!p)))
(define-fun let191!p () (Poly Int) (PMul let190!p let187!p))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_38) let2!p) (PMul (PSub (PConst 1) (PConst sel_38)) let1!p)))
(define-fun let186!p () (Poly Int) (PMul let185!p let153!p))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_39) let2!p) (PMul (PSub (PConst 1) (PConst sel_39)) let1!p)))
(define-fun let182!p () (Poly Int) (PMul let181!p let178!p))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_40) let2!p) (PMul (PSub (PConst 1) (PConst sel_40)) let1!p)))
(define-fun let177!p () (Poly Int) (PMul let176!p let173!p))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_41) let2!p) (PMul (PSub (PConst 1) (PConst sel_41)) let1!p)))
(define-fun let172!p () (Poly Int) (PMul let171!p let168!p))
(define-fun let166!p () (Poly Int) (PAdd (PMul (PConst sel_42) let2!p) (PMul (PSub (PConst 1) (PConst sel_42)) let1!p)))
(define-fun let167!p () (Poly Int) (PMul let166!p let163!p))
(define-fun let258!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let115!p let257!p) let253!p) let249!p) let244!p) let240!p) let235!p) let230!p) let225!p) let221!p) let216!p) let211!p) let206!p) let201!p) let196!p) let191!p) let186!p) let182!p) let177!p) let172!p) let167!p))
(define-fun let260!p () (Poly Int) (PMul let258!p let117!p))
(define-fun let259!p () (Poly Int) (PNeg let258!p))
(define-fun let261!p () (Poly Int) (PAdd let260!p let259!p))
(define-fun let262!p () (Poly Int) (PMul let122!p let261!p))
(define-fun let263!p () (Poly Int) (PAdd let262!p let258!p))
(define-fun let265!p () (Poly Int) (PMul let263!p let126!p))
(define-fun let264!p () (Poly Int) (PNeg let263!p))
(define-fun let266!p () (Poly Int) (PAdd let265!p let264!p))
(define-fun let267!p () (Poly Int) (PMul let131!p let266!p))
(define-fun let268!p () (Poly Int) (PAdd let267!p let263!p))
(define-fun let270!p () (Poly Int) (PMul let268!p let135!p))
(define-fun let269!p () (Poly Int) (PNeg let268!p))
(define-fun let271!p () (Poly Int) (PAdd let270!p let269!p))
(define-fun let272!p () (Poly Int) (PMul let140!p let271!p))
(define-fun let273!p () (Poly Int) (PAdd let272!p let268!p))
(define-fun let275!p () (Poly Int) (PMul let273!p let144!p))
(define-fun let274!p () (Poly Int) (PNeg let273!p))
(define-fun let276!p () (Poly Int) (PAdd let275!p let274!p))
(define-fun let277!p () (Poly Int) (PMul let149!p let276!p))
(define-fun let278!p () (Poly Int) (PAdd let277!p let273!p))
(define-fun let280!p () (Poly Int) (PMul let278!p let153!p))
(define-fun let279!p () (Poly Int) (PNeg let278!p))
(define-fun let281!p () (Poly Int) (PAdd let280!p let279!p))
(define-fun let282!p () (Poly Int) (PMul let158!p let281!p))
(define-fun let283!p () (Poly Int) (PAdd let282!p let278!p))
(define-fun let118!p () (Poly Int) (PMul let115!p let117!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let119!p () (Poly Int) (PAdd let118!p let116!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let119!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let115!p))
(define-fun let127!p () (Poly Int) (PMul let124!p let126!p))
(define-fun let125!p () (Poly Int) (PNeg let124!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let125!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let128!p))
(define-fun let133!p () (Poly Int) (PAdd let132!p let124!p))
(define-fun let136!p () (Poly Int) (PMul let133!p let135!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let137!p () (Poly Int) (PAdd let136!p let134!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let137!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let133!p))
(define-fun let145!p () (Poly Int) (PMul let142!p let144!p))
(define-fun let143!p () (Poly Int) (PNeg let142!p))
(define-fun let146!p () (Poly Int) (PAdd let145!p let143!p))
(define-fun let150!p () (Poly Int) (PMul let149!p let146!p))
(define-fun let151!p () (Poly Int) (PAdd let150!p let142!p))
(define-fun let154!p () (Poly Int) (PMul let151!p let153!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let155!p () (Poly Int) (PAdd let154!p let152!p))
(define-fun let159!p () (Poly Int) (PMul let158!p let155!p))
(define-fun let160!p () (Poly Int) (PAdd let159!p let151!p))
(define-fun let112!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let161!p () (Poly Int) (PAdd let160!p let112!p))
(define-fun let162!p () (Poly Int) (PMul let115!p let161!p))
(define-fun let284!p () (Poly Int) (PAdd let283!p let162!p))
(define-fun let285!p () (Poly Int) (PNeg let284!p))
(define-fun let288!p () (Poly Int) (PAdd let287!p let285!p))
(define-fun let292!p () (Poly Int) (PMul let291!p let288!p))
(define-fun let293!p () (Poly Int) (PAdd let292!p let284!p))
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
(assert (>= fresh_pf20_shift_bit18 0)) ; native 36
(assert (< fresh_pf20_shift_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf21_shift_bit19 0)) ; native 38
(assert (< fresh_pf21_shift_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf22_shift_bit20 0)) ; native 40
(assert (< fresh_pf22_shift_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf1_is_zero 0)) ; native 42
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf53_shift_bit51 0)) ; native 44
(assert (< fresh_pf53_shift_bit51 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf52_shift_bit50 0)) ; native 46
(assert (< fresh_pf52_shift_bit50 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf51_shift_bit49 0)) ; native 48
(assert (< fresh_pf51_shift_bit49 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf50_shift_bit48 0)) ; native 50
(assert (< fresh_pf50_shift_bit48 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf49_shift_bit47 0)) ; native 52
(assert (< fresh_pf49_shift_bit47 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf48_shift_bit46 0)) ; native 54
(assert (< fresh_pf48_shift_bit46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf47_shift_bit45 0)) ; native 56
(assert (< fresh_pf47_shift_bit45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf46_shift_bit44 0)) ; native 58
(assert (< fresh_pf46_shift_bit44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf45_shift_bit43 0)) ; native 60
(assert (< fresh_pf45_shift_bit43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf44_shift_bit42 0)) ; native 62
(assert (< fresh_pf44_shift_bit42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf43_shift_bit41 0)) ; native 64
(assert (< fresh_pf43_shift_bit41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf42_shift_bit40 0)) ; native 66
(assert (< fresh_pf42_shift_bit40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf41_shift_bit39 0)) ; native 68
(assert (< fresh_pf41_shift_bit39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf40_shift_bit38 0)) ; native 70
(assert (< fresh_pf40_shift_bit38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf39_shift_bit37 0)) ; native 72
(assert (< fresh_pf39_shift_bit37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf38_shift_bit36 0)) ; native 74
(assert (< fresh_pf38_shift_bit36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf37_shift_bit35 0)) ; native 76
(assert (< fresh_pf37_shift_bit35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf36_shift_bit34 0)) ; native 78
(assert (< fresh_pf36_shift_bit34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf35_shift_bit33 0)) ; native 80
(assert (< fresh_pf35_shift_bit33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf34_shift_bit32 0)) ; native 82
(assert (< fresh_pf34_shift_bit32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf33_shift_bit31 0)) ; native 84
(assert (< fresh_pf33_shift_bit31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf32_shift_bit30 0)) ; native 86
(assert (< fresh_pf32_shift_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf31_shift_bit29 0)) ; native 88
(assert (< fresh_pf31_shift_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf30_shift_bit28 0)) ; native 90
(assert (< fresh_pf30_shift_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf29_shift_bit27 0)) ; native 92
(assert (< fresh_pf29_shift_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf28_shift_bit26 0)) ; native 94
(assert (< fresh_pf28_shift_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf27_shift_bit25 0)) ; native 96
(assert (< fresh_pf27_shift_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf26_shift_bit24 0)) ; native 98
(assert (< fresh_pf26_shift_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf25_shift_bit23 0)) ; native 100
(assert (< fresh_pf25_shift_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf24_shift_bit22 0)) ; native 102
(assert (< fresh_pf24_shift_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf23_shift_bit21 0)) ; native 104
(assert (< fresh_pf23_shift_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 106
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert let566) ; native 108
(assert let563) ; native 109
(assert let512) ; native 110
(assert let510) ; native 111
(assert let508) ; native 112
(assert let506) ; native 113
(assert let504) ; native 114
(assert let502) ; native 115
(assert let500) ; native 116
(assert let498) ; native 117
(assert let496) ; native 118
(assert let494) ; native 119
(assert let492) ; native 120
(assert let490) ; native 121
(assert let488) ; native 122
(assert let486) ; native 123
(assert let484) ; native 124
(assert let482) ; native 125
(assert let480) ; native 126
(assert let478) ; native 127
(assert let476) ; native 128
(assert let474) ; native 129
(assert let472) ; native 130
(assert let470) ; native 131
(assert let468) ; native 132
(assert let466) ; native 133
(assert let464) ; native 134
(assert let462) ; native 135
(assert let460) ; native 136
(assert let458) ; native 137
(assert let456) ; native 138
(assert let454) ; native 139
(assert let452) ; native 140
(assert let450) ; native 141
(assert let448) ; native 142
(assert let446) ; native 143
(assert let444) ; native 144
(assert let442) ; native 145
(assert let440) ; native 146
(assert let438) ; native 147
(assert let436) ; native 148
(assert let434) ; native 149
(assert let432) ; native 150
(assert let430) ; native 151
(assert let428) ; native 152
(assert let426) ; native 153
(assert let424) ; native 154
(assert let422) ; native 155
(assert let420) ; native 156
(assert let418) ; native 157
(assert let416) ; native 158
(assert let414) ; native 159
(assert let412) ; native 160
(assert let410) ; native 161
(assert let408) ; native 162
(assert (not let111)) ; native 163
; selector definitions
(assert (= sel_1 (ite let559 1 0))) ; def sel_1
(assert (= sel_2 (ite let556 1 0))) ; def sel_2
(assert (= sel_3 (ite let553 1 0))) ; def sel_3
(assert (= sel_4 (ite let550 1 0))) ; def sel_4
(assert (= sel_5 (ite let547 1 0))) ; def sel_5
(assert (= sel_6 (ite let544 1 0))) ; def sel_6
(assert (= sel_7 (ite let541 1 0))) ; def sel_7
(assert (= sel_8 (ite let538 1 0))) ; def sel_8
(assert (= sel_9 (ite let535 1 0))) ; def sel_9
(assert (= sel_10 (ite let532 1 0))) ; def sel_10
(assert (= sel_11 (ite let529 1 0))) ; def sel_11
(assert (= sel_12 (ite let526 1 0))) ; def sel_12
(assert (= sel_13 (ite let523 1 0))) ; def sel_13
(assert (= sel_14 (ite let520 1 0))) ; def sel_14
(assert (= sel_15 (ite let517 1 0))) ; def sel_15
(assert (= sel_16 (ite let514 1 0))) ; def sel_16
(assert (= sel_17 (ite let114 1 0))) ; def sel_17
(assert (= sel_18 (ite let157 1 0))) ; def sel_18
(assert (= sel_19 (ite let148 1 0))) ; def sel_19
(assert (= sel_20 (ite let139 1 0))) ; def sel_20
(assert (= sel_21 (ite let130 1 0))) ; def sel_21
(assert (= sel_22 (ite let121 1 0))) ; def sel_22
(assert (= sel_23 (ite let255 1 0))) ; def sel_23
(assert (= sel_24 (ite let251 1 0))) ; def sel_24
(assert (= sel_25 (ite let247 1 0))) ; def sel_25
(assert (= sel_26 (ite let242 1 0))) ; def sel_26
(assert (= sel_27 (ite let238 1 0))) ; def sel_27
(assert (= sel_28 (ite let233 1 0))) ; def sel_28
(assert (= sel_29 (ite let228 1 0))) ; def sel_29
(assert (= sel_30 (ite let223 1 0))) ; def sel_30
(assert (= sel_31 (ite let219 1 0))) ; def sel_31
(assert (= sel_32 (ite let214 1 0))) ; def sel_32
(assert (= sel_33 (ite let209 1 0))) ; def sel_33
(assert (= sel_34 (ite let204 1 0))) ; def sel_34
(assert (= sel_35 (ite let199 1 0))) ; def sel_35
(assert (= sel_36 (ite let194 1 0))) ; def sel_36
(assert (= sel_37 (ite let189 1 0))) ; def sel_37
(assert (= sel_38 (ite let184 1 0))) ; def sel_38
(assert (= sel_39 (ite let180 1 0))) ; def sel_39
(assert (= sel_40 (ite let175 1 0))) ; def sel_40
(assert (= sel_41 (ite let170 1 0))) ; def sel_41
(assert (= sel_42 (ite let165 1 0))) ; def sel_42
; algebraic part
(assert (eqmodP1 let565!p let291!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let562!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let511!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let509!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let507!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let505!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let503!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let501!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let499!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let497!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let495!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let493!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let491!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let489!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let487!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let485!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let483!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let481!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let479!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let477!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let475!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let473!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let471!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let469!p let385!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let467!p let382!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let465!p let379!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let463!p let376!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let461!p let373!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let459!p let370!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let457!p let367!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let455!p let364!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let453!p let361!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let451!p let358!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let449!p let355!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let447!p let352!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let445!p let349!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let443!p let346!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let441!p let343!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let439!p let340!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let437!p let337!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let435!p let334!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let433!p let331!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let431!p let328!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let429!p let325!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let427!p let322!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let425!p let319!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let423!p let316!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let421!p let313!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let419!p let310!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let417!p let307!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let415!p let304!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let413!p let301!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let411!p let298!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let409!p let295!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let407!p let293!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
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
